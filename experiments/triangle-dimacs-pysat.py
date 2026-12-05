"""Run a proof-capable PySAT backend on a DIMACS file."""

import argparse
import json
import os
from pathlib import Path
from threading import Timer
from time import monotonic

from pysat.formula import CNF
from pysat.solvers import Solver


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("output", type=Path, help="base path for .sol or .proof")
    limits = parser.add_mutually_exclusive_group()
    limits.add_argument("--seconds", type=float)
    limits.add_argument("--conflicts", type=int)
    args = parser.parse_args()
    if args.seconds is not None and args.seconds <= 0:
        parser.error("--seconds needs a positive time limit")
    if args.conflicts is not None and args.conflicts <= 0:
        parser.error("--conflicts must be positive")

    formula = CNF(from_file=str(args.cnf))
    began = monotonic()
    with Solver(name="g4", bootstrap_with=formula.clauses,
                with_proof=True) as solver:
        print(json.dumps({"phase": "loaded", "solver": "g4",
                          "clauses": len(formula.clauses), "variables": formula.nv}),
              flush=True)
        del formula
        timer = None
        if args.seconds is not None:
            timer = Timer(args.seconds, solver.interrupt)
            timer.start()
        try:
            if args.conflicts is not None:
                solver.conf_budget(args.conflicts)
            if args.seconds is not None or args.conflicts is not None:
                status = solver.solve_limited(expect_interrupt=timer is not None)
            else:
                status = solver.solve()
        finally:
            if timer is not None:
                timer.cancel()
                timer.join()

        if status is True:
            model = solver.get_model()
            Path(f"{args.output}.sol").write_text(
                "s SATISFIABLE\nv " + " ".join(map(str, model)) + " 0\n",
                encoding="ascii",
            )
        elif status is False:
            proof = solver.get_proof()
            if proof is None:
                raise RuntimeError("UNSAT without a printable proof")
            # Some backends emit no steps for an input-level unit contradiction.
            if not proof:
                proof = ["0"]
            Path(f"{args.output}.proof").write_text(
                "\n".join(proof) + "\n", encoding="ascii",
            )
        print(json.dumps({"phase": "solved",
                          "status": {True: "sat", False: "unsat", None: "unknown"}[status],
                          "seconds": round(monotonic() - began, 3),
                          "statistics": solver.accum_stats()}), flush=True)
        if os.name == "nt" and status is not False:
            # PySAT 1.9.dev25 can fail in native proof-stream cleanup on Windows.
            # This CLI has closed its output files and joined its timer.
            os._exit(0)


if __name__ == "__main__":
    main()
