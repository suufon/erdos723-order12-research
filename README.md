# Erdős 723 · 12 阶射影平面研究记录

一般的 12 阶射影平面存在性仍然开放。本目录保存条件性排除证书、实验程序和对照数据。完整的 Lean 证明仍待完成。

## 已核验的结果

- **任何 12 阶仿射平面都不能包含 A₄ 凯莱表的行、列、符号这三组平行类。** 经过指定点对的 416 条候选直线分成 22 个对称类。独立程序重放了 2,945,445 个节点，复核了全部分支。可下载 [排除证书](order12-a4-exclusion-certificate.zip)，其中包含中文说明、独立验证器和二进制证书。解压后运行以下命令，需 Node.js 18 或更新版本。

```text
node replay-two-pencil-bits.cjs alternating 1
node verify-alternating-ray-coverage.cjs
```

- 循环群 C₁₂ 和双循环群 Dic₃ 的凯莱表不含横截线，因此也不能出现在完整的 12 阶仿射平面中。二面体群 D₆ 和 C₂² × C₃ 的凯莱表仍有待排除。
- 三角模型、相邻线束模型和缺失平行类补全程序均有小阶对照。二面体群的平行配对搜索只完成了限时试跑。六阶循环子群诱导的 36 点图已有可复现的十个三元组平行类。克莱因四元群商也有十组满足聚合计数的平行类。另有一般的拉丁子方限制。详见 [研究补记](quotient-and-subsquares.md)。
- 三元码的支撑大小 34 证书是此前条件下界的一部分。其前提是已在项目笔记中使用的较低维广义汉明重量下界。

## 复现其他阶段

以下命令在 `experiments` 目录运行。验证器从保存的数据重建点对和直线相关条件。

```text
node group12-transversals.cjs
node replay-group-lift.cjs alternating sym3
node replay-group-lift.cjs dihedral symall
node replay-group-lift.cjs abelian symall
node adjacent-pencils.cjs verify 7 7 free adjacent-7-7-free.sol
node cyclic-six-triples.cjs verify 6 cover cyclic-6-cover.sol
node cyclic-six-construction.cjs
node klein-quotient-profiles.cjs
node klein-quotient-resolution.cjs
node replay-final-support-34.cjs
node replay-census-certificates.cjs
```

要重跑求解器，先在 `experiments` 安装 `package.json` 中锁定版本的依赖。生成的 CNF 可以用任意兼容 DIMACS 的求解器读取。以下是一个正例对照。

```text
npm install
node adjacent-pencils.cjs write 7 7 free adjacent-7-7-free.cnf
node triangle-dimacs-z3.cjs adjacent-7-7-free.cnf 30000 reproduced-7.sol
node adjacent-pencils.cjs verify 7 7 free reproduced-7.sol
```

[Left to Solve 题目页](https://lefttosolve.com/p/Erdos723.erdos_723.variants.eq_12)记录了推导与搜索范围。重点笔记为 **1409234、1409272**（A₄ 排除、列平移界）、**1407585**（点对计数和提升证书）、**1403450、1404979**（补全方法）、**1400234、1400237**（三元码最终支撑证书）。

[跨商格复现实验](cross-cell-experiments.md)记录了五项穷举和一项三点块独立核验。

[缺额 20 的补全检验](deficit20-extension.md)记录了从 137 条线出发的度数、连通性和二分坐标分析。

[137 条线的完整补全推导](137-to-138-proof.md)给出了数学证明和有限验算，Lean 形式化仍待完成。

部分引理已用 Lean 4.33.1 核验，包括 [137→138 的反射算术](lean/Deficit20Reflection.lean)、[三元码补全引理](lean/Order12Completion.lean)和[计数与重排算术](lean/Order12Arithmetic.lean)。

## 三点线束与 137 线搜索

在假定存在的 12 阶射影平面中，保留三个不共线点的全部 36 条线。三条边之外有 121 个点，可按经过其中两个顶点的线束编号为 11×11 方格。其余 121 条线各在三条边上交一个非顶点。前两个交点给每条线一个唯一的方格编号。

先固定一条额外直线为 `(0,0)`，再删去右下角 4×5 个编号对应的线，留下 137 条线。每个存在的完整平面都能这样处理，所以该精确模型的不可满足证书会排除完整平面。模型的可满足证书可直接重建为 137 条线，并用 [137→138 补全](137-to-138-proof.md) 和后续补全得到完整平面。证书校验器检查每条线的点数以及所有线对的交点数。

矩形删法保留 1,430 组逐点的「恰选一条」行列约束，顺序删末尾 20 条保留 1,010 组。满模型共有 2,420 组。一个有至少两条删线的编号行或列损失 110 组，恰有一条删线则损失 100 组。放置 20 个删线编号至少占用合计 9 个编号行列，9 个时只能填满 4×5 矩形或其转置，损失 990 组。占用至少 10 个时至少损失 1,000 组，因此矩形保留的此类约束最多。每个点的缺额至多为 5。

以下命令在 `experiments` 目录运行。5 阶对照从 SAT 输出重建了 25 条线，7 阶与 11 阶的已知有限域平面分别给出 51 条线和 113 条线的对照。12 阶矩形模型有 65,352 个变量、1,378,213 个子句。一次 Z3 15 秒求解返回超时，尚无判定。

```text
node triangle-sat.cjs control 7 - partial6 exact rectangle
node triangle-sat.cjs control 11 - partial20 exact rectangle
node triangle-sat.cjs stats 12 - partial20 exact
node triangle-sat.cjs stats 12 - partial20 exact rectangle
node triangle-sat.cjs dimacs 12 order12-rectangle.cnf partial20 exact rectangle
```

### 用最长投影循环分支

以下约简适用于阶数 \(q\) 不是 2 的幂的完整平面。取任意无穷远线 \(\ell\)，再取两条不同的仿射平行线 \(a,b\)，记它们的无穷远点为 \(X\)。令 \(D=\ell\setminus\{X\}\) 为其余 \(q\) 个方向。对 \(b\) 上每个仿射点 \(P\)，定义双射 \(f_P\colon D\to a\setminus\{X\}\)，把 \(d\) 送到过 \(P\)、方向为 \(d\) 的线与 \(a\) 的交点。对固定 \(d\)，随着 \(P\) 变化，\(f_P(d)\) 也遍历 \(a\) 上所有仿射点。

假如所有不同 \(B,C\) 对应的 \(f_C^{-1}f_B\) 都是对合，固定 \(P_0\) 后，置换 \(g_P=f_{P_0}^{-1}f_P\) 都满足 \(g_P^2=1\)。任意两个的乘积也满足平方为 1，所以这些置换彼此交换。它们生成一个有限初等阿贝尔 2 群，且在 \(D\) 上传递。因此 \(q\) 整除一个 2 的幂，矛盾。故可取 \(B,C\) 使 \(T=f_C^{-1}f_B\) 有至少一个长度不小于 3 的循环。\(T\) 无不动点，因为不同的 \(B,C\) 若在同一方向投影到同一点，该方向只能是已排除的 \(X\)。

在 \(T\) 的一个最长循环中选方向 \(Z\)，取 \(Y=T(Z)\) 和 \(A=f_B(Z)=f_C(Y)\)。以 \(A,B,C\) 为三个线束的顶点，以 \(\ell\) 为归一化的额外直线。\(\ell\) 上的三个边点依次为 \(X,Y,Z\)，因此第 0 行是 \(a\)。在这一行上，列标和符号标之间的置换就是 \(T\) 把边 \(Z\to Y\) 缩为一个位置后得到的置换。输入的 0 代表 \(Y\)，输出的 0 代表 \(Z\)，其余标签在两端都代表 \(\ell\) 上同一个内点。于是包含 0 的循环长度为 \(m\ge 2\)，其余循环的长度都至多为 \(m+1\)。

12 阶时，\(T\) 的循环长度分拆为总和 12、每项至少 2，排除全为 2 的分拆。把一个最长循环缩短 1 并标为首项后，恰有 20 个首行类型。对每一型，同时重标行、列、符号即可把具体首行固定为脚本生成的规范代表。此操作在删去矩形前完成。`rowcase=2-3-3-3` 表示包含 0 的循环长度为 2，其余三个循环均长 3。所有 20 个分支若都得到可核验的不可满足证书，即可排除 12 阶平面。

```text
node triangle-sat.cjs row-cases 12
node triangle-sat.cjs control 7 - partial6 exact rectangle longest rowcase=6
node triangle-sat.cjs control 11 - partial20 exact rectangle longest rowcase=10
node triangle-sat.cjs dimacs 12 order12-longest.cnf partial20 exact rectangle longest
node triangle-sat.cjs dimacs 12 order12-row11.cnf partial20 exact rectangle longest rowcase=11
```

两次 12 阶 Z3 限时试跑分别固定首行类型 `11` 和 `2-3-3-3`，各运行 24 秒，均返回超时。两者仍待判定。

投影表还有一个对偶解释。把 \(X^*\) 作为对偶平面的无穷远线，\(\ell^*,a^*,b^*\) 是该线上的三个方向。\(b\setminus\{X\}\) 的每个点 \(P\) 在对偶平面对应 \(b^*\) 方向的一条仿射线。该线把 \(\ell^*\) 方向的直线与 \(a^*\) 方向的直线按交点一一配对，这个配对正是 \(f_P\)。因此整张投影拉丁方来自三个仿射平行类。仓库已有的 \(A_4\) 排除也适用于这张投影表的所有同位表。

### 生成并独立检查求解证书

`triangle-dimacs-pysat.py` 用 Glucose 4 求解 DIMACS，输出满足赋值 `.sol` 或文本证明 `.proof`。指定 `--seconds` 或 `--conflicts` 达到预算时返回 `unknown`。`verify-rup.cjs` 从同一个 CNF 读取原始子句，用单位传播逐条复验 RUP 添加，直到空子句。验证时保留可删除的子句，这只会增加可用的已证子句。满足赋值由三角形脚本重新检查几何关联。

以下命令在 `experiments` 目录运行，已用 Python 3.13 和 PySAT `1.9.dev25` 复现。把生成及求解命令中的分支编号和文件名换成 `2-2-2`、`4-2` 或 `6`，可以生成另外三个 7 阶分支。

```text
python -m pip install python-sat==1.9.dev25
node triangle-sat.cjs dimacs 7 order7-row3-3.cnf dual longest rowcase=3-3
python triangle-dimacs-pysat.py order7-row3-3.cnf order7-row3-3 --seconds 20
node verify-rup.cjs order7-row3-3.cnf order7-row3-3.proof
node triangle-sat.cjs verify 7 order7-row6.sol dual longest rowcase=6
```

| 7 阶首行类型 | 独立核验结果 |
|---|---|
| `2-2-2` | 12,525 条 RUP 添加导出空子句 |
| `3-3` | 35,129 条 RUP 添加导出空子句 |
| `4-2` | 14,145 条 RUP 添加导出空子句 |
| `6` | 满足赋值重建出 57 条两两唯一相交的线 |

12 阶的 `11` 和 `2-3-3-3` 分支在原生 Glucose 的 25 秒试跑中均返回 `unknown`，分别经历 552,175 次和 573,008 次冲突。

[三元码与仿射网补全](ternary-net-completion.md)给出了七类网的秩界、达到秩界时的陪集精确覆盖，以及固定方向图的枚举。
