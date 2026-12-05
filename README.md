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
