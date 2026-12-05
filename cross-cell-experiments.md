# 商格之间的点对核验

商层排程给出了两种阶 12 群表的聚合计数。要扩成仿射平面，还必须选择每个商格内的具体点，让每个允许的点对恰好出现一次。

同一商格有九个点。允许配对形成三个互不相交的三角形。每对不同商格在三点块之间诱导完全二部图，或者从完全二部图去掉一个匹配，取决于两格是否共享行、列或符号的商坐标。

## 固定一个商格后的穷举

从固定首格出发，对第二格的每个点，分别枚举前五组和后五组平行类的备选直线。合并时同时检查两格之间的精确配对和逐点商层计数。随后给第二格的九个点各选一条候选序列，检查格内配对与直线容量。

以下命令从 `experiments` 目录运行，只需要 Node.js。第一行生成完整排程。其余五行各复核一份已固定的首格安排。各例均穷尽搜索，依次访问 5,847、43,738、48,684、127,796、134,735 个节点，并排除了对应的固定安排。

```text
node klein-quotient-resolution.cjs local-schedule.json
node klein-pinned-propagation.cjs dihedral 0 2 local-schedule.json cross-cell-data/seed-0.json result-d02.json 1600000
node klein-pinned-propagation.cjs dihedral 0 6 local-schedule.json cross-cell-data/seed-0.json result-d06.json 1600000
node klein-pinned-propagation.cjs dihedral 2 8 local-schedule.json cross-cell-data/seed-2.json result-d28.json 1600000
node klein-pinned-propagation.cjs abelian 0 1 local-schedule.json cross-cell-data/seed-0.json result-a01.json 1600000
node klein-pinned-propagation.cjs abelian 1 5 local-schedule.json cross-cell-data/seed-1.json result-a15.json 1600000
```

## 三点块之间的精确核验

一条直线在一个三点块内最多取两个点。三条取两个点的直线分别遗漏三点块中的不同点。固定它们的相对标号后，在每组平行类中，三点块的分配要么已确定，要么有六种排列。用九位掩码记录已经使用的跨块点对，可以逐轮检验重复或遗漏。

```text
node klein-triangle-pair-dp.cjs local-schedule.json cross-cell-data/shape-0-6.json
```

这份输入通过了配对形状的聚合检查。精确核验在九对三点块中找到两对无法实现的点对安排。跨格全部选择的联合搜索仍未判定。推导记录于 [Left to Solve](https://lefttosolve.com/p/Erdos723.erdos_723.variants.eq_12) 的第 1417593 号笔记。
