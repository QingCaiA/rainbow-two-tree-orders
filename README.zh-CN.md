# 固定 2-树与增长预算下的彩虹规避

[English](README.md)

固定目标的结果按增长阶分类至少五点的 2-树。增长预算研究另要求存在全邻点，并要求打包中跨副本的边也全部异色。

| 研究内容 | 结论与范围 |
| --- | --- |
| [固定目标](#基础结果) | 五点及以上的固定 2-树恰有三种增长阶。 |
| [增长预算](ConeBudgets/README.md) | 设 q 为正整数，色数 k = q¹²，不删点。对 m + f = q³ 的每一种整数划分，副本数 m ≥ 1、可排除色数 f ≥ 0，随 q 增大，宝石图与三页书的阈值分别为 q¹⁵ 和 q¹⁶ 阶。 |

## 基础结果

**所有固定 2-树的彩虹配额阈值**

[数学论文及核心证明](PAPER.md) · [定理对应表](CLAIMS.md) · [查新报告](PRIORITY.md) · [核验记录](verification/check.txt) · [English](README.md)

**五点起的固定 2-树恰有三种增长阶。** 前作留下的情形可以统一处理。取一条四点路径，仅在两端添叶，再加一个全邻点，所得图的阈值均取 $k^{4/3}$ 阶。任意一端或两端都可以添任意固定多片叶子。

给完全图的边使用 $k$ 个有编号的颜色。每种颜色各用多少次由一份有序的非负整数配额预先指定，允许零次，总量恰为边数。$g(H,k)$ 是最小的 $N$，使每个 $n\ge N$ 和每一份合法配额都至少能找到一种避开彩虹 $H$ 的实现。彩虹要求副本全部边两两异色，允许额外边。若没有合格起点则取无穷大。见 [Wu 与 Yan，2023 年 9 月 11 日，定义 1.3 和问题 1.5](https://arxiv.org/pdf/2309.05606v1#page=2)。

## 怎样判断

2-树从单边起步，每次新点与一条旧边的两端相连，且不连其他旧点。先看至少五点的情形。

| 检查 | $g(H,k)$ 的阶 |
|---|---|
| 没有与其余所有点相邻的顶点 | $\Theta_H(k)$ |
| 有全邻点，删去它所得树没有四点路径 | $\Theta_H(k^{4/3})$ |
| 有全邻点，所得树有四点路径，所有这些路径的边集交中有一条两端度数均至多二的边 | $\Theta_H(k^{4/3})$ |
| 有全邻点，所得树有四点路径，找不到上述公共边 | $\Theta_H(k^{5/4})$ |

检查四点路径的三条实际边。度数在删去全邻点后计算。任选一个全邻点即可。[三个充要判据](Rainbow/OrdersIff.lean#L85)使用通常上下常数倍的阶。[完整分类](Rainbow/Decision.lean#L51)同时包括三点的三角形与四点的菱形，二者均为 $\Theta(\sqrt{k^3/\log k})$。单边在正颜色数下没有有限阈值。

相同的五点起判据还适用于任意退化度至多二且恰有 $2m-3$ 条边的 $m$ 点简单图。[最大边数定理](Rainbow/OrdersIff.lean#L89)不要求给出 2-树的构造顺序。

## 分界在哪里

* [短扇图](Rainbow/Brooms.lean#L44) $K_1\vee P_5$ 和 $K_1\vee P_6$ 均为 $k^{4/3}$ 阶。六点路径上的三条四点路径恰好共用中央边。
* 从 $K_1\vee P_7$ 起，两端各取一条四点路径，已经没有公共边。沿用[长扇图结果](Rainbow/Families.lean#L75)，取 $k^{5/4}$ 阶。
* [双扫帚锥](Rainbow/Brooms.lean#L9)从四点路径两端添叶得到底树，叶数任意，取 $k^{4/3}$ 阶。[双星锥](Rainbow/Families.lean#L117)从一条边的两端各添至少两叶得到底树。其公共边端点度数过大，取 $k^{5/4}$ 阶。

[前作归约](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Reduction.lean#L97)已经完成形状穷尽。新证明同时保留四点路径两端的延伸选择。若无法拼接，利用两处观察到的失败深度，把可能造成冲突的页限制在有界颜色表内。旧的配额计数与这一限制矛盾。[局部定理](Rainbow/Collapse.lean#L73) · [强迫配额](Rainbow/Collapse.lean#L118) · [同时嵌入](Rainbow/TwoEnds.lean#L191)

## 其他退化度二图

[局部稠密子图定理](Rainbow/Blocks.lean#L79)给出 $k^{5/4}$ 的充分条件，允许删除外层图的一些边。[另一项判据](Rainbow/TwoEnds.lean#L208)允许双端种子外再加同根书图，满足密度见证时取 $k^{4/3}$ 阶。两项判据未覆盖一般退化度二图。[七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)已知有对数修正。

## 复核

本次[空目录编译](verification/check.txt#L128)覆盖 104 个模块，逐项输出 424 条公开具名定理与引理，其中 31 条来自本轮。[传递公理审计](verification/check.txt#L2594)只见 `propext`、`Classical.choice` 和 `Quot.sound`。[内核重放](verification/check.txt#L2702)通过 2,021 个不同声明，其中 1,603 个为定理声明，另有一条重复的同名定理已核对类型和证明项相同。[输入哈希及最终状态](verification/check.txt#L2703)可查。以上总数包括继承模块。

在固定 Lean 4.19.0 环境中执行 `lake exe cache get` 和 `python verify.py`。已有依赖缓存时可直接使用 `python verify.py --packages PATH_TO_PACKAGES`。详见[复现说明](README.md#reproduction)。核验依赖 Lean 发行版与外部包的固定版本构建产物。

[示例程序](examples.py) 接受 `python examples.py --input FILE.json`，格式如 `{"order":3,"edges":[[0,1],[1,2],[0,2]]}`。顶点从零编号。运行 `python examples.py --self-test` 可复核 5,910 棵递增标号树上的两种判法，参见[运行记录](verification/examples.txt)。实验没有用于证明。

QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与研究、形式化、核验与写作。本文未经外部同行评审，不主张首次发现或首次形式化。代码 [MIT](LICENSE)，论文和说明 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。[来源及许可](NOTICE.md)
