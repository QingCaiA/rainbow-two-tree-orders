# 从定理到 Lean 证明

阅读顺序建议为[中文论文](PAPER.md)、[完整声明与传递公理](verification/check.txt)、[查新报告](PRIORITY.md)。除明确标明的前作外，以下名称都在 `Rainbow.Hinge` 中。在核验记录里搜索全名即可读到带类型参数的实际声明和各项公理。

## 核验记录直达

[classification](verification/check.txt#L2512) · [two_tree_laws](verification/check.txt#L2586) · [maximum_laws](verification/check.txt#L2590) · [force_frame](verification/check.txt#L2427) · [simultaneous](verification/check.txt#L2457) · [short_fans](verification/check.txt#L2526) · [double_broom](verification/check.txt#L2520) · [block_order](verification/check.txt#L2562) · [criterion](verification/check.txt#L2472)

## 一　主定理

| 论文结论 | 定义与定理 | 精确范围 |
|---|---|---|
| 定理 1 全部点数 | [classification](Rainbow/Decision.lean#L51) | 任意有限类型上的简单 2-树。两点逐个正整数色数排除所有合格起点。三、四点为 [High](Rainbow/Criterion.lean)。五点起为 Decision |
| 定理 1 三个充要条件 | [Order 与 Laws](Rainbow/OrdersIff.lean#L8)、[two_tree_laws](Rainbow/OrdersIff.lean#L85) | 对称、无自环、至少五点，任意有限标号子集。每个阶都允许独立的两个正整数倍数。量词顺序为先选目标和常数，对每个充分大色数求最小起点 |
| 全邻点可任选 | [decide_apex](Rainbow/Decision.lean#L18)、[Decision](Rainbow/Decision.lean#L34)、[two_trees](Rainbow/Decision.lean#L41) | 对每个全邻点给出两项双向判据，显式断言其中一个成立。以 [separate](Rainbow/Decision.lean#L9) 排除两者并存 |
| 定理 2 | [maximum_edges](Rainbow/Blocks.lean#L41)、[maximum_laws](Rainbow/OrdersIff.lean#L89) | 退化度只需上界 [AtMostTwo](Rainbow/Completion.lean#L11)。五点起要求度数和加六至少为点数的四倍。结论不预设构造顺序 |
| 定理 3 第一项 | [block_order](Rainbow/Blocks.lean#L79) | 目标 H 包含于同点集上的有全邻点、退化度至多二的 G。H 在子集 T 上满足饱和边数条件，并有全邻点及 Branching 证书。结论为 H 自身的 FiveFourths |
| 定理 3 第二项 | [criterion](Rainbow/TwoEnds.lean#L208) | 目标单射嵌入 Pattern，且目标本身满足 [Dense](Rainbow/Criterion.lean#L14)。结论为目标自身的 Middle，有限图可以使用不同标号类型 |
| 无限族 | [double_broom](Rainbow/Brooms.lean#L9)、[short_fans](Rainbow/Brooms.lean#L44) | 两端叶数各为任意自然数。另按前作 pathFan 的连续编号证明四至六点路径锥。每项含实际 2-树与全邻点见证 |

## 二　新证明链

| 步骤 | 声明 | 输出 |
|---|---|---|
| 定义种子 | [Frame、Arm、Flexible](Rainbow/Arms.lean#L11) | 七色互异、根可另开书脊、两条末端辐条均能加页。保留色只限制被问及的禁色表 |
| 引理 1 | [incidence](Rainbow/Arms.lean#L23)、[incident](Rainbow/Arms.lean#L58) | 在给定关联位置分别至多 42 和 $42+d$ 个例外书脊色 |
| 引理 2 | [join_arms](Rainbow/Arms.lean#L80) | 不交页色对和新连接色推出 Frame。第一步额外避开第二步的保留色 |
| 引理 3 | [cover_pairs](Rainbow/Transversal.lean#L9) | 任意对象类型，每个对象两个色标签。表长 $r$ 的单向命中条件推出 $(r+1)(r+2)$ 的穿集上界 |
| 两个观察点 | [deep_frame](Rainbow/Arms.lean#L118)、[see 与 flexible_cover](Rainbow/Collapse.lean#L16) | 排除深边后把合用页按两个秩分组，控制页色对。用到前作 [obstruction](Rainbow/Depth.lean#L36) |
| 未出现种子时的限制 | [collapse](Rainbow/Collapse.lean#L73) | 对任意顶点有限子集导出 [Gem.Relaxed](Rainbow/Relaxed.lean)。颜色类型有限，染色对称，不要求配额上限 |
| 逐色强迫 | [force_frame](Rainbow/Collapse.lean#L118) | 固定预算后，对充分大的每个色数在指定坏图阶给一份合法、可实现配额，所有实现都有 Frame |
| 生成与嵌入 | [Pattern、info](Rainbow/TwoEnds.lean#L11)、[place](Rainbow/TwoEnds.lean#L183)、[simultaneous](Rainbow/TwoEnds.lean#L191) | 可从根开书脊，任一已标记边都可加页。一次配额选择适用于大小预算以内的所有构造及其子图 |
| 从抽象标号恢复图形 | [recognize](Rainbow/Recognition.lean#L42)、[handle_order](Rainbow/Recognition.lean#L72)、[bottleneck_order](Rainbow/Recognition.lean#L88) | 不依赖某个特殊编号，接回全部瓶颈形状 |
| 一般图 | [congr_grown、completion](Rainbow/Completion.lean#L14)、[exact_completion](Rainbow/Blocks.lean#L21)、[transfer](Rainbow/Blocks.lean#L11)、[subcone_lower](Rainbow/Blocks.lean#L60) | 同点集补全、饱和时取等、单调限制以及保留下界。下界不预设存在有限阈值 |
| 撤去常数限制 | [laws](Rainbow/OrdersIff.lean#L50) | 由任意 Decision 证书推出通常数量级的三个充要条件，使用最小起点唯一性及前作的幂次比较 |

## 三　继承的定义、计算和结果

* [Graph.Copy 与 Graph.Universal](Rainbow/Graph.lean#L17)、[Matches](Rainbow/Simultaneous.lean)、[TwoTree](Rainbow/SmallTrees.lean#L15)、[Apex 与 Grown](Rainbow/Root.lean#L12)、[Four、Low 与 Branching](Rainbow/Paths.lean#L14)、[Bottleneck](Rainbow/Classification.lean) 和 [Handle](Rainbow/Shape.lean) 保持公开版本。自然数上的 IsLeast 对应最小合格起点。
* [book_budget](Rainbow/FanBudget.lean#L138)、[any_budget](Rainbow/AnyBudget.lean#L64)、[list_bound](Rainbow/GemLower.lean)、[layers](Rainbow/GemLayers.lean)、[unlisted](Rainbow/Omissions.lean)、[both](Rainbow/Spines.lean#L103) 是已有计数和配额输入。[universal_thin](Rainbow/Results.lean#L22) 和 [edge_bound](Rainbow/Sparsity.lean#L195) 提供密度上界。
* 用 [small_isos](Rainbow/SmallTrees.lean#L170) 和 [iso_threshold](Rainbow/SmallTrees.lean#L303) 直接转运单边、[三角形](Rainbow/Transition.lean)与[菱形](Rainbow/Diamond.lean)的已知结果。[tree_bound](Rainbow/Results.lean#L57) 提供至少五点时的上界。
* [noncone](Rainbow/Forcing.lean#L106)、[linear_iff](Rainbow/Classification.lean#L48)、[matching 和 scales](Rainbow/Orders.lean#L27)、[reduce_shape](Rainbow/Shape.lean#L205) 和 [short_order](Rainbow/Reduction.lean#L79) 是原有分支。[long_path](Rainbow/Families.lean#L75) 及 [double_star](Rainbow/Families.lean#L117) 是边界例的原有证明。
* [验证程序](verify.py) 单独核对所有公开具名定理与引理，[内核重放程序](Replay.lean) 处理所有项目声明。独立的 [Python 示例](examples.py) 和[运行记录](verification/examples.txt) 用于复核读图，未被 Lean 导入。
