# 查新报告与贡献边界

核查日期为北京时间 2026 年 12 月 13 日。对象是 [定理表](CLAIMS.md) 里的数学命题、证明方法及 Lean 形式化。文献库和公开代码都有索引盲区。以下结论仅描述检索所得，不能凭此确认优先权。

## 问题来源和公开时间

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019-03-11 提交关于 Gallai 染色的配额问题，2019-07-26 修订。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019-10-30 提交、2020-08-22 修订，研究对应的三角形情形。[Yan 的单作者预印本](https://arxiv.org/abs/2303.10748) 提交于 2023-03-19，2023-09-12 撤回。
* 本次见到最早明确询问所有退化度二目标增长阶的是 [Jun Yan 在 Warwick 的讲义，第 31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。报告署期 2023-05-19，讲义最初上线日期未知。讲义前段从连通目标出发。没有找到同时点名单独的 2-树瓶颈或短扇问题的早期文本。
* [Zhuo Wu、Jun Yan，arXiv:2309.05606v1](https://arxiv.org/abs/2309.05606)，2023-09-11。[原文第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2) 定义 1.3 对一般图要求每个更大图阶及每个非负整数向量都存在实现。引理 1.4 是子图单调性。问题 1.5 问有限性与数量级。定理 1.9 在退化度二给出的范围为 $\Omega_H(k)$ 至 $O(\sqrt{k^3/\log k})$。本研究处理此范围内的一类精确分类。原问题仍有其他图类未判定。

## 逐项比对

| 此处声明 | 最接近的已有证明 | 增量和不能推出的部分 |
|---|---|---|
| [force_frame](Rainbow/Collapse.lean#L118)、[simultaneous](Rainbow/TwoEnds.lean#L191) | [共页强迫](https://github.com/QingCaiA/rainbow-book-gluing/blob/25b90c5021e0eb97e23fdc9f39512eaf35f11d05/Rainbow/Supply.lean)和[单侧计划](https://github.com/QingCaiA/rainbow-book-gluing/blob/25b90c5021e0eb97e23fdc9f39512eaf35f11d05/Rainbow/Plan.lean) | 旧结果的一个共同页可以支持换书脊。没有同时保留四点路径两端的可加页能力。新证书还保留同根新书脊，禁色预算在配额之前选定 |
| [collapse](Rainbow/Collapse.lean#L73) | [深度失败秩](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Depth.lean)和既有 [Relaxed](Rainbow/Relaxed.lean) 表条件 | 在两个观察点的同秩组中，先留一色，后用色对覆盖控制不能拼接的页。转换不需要边数上限。旧方法直接把两个观察点用于计数，给出 $5/4$ 下界。这里转换后才能复用 $4/3$ 的计数 |
| [双扫帚和短扇](Rainbow/Brooms.lean)、[瓶颈充分性](Rainbow/Recognition.lean#L88) | [前作归约](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Reduction.lean#L97) | 前作已经完成形状穷尽，末支只有区间。此次给两端叶数任意固定、含单侧非空与两侧非空时的匹配下界。两侧都空时宝石图是已知结果 |
| [所有固定 2-树](Rainbow/Decision.lean#L51)、[三个充要判据](Rainbow/OrdersIff.lean#L85) | [linear_iff 和 classification](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Classification.lean) | 无全邻点、非瓶颈、短形各分支和三个幂次彼此分离均可由前作得到。新增部分为消去未决区间，未发现新的幂指数 |
| [最大边数推广](Rainbow/Blocks.lean#L41)、[局部证书](Rainbow/Blocks.lean#L79) | 无全邻点饱和子图的[线性充分条件](https://github.com/QingCaiA/rainbow-cone-obstruction/blob/e19cdb01e460b471b49c12adf6e275c7af6a5a81/Rainbow/Forcing.lean#L106)及锥的旧下界 | 用简单的同点集补全把有全邻点的极值图化为 2-树。局部 $5/4$ 证书只需旧界和单调性，独立于双端新引理。最大边数全分类的瓶颈方向需要新下界 |
| [含额外星形分支的子图判据](Rainbow/TwoEnds.lean#L208) | [原共点书图判据](https://github.com/QingCaiA/rainbow-book-gluing/blob/25b90c5021e0eb97e23fdc9f39512eaf35f11d05/Rainbow/Criterion.lean) | 密度上界是旧的。可作为下界见证的构造扩充为一个双端种子外加任意固定多本共点书。没有推断每个稠密块能独立相拼 |

## 其他同系列公开结果

日期按北京时间列出核对的公开版本。链接固定到 GitHub 返回的提交。未将下表和上表的已知结果重新记为本次成果。

* 12 月 12 日的[含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)、[早期风车](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)及[一般风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)涉及三角形阶和禁色延伸。风车删去中心是匹配。本文扇图删去中心是路径。
* 12 月 12 日的[退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)和[九点划分障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7)，以及 12 月 13 日的[配额分离反例](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)和[全邻点障碍](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)说明早期划分不能单独分类。满足 Split 的连通 2-树也能是线性阶。有序强化同样有反例。本文不使用反向推断。
* 12 月 13 日的[书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)区分两页与至少三页，[小型 2-树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)证明宝石图及五点起的统一上界。[共点书图](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)允许合并书脊端点。[完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)中两端不相邻，三条与四条二步路之间有分界。端点是否相邻会改变目标。
* 12 月 13 日的[仙人掌图](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233)和[三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)研究各环至多共点的情形。后者的 $(k^4/\log k)^{1/3}$ 严格处于两个幂次之间。本文的穷尽性来自匹配界和结构归约，没有假定不存在对数修正。
* 12 月 13 日的[短路径容量](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102)利用多个端点间长度至多二的边不交路径，给出某些一重细分图的匹配阶。该上界更适合另一些稀疏图，不会自动产生本题要求的配额下界。[均衡书图](https://github.com/QingCaiA/balanced-rainbow-books/tree/3b2e65e496abbeb6fe98450160615b8290c0079c)的均衡或删除量词也不能替代本题的全部配额量词。

## 方法近邻和模型区别

[Király、Nagy、Pálvölgyi、Visontai 的集合对论文](https://nagyzoli.web.elte.hu/setpairs.pdf)（[2012 年出版版](https://doi.org/10.3233/FI-2012-695)）以及 [Nagy、Patkós，2015-01-04，定义 3.8](https://arxiv.org/pdf/1501.00648#page=9)讨论弱交叉相交集合对，后者追溯 Tuza。典型设置以每一对内部不交、不同对至少一个方向相交为条件，研究集合对数量的上界。本文 [cover_pairs](Rainbow/Transversal.lean#L9) 只对互不相交的两个色对要求单向命中，目标是给所有色对找一个有限穿集。证明是初等的删表归纳。本文不声称这种集合论想法首创或所给大小最优。实质步骤是用保留色和两个秩为彩虹页建立它的假设。

[Kim 等，2018-05-22](https://arxiv.org/abs/1805.08424)研究局部与全局有界染色下的彩虹嵌入。本题中单点同色度可很大。[Maezawa、Saito，2025-02-02](https://arxiv.org/abs/2502.00667)研究用色数充分大时禁彩虹子图间的蕴含。这里允许零配额，且要求实现每一个指定分布。[Hou、Xiong，2026-05-31](https://arxiv.org/abs/2606.00976)在正常边染色模型中研究彩虹 Turán 数，其中扇图按三角形共一点定义。与 $K_1\vee P_m$ 的短扇阈值有模型和记号两重区别。

## 检索记录和限制

1. 用原题名、作者、arXiv 号、定义中的 g(H,k)、colour distribution sequence 及不同拼法检索网页与论文索引。按图族再查 2-tree、maximum 2-degenerate graph、cone over a tree、fan、double broom、book、prescribed edge multiplicities、class sizes、rainbow forbidden、$4/3$ 与 $5/4$，另用彩虹、退化度二、配额、扇图等中文组合。方法另查 weakly cross-intersecting set pairs 和局部列表。未检出能处理同一配额量词下全体 2-树的其他更早分类或更强一般定理。
2. OpenAlex 匹配到 [W4386655748](https://openalex.org/W4386655748)，引文请求受限。Semantic Scholar 的 arXiv 号引文接口在重试时返回空列表。Crossref 题名查询的前三条未给出可确认的同题期刊版。这里不能据此声称没有引用、没有后续版本。检索未穷尽期刊付费全文、未索引代码和非公开交流。
3. 在 GitHub 官方代码检索中，Lean 查询 rainbowColorThreshold 与精确短语 rainbow H-free 分别命中 5 和 6 个文件，均来自 [Google DeepMind 既有形式化](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)。核对其 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean)、[Triangle](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean) 和 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。已有代码用扩展自然数下确界表达阈值，形式化了原问题和退化度二一般界。本文使用有限标号集上的最小合格起点，没有形式化两套库之间的翻译。
4. Lean 查询 rainbow、TwoTree、cubeScale 联合无命中。rainbow、degeneracy、5/4 联合只命中矩阵项目中的 CriticalQuadric。TeX 中 rainbow 配 double broom，rainbow H-free 配 2-tree 均未命中。Rocq 和 Isabelle 常用后缀的 rainbow H-free 查询均无命中。代码检索连部分同系列公开库都未显示，因此另外核对了上列 GitHub 提交。未检出重合不能确认首次形式化。

**结论。** 本次把双端延伸、相应同时强迫及剩余图族的匹配阶列为新增内容。其余定理区分为整合、直接推论和既有输入。未经过外部同行评审，不宣称世界首创、首个形式化或已解决全部退化度二问题。
