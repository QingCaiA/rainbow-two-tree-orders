# Attribution and licensing

© 2026 QingCaiA. Suggested citation — QingCaiA, *Deletion budgets and growing rainbow packings with prescribed colour counts*, 13 December 2026, [source and proofs](https://github.com/QingCaiA/rainbow-deletion-budgets).

OpenAI Codex contributed to the research, proof design, Lean development, literature searches, tests, review and writing. No independent peer review, journal acceptance or claim of established priority is implied.

The Lean files, Python scripts and build configuration use the [MIT licence](LICENSE). The paper, explanations, README files, proof map, literature report and verification logs are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit QingCaiA, link the source and licence, and indicate any changes. Prior and external materials retain their respective licences.

## Source provenance

The sole source snapshot incorporated is QingCaiA's public [rainbow-path-transfer, 34757c4be5f19607a01bd9df0a77bd94a26bc66a](https://github.com/QingCaiA/rainbow-path-transfer/tree/34757c4be5f19607a01bd9df0a77bd94a26bc66a). Its MIT notice is preserved in full in LICENSE. See the [upstream credits](https://github.com/QingCaiA/rainbow-path-transfer/blob/34757c4be5f19607a01bd9df0a77bd94a26bc66a/NOTICE.md) for source history, including rainbow-rectangle-forcing, rainbow-cactus-order and rainbow-book-gluing.

These 58 modules in Rainbow are byte-identical to that snapshot.

~~~text
Allocation Allowances Assembly Basic BookGraph Budget Certificates Charges
Connect Counts Crossing Delete Double Embed EmbedDefs EmbedGraph EmbedRings
Fence Finite Forcing FreeBridge Graph Harmonic Holes ListBound Mixed Model
Moment Orders OrdersOfJoins Packing PackingLaw Paired Payments Peel Realize
Rectangle Return Rich RootGrid Shield Simultaneous SpineDegree Spines Star
Subdivide Threshold Tips Trail Transfer TwoSets Upper UpperCuts UpperGrowth
UpperPlan UpperPotential UpperSplit Weighted
~~~

Six inherited modules were edited. AnyBudget exposes two previously private helpers. FanBudget exposes its floor estimate and factors out a construction valid throughout an interval. Outside takes an explicit fibre bound. Profile retains centres supported only by the exceptional palette for later layers. Estimate and Erasure carry these weaker caps through the mass estimate and rectangle step. All earlier parts of these modules remain credited to their original source.

The 13 added modules are Colour, Converse, CrossTrail, Damage, Limits, LocalLoss, LowerMany, Repeat, RobustOrder, ScaleLoss, TightShapes, TriangleReserve and UpperMany. Damage adapts the masking estimates from Holes. CrossTrail uses the trail extension and rooted placement interfaces. The distribution and threshold arguments adapt parts of Transfer, OrdersOfJoins and FanBudget. The other mathematical precedents are detailed in [PRIORITY.md](PRIORITY.md).

The root import and declaration inventory are new. The audit traversal, Replay.lean, verify.py, Lake files, toolchain and text rules come from the same MIT snapshot. Only required modules were retained. No other source repositories or external package checkouts are distributed.

[Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0) and the packages in [lake-manifest.json](lake-manifest.json) are separately installed dependencies. Mathlib, batteries, Qq, aesop, proofwidgets, LeanSearchClient, importGraph and plausible retain Apache-2.0 licences. Cli retains its MIT licence.
