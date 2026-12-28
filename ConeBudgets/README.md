# Growing budgets separate the gem and the three-page book in rainbow avoidance

增长预算下宝石图与三页书的分阶

Fix a target H that is a 2-tree on at least five vertices with a universal vertex and integers k ≥ 1, m ≥ 1, t ≥ 0 and f ≥ 0, and put s = m + f. Consider the least nonnegative integer N such that at every n ≥ N, every list of k nonnegative integer colour counts summing to n(n−1)/2 admits an exact edge colouring of the complete graph on n vertices for which one can delete at most t vertices and exclude at most f colours so that, using only the remaining vertices and colours, no m vertex-disjoint copies of H remain with all edges of H mutually distinct in colour across all copies. For the gem, the cone over a four-vertex path, there exist constants c > 0 and k₀ such that for all k ≥ k₀ and all m ≥ 1, t, f ≥ 0 with max(s, t) ≤ c k, the threshold has order min{(k^4/s)^(1/3), k²/max(1, t)} uniformly. For k = q^12, s = q³ and t = 0 as the positive integer q → ∞, for every split of s into m and f, the orders are q^15 for the gem and q^16 for the three-page book. The Lean classification for fixed 2-trees on at least five vertices with a universal vertex uses the four-vertex paths in the tree left by removing that vertex and the degrees at the ends of any edge common to all those paths.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

See [Wu and Yan](https://arxiv.org/pdf/2309.05606#page=2) and [the earlier budget framework](https://zenodo.org/records/25681083). The book case uses the companion [mixed packing project](https://github.com/QingCaiA/rainbow-triangle-ranks).

[数学报告](研究结论.md) · [复现和验收](复核与验收.md) · [Previous archive](https://zenodo.org/records/25135693)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
