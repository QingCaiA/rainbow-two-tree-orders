# Credits, attribution and licences

QingCaiA, *Rainbow quota thresholds for all fixed 2-trees*, 13 December 2026. OpenAI Codex contributed to the research, mathematical arguments, Lean 4 formalization, code, tests, verification, comparison with earlier work and writing. This is a research preprint without independent peer review.

Copyright © 2026 QingCaiA. The code and build files are under the [MIT License](LICENSE). The paper, README files, theorem map, literature report and explanatory materials are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please credit QingCaiA, include the licence link and identify changes.

## Code inherited under MIT

The direct source is QingCaiA's [rainbow-cone-trees, commit 5447fd8](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e). Its [notice](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/NOTICE.md) records the chain of contributions from [rainbow-book-gluing](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05), [rainbow-cone-obstruction](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81) and the earlier book, triangle-tree, cycle and separation libraries. The same copyright and permission notice is retained in full in LICENSE.

* The 93 earlier modules in Rainbow, verification driver, kernel replay program, toolchain, Lake configuration, manifest and Git rules are retained byte for byte. The root module and audit inventory have changed.
* Ten modules are added under Rainbow. Transversal, Arms and Collapse give the local argument and quota application. The last step in Collapse adapts the quota proof from Supply. TwoEnds adapts the extension steps and quota transfer from Plan and Criterion. Recognition adapts the induction in Reduction. Decision, OrdersIff, Brooms, Completion and Blocks give the classification, examples and generalizations. See [the theorem map](CLAIMS.md).
* No other repositories' working files, build products or version histories are included. The literature comparison cites public statements from [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606). This project does not import its code.

## External packages

Lean 4.19.0 and the nine [pinned dependencies](lake-manifest.json) are supplied separately and retain their respective licences. Mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries use Apache-2.0. Cli uses MIT. No package cache is distributed.
