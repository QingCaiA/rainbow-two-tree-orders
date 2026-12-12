# Rainbow quota thresholds for all fixed 2-trees

[中文说明](README.zh-CN.md) · [Paper and proofs in Chinese](PAPER.md) · [Lean theorem map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification](verification/check.txt)

For fixed $H$, let $g(H,k)$ be the least $N$ such that **for every** $n\ge N$ **and every** ordered vector of $k$ nonnegative integers summing to $\binom n2$, there is an edge colouring of $K_n$ with exactly these colour class sizes and no rainbow copy of $H$. Copies need only preserve the edges of $H$. If no such $N$ exists the threshold is infinite. See [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

## Classification

Start a 2-tree with an edge. Each new vertex joins exactly the two ends of a previous edge among the vertices already present. For every fixed 2-tree on at least five vertices, use this test.

| Test | Order of $g(H,k)$ |
|---|---|
| No universal vertex | $\Theta_H(k)$ |
| Delete a universal vertex. The resulting tree has no four-vertex path, or there is an edge in every such path whose two ends each have degree at most two in the tree | $\Theta_H(k^{4/3})$ |
| A universal vertex exists and the preceding tree test fails | $\Theta_H(k^{5/4})$ |

The test uses **edge** intersection, and degrees after removing the universal vertex. Any universal vertex gives the same answer. The same three equivalences hold for every 2-degenerate graph on $m\ge5$ vertices with $2m-3$ edges. On three and four vertices the triangle and diamond have the known order $\Theta(\sqrt{k^3/\log k})$. A single edge has infinite threshold for positive $k$.

* [All sizes](Rainbow/Decision.lean#L51) and [the three iff statements with arbitrary constants](Rainbow/OrdersIff.lean#L85).
* [Maximum edge count](Rainbow/OrdersIff.lean#L89), [a local dense subgraph test](Rainbow/Blocks.lean#L79) and [a two-ended construction with extra books](Rainbow/TwoEnds.lean#L208).
* [Cones over paths on 4, 5 or 6 vertices](Rainbow/Brooms.lean#L44) have order $k^{4/3}$. The [known result for paths on at least 7 vertices](Rainbow/Families.lean#L75) gives $k^{5/4}$.

## What closes the gap

The [previous reduction](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Reduction.lean#L97) left cones over a four-vertex path with leaves attached only at the two ends. We prove the matching lower bound [for every pair of leaf counts](Rainbow/Brooms.lean#L9). Both ends can have leaves.

The new [forcing statement](Rainbow/Collapse.lean#L118) produces a rainbow cone over the path $b,i,j,e$ with root $a$. On both $ab$ and $ae$ a fresh triangle is available after excluding any bounded set of colours. The root also supports fresh spines. This gives a single quota vector for an entire bounded family of targets.

The main step is [a local implication](Rainbow/Collapse.lean#L73) from failure of this configuration to the bounded lists required by an [existing counting lemma](Rainbow/GemLower.lean). On a spine $az$, a page $i$ carries the colour pair of $ai,zi$. Extend from $i$ while allowing the colour of $zi$ to stay available. When joining two pages, protect the second reserved colour during the first extension. Two failure ranks then turn any obstruction to joining disjoint pairs into a directed list intersection. An [elementary covering lemma](Rainbow/Transversal.lean) bounds all the resulting exceptions independently of the host size. [Sections 2–5](PAPER.md) give the argument with the budgets and quantifiers.

General 2-degenerate targets remain open. The [chain of three triangles sharing vertices](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) has a logarithmically corrected order outside this classification.

## Reproduction

The [fresh build](verification/check.txt#L128) covers 104 modules and 424 named public theorems and lemmas, including 31 in this contribution. The [transitive audit](verification/check.txt#L2594) and [kernel replay](verification/check.txt#L2702) cover 2,021 distinct project declarations including 1,603 theorem declarations. A repeated theorem was checked for identical type and proof. Counts include inherited modules. [Input digests and final result](verification/check.txt#L2703).

Use Lean 4.19.0 (commit `6caaee842e94`), Git and Python 3.10 or newer. The [Lake manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and eight further packages. With the pinned toolchain available on PATH, run in this directory

```sh
lake exe cache get
python verify.py
python examples.py --self-test
```

For an existing matching package cache, run `python verify.py --packages PATH_TO_PACKAGES` instead of downloading packages. Add `--record` to write [the log](verification/check.txt) upon success.

The driver checks dependency revisions and tracked changes, rebuilds the complete source closure in an empty temporary directory with warnings fatal and one Lean thread, prints public statements and their transitive axioms, then replays project declarations in an environment containing only external imports. [Audit](Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. [Replay](Replay.lean) rejects unsafe or partial declarations and project axioms. It checks identical statements and proof terms for repeated theorem names. The pinned Lean distribution and external package build artifacts are trusted inputs. This procedure does not independently rebuild mathlib.

The [example program](examples.py) also accepts `--input FILE.json` with an object such as `{"order":3,"edges":[[0,1],[1,2],[0,2]]}`. Labels start at zero. The test covers the maximum-edge regime and reports when a graph falls outside it. These checks do not enter any Lean proof.

QingCaiA · 13 December 2026. OpenAI Codex contributed to the research, proofs, formalization and writing. This preprint has not been independently peer reviewed. No priority claim is made. Code under [MIT](LICENSE), paper and documentation under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Credits and source provenance](NOTICE.md).
