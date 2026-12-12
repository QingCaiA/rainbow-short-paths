# Attribution and licences

Copyright © 2026 QingCaiA. The Lean sources, build configuration and verification tools in this repository are released under the [MIT licence](LICENSE). The research paper, explanatory text, README files, result map and priority review are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please credit QingCaiA, link the licence and indicate changes. Suggested citation — QingCaiA, *Packing short rainbow paths with prescribed colour counts*, 13 December 2026, [source and proof archive](https://github.com/QingCaiA/rainbow-short-paths).

OpenAI Codex contributed to the research design, derivations, formal proofs, testing, literature searches and writing. This work has not received external peer review. The proof checks concern the statements encoded in Lean. They confer no priority or endorsement.

## Included sources

Both pinned baselines were published under MIT by QingCaiA. The original MIT notice is retained in full in [LICENSE](LICENSE).

* [rainbow-book-quotas, 63770dba3aa99f14d206d3d3ae99503dfb4b5ed1](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) supplies 35 unchanged Lean modules in `Rainbow/`. They are AnyBudget, Basic, BookGraph, Budget, Charges, Counts, Delete, Embed, EmbedDefs, EmbedGraph, EmbedRings, Finite, Graph, Harmonic, Packing, Paired, Payments, Peel, Realize, Rectangle, Return, Shield, Simultaneous, SpineDegree, Spines, Star, Threshold, Tips, Trail, Upper, UpperCuts, UpperGrowth, UpperPlan, UpperPotential and UpperSplit. Some supply background imported by the original graph interface. See the [book provenance](https://github.com/QingCaiA/rainbow-book-quotas/blob/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1/NOTICE.md) for earlier sources.
* In `FanBudget` the integer scale proof has an additional lower cutoff for the small colour cap. `Allocation` adapts Exact and BookUpper to preserve the new common labels, with the same integer allocation. `Outside` adapts SpineDegree and Tips to relations with exceptions. `Layers` uses the star exclusion from Transfer, and `SparseBound` uses the two-ended accounting of BookLower.
* [rainbow-book-gluing, 25b90c5021e0eb97e23fdc9f39512eaf35f11d05](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) supplies the aggregate induction framework of GemLayers and the finishing framework of GemLower. The new proofs replace the local hypothesis, estimates for exceptions and terminal bound. Rich and Orders adapt the budget transfer and threshold arguments of Supply and Criterion. See its [source history](https://github.com/QingCaiA/rainbow-book-gluing/blob/25b90c5021e0eb97e23fdc9f39512eaf35f11d05/NOTICE.md).
* The latter snapshot also supplies the toolchain, Lake files, Git file rules, `verify.py` and `Replay.lean`. The audit uses its declaration traversal with an updated inventory. No Git history, compiled package, external dataset or proof from the Google DeepMind library is bundled.

The [proof map](CLAIMS.md) separates inherited material from the results of this paper. The research note restates the needed inherited arguments in its own words and identifies their sources. Earlier articles and project documentation retain their original terms.

## External dependencies

Lean and the external Lake packages are separate installations. [Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0) and the nine package commits in the [manifest](lake-manifest.json) are pinned. The package checkouts retain their own licences. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE), aesop, batteries, Qq, plausible, importGraph, proofwidgets and LeanSearchClient use Apache-2.0. Cli uses MIT.
