# Simultaneous bounds on short rainbow paths under colour quotas

[中文摘要](README.zh-CN.md) · [Paper and proofs in Chinese](PAPER.md) · [Claim map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification log](verification/check.txt)

One colouring can limit the number of short paths in every rainbow subgraph simultaneously. For any set of $s\ge1$ designated vertices, called poles, at most $2s-1$ pairwise edge-disjoint paths of length one or two can join distinct poles. Internal vertices may coincide or be poles themselves.

For every $k\ge1$ and $n\ge12288k^{4/3}$, every ordered list of $k$ nonnegative integers summing to $\binom n2$ admits such a colouring of $K_n$ with those exact colour counts. The least eventual threshold for this simultaneous restriction is [of order $k^{4/3}$](Rainbow/Uniform.lean#L44).

## Individual graphs

Let $S(F)$ subdivide every edge of a loopless multigraph $F$ exactly once, with a different new vertex per edge. The parameter $g(H,k)$ of [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606v1#page=2) is the least $N$ such that at every $n\ge N$ every such list has a realization avoiding a rainbow copy of $H$, with infinity allowed. Copies need not be induced.

For every fixed bipartite multigraph $F$ with one part of size at most four, there is an integer $L>0$ such that at $n=\lfloor k^{4/3}/L\rfloor$ a realizable list forces a rainbow $S(F)$ in every realization, for all sufficiently large $k$. If some $s\ge1$ vertices of $F$ span at least $2s$ edges counted with multiplicity, then [the bounds match](Rainbow/Orders.lean#L85). In particular,

$$
g(S(K_{3,t}),k)=\Theta_t(k^{4/3})\quad(t\ge6),\qquad
g(S(K_{4,t}),k)=\Theta_t(k^{4/3})\quad(t\ge4).
$$

For $K_{3,6}$, the nine original vertices support eighteen two-edge paths after subdivision. The limit is seventeen. Every pair in the subdivided graph has at most one common neighbour, and every vertex subset satisfies the earlier numerical palette test. [Boundary proofs](Rainbow/Boundary.lean)

## Packing bound and matching constructions

* [Common labels](Rainbow/Fence.lean) in the [book construction](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) give a joint [injective assignment](Rainbow/PackingLaw.lean#L24). Its [converse](Rainbow/Sharp.lean#L123) for one-subdivisions concerns the unrestricted template, with no prescribed counts. Equality is attainable at every pole count at least two. Paths of length three have [no analogous bound](Rainbow/Limits.lean#L54) in this template.
* A [finite mass estimate](Rainbow/SparseBound.lean#L36) allows pairs with no hitting list at all. The exceptional relation has bounded four-fold common neighbourhoods in both directions. A fourth-moment estimate controls exceptional observers in each layer and the rectangular incidence count in the final layer.
* The resulting [rich complete bipartite graph](Rainbow/Rich.lean#L64) supports repeated choices of two-edge paths after excluding arbitrary bounded sets of colours. The [embedding](Rainbow/Subdivide.lean#L60) preserves distinct vertices and global colour injectivity.

The parameter ranges are sufficient. No converse for the actual quota threshold, full classification of degeneracy two, sharp leading constants, peer review or priority certification is claimed.

## Reproduction

Use [Lean 4.19.0](lean-toolchain), Git, Python 3.10 or newer and the nine commits in [lake-manifest.json](lake-manifest.json). With the pinned Lake packages already checked out and built, run from the repository root

```sh
python verify.py --packages .lake/packages
```

The package directory may instead point to an existing compatible cache. From a new checkout with the pinned toolchain and access to upstream packages, `lake exe cache get` prepares the mathlib cache. Keep the committed manifest. No additional Python modules or solver are required. `--record` writes `verification/check.txt` only after success.

[verify.py](verify.py) checks versions and tracked package files, audits the source inventory, and compiles into an empty temporary directory with one Lean worker and warnings treated as errors. [Audit.lean](Audit.lean) prints definitions, public statements and their axioms, then checks the transitive union over every declaration in the project. [Replay.lean](Replay.lean) replays those declarations in a new environment importing only external dependencies. It rejects project axioms and unsafe or partial declarations. External compiled packages are reused. The verifier compares input hashes before and after the run.

The recorded build covers 51 modules and 252 explicitly named public theorems and lemmas. Replay covers 961 distinct declarations including 750 theorem declarations. One repeated equation theorem, `Rainbow.Cuts.spend.eq_1`, has identical type and proof in its two modules. The axiom union contains only `propext`, `Quot.sound` and `Classical.choice`.

QingCaiA · 13 December 2026 · Research, formalization and writing with OpenAI Codex assistance. [MIT for code, CC BY 4.0 for the paper and documentation](NOTICE.md).
