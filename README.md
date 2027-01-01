# Rainbow quota thresholds for three cycles and for two linked bouquets

[中文说明](README.zh-CN.md) · [Paper](PAPER.md) · [Proof index](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification](verification/check.txt)

In a chain of three fixed cycles, the threshold for avoiding a rainbow copy has the triangle order unless all three cycles are triangles. Subdividing any one edge of the three-triangle chain raises the order. Two bouquets joined by a path of length two attain the smaller order when each contains at least two triangles.

For a fixed graph $H$, let $g(H,k)$ be the least $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $\binom n2$, some edge-colouring of $K_n$ realizes these exact counts and has no rainbow copy of $H$. All edges of the copy have to be differently coloured. Copies need not be induced. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

![Cycle lengths and the distance-two bridge. Red dots denote the two junctions.](figures.svg)

Write $S=(k^4/\ln k)^{1/3}$ and $F=\sqrt{k^3/\ln k}$.

* **Three cycles.** The middle cycle has two distinct marked vertices. Each carries a terminal cycle. The [classification](Rainbow/Normal.lean#L96) gives $\Theta(F)$ for every choice of lengths and marks except three triangles. The three-triangle case has order $\Theta(S)$ by the [earlier seven-vertex theorem](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0). See the [extension](Rainbow/Change.lean#L48) allowing an arbitrary bouquet at one mark and forest attachments.
* **Two bouquets.** Join their centres by a path of length two. If each carries at least two triangles, the [matching order](Rainbow/Bridge.lean#L66) is $\Theta(S)$. Both ends may carry further cycles of any lengths. This resolves a case excluded from the earlier [end_order](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Positive.lean). The [eleven-vertex example](Rainbow/Eleven.lean#L95) satisfies the old partition condition and contains no seven-vertex chain.
* **General obstruction.** The [simultaneous upper bound](Rainbow/Block.lean#L38) requires every rainbow target to have a feedback vertex set that is an open packing. This condition is extracted directly from the earlier colouring. The new lower bound for the two-edge bridge uses the same quotas as the earlier chain but forces a path whose two ends remain available for further cycles.

The estimates concern fixed targets as $k$ tends to infinity. The [strict comparison](Rainbow/Change.lean#L75) is stated for the least thresholds. [Degree](Rainbow/Degree.lean) verifies degeneracy two. Unrestricted longer chains, all distance-two cases and the full classification at degeneracy two remain open here. There is no claim of peer review or confirmed global priority.

## Verification

The recorded run covers 95 modules and 357 named public theorems and lemmas. All 1,711 distinct declarations, including 1,345 theorem declarations, passed [transitive audit](verification/check.txt#L13194) and [kernel replay](verification/check.txt#L13294). Counts include inherited modules. The axiom union is `propext`, `Classical.choice`, `Quot.sound`.

Use Git, Python 3.10 or newer, and Lean 4.19.0 at commit `6caaee842e94`. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin the compiler and nine packages. With elan installed and no existing package cache, run the following in a fresh checkout.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Data.Nat.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
python demo.py
```

To use existing clean pinned checkouts with built dependencies, run `python verify.py --packages PATH_TO_PACKAGES`. Add `--record` to write [verification/check.txt](verification/check.txt). This is the mode used for the recorded build. [verify.py](verify.py) starts from an empty project build directory, enforces a single Lean thread and treats warnings as errors. [Audit.lean](Audit.lean) prints definitions, theorem statements and individual axiom checks, and audits the full transitive axiom union. [Replay.lean](Replay.lean) resubmits all project declarations to a base environment containing only external imports. Repeated generated theorems are accepted only with identical statements and proofs. The Lean kernel and the pinned external imports are the trust base.

The [illustrative program](demo.py) has no external Python dependencies. Its [output](verification/examples.txt) checks the graph labels and the open packing test on the small witness. No Lean proof uses its output.

Released by QingCaiA with research, proofs, verification and writing contributions from OpenAI Codex. [MIT for code](LICENSE) · [CC BY 4.0 for text and figures](https://creativecommons.org/licenses/by/4.0/) · [Dependencies and notices](NOTICE.md)
