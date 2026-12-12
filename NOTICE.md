# Attribution and licensing

QingCaiA, *Subdivided triangle chains and two bouquets at distance two*, 13 December 2026. OpenAI Codex contributed to the mathematical investigation, proofs, Lean formalization, verification, literature searches, examples, diagram and writing. This attribution carries no claim of peer review or priority.

* The Lean source, Python scripts and configuration are © 2026 QingCaiA under the [MIT license](LICENSE).
* The article, explanatory text, diagram and reports are © 2026 QingCaiA under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit QingCaiA, link this [repository](https://github.com/QingCaiA/rainbow-cycle-corridors) and the licence, and indicate any changes.
* Third-party works retain their own terms. Only external dependency references are included. No external package checkout, toolchain binary, cache or downloaded article is distributed here.

## Sources of the proofs

The framework is drawn from two public, MIT-licensed repositories of the same copyright holder. The original MIT text is retained without change. The article builds on their CC BY 4.0 papers. The attribution for the shared dependency list below is [the earlier notice](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/NOTICE.md).

1. [Rainbow triangle chains, c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0). Of the 76 original `Rainbow/` modules, 73 are unchanged. `Forcing` now proves the path and fork together, `ModuleColor` retains the equalities inside the monochromatic set, and `SplitOne` exposes its acyclicity lemma. `verify.py`, `Replay.lean`, the package configuration and the licence are unchanged. The umbrella imports and audit have been extended. The supplementary project of that release is not required.
2. [Rainbow cactus order, 6e25c99](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233). `Stem` is unchanged. `FreeBridge` includes `bridge_room` from its `Connect` module and exposes `free_walk`. See also [the prior attribution](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/NOTICE.md) for the earlier friendship, windmill and cycle projects.

The sixteen added modules `Block`, `Bridge`, `Change`, `Circuit`, `Degree`, `Eleven`, `Escape`, `Join`, `Marking`, `Normal`, `Parallel`, `Rims`, `Roads`, `Run`, `Shift` and `Vectors` contain this paper's results and supporting work. The arguments adapt, among others, earlier star, path, peeling, incidence, gluing and packet lemmas. The [proof index](CLAIMS.md) and [comparison](PRIORITY.md) distinguish the inherited parts and new claims.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
