# Upstream Attribution (`CGandGameEngineLearner/goldbach-proofs`)

The Lean 4 files in this directory are vendored from the open-source
[`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)
repository under the **Apache License, Version 2.0**:

## Batch 1 — Commit `b8f12b89085a8e17c41dca5b8c5e281e3284838a`

1. `AnalyticToolsSummationAbel.lean` (minor warning fix: unused binding `hC` renamed to `_hC`)
2. `AnalyticToolsSummationEulerMaclaurin.lean` (verbatim)
3. `PrimeDistributionChebyshev.lean` (verbatim)
4. `KcOmegaFundamentalSieve.lean` (verbatim)
5. `CanfieldErdosPomerance1983SmoothNumbersUniform.lean` (verbatim proof with 5 cosmetic linter silence options for Lean `v4.36.0` zero-warning builds)

Used via `Community/MertensBridge.lean`, `Community/FundamentalSieveBridge.lean`, and
`Community/SmoothNumberTail{Helpers,Sieve,Proof}.lean` to formally discharge
`MertensInput`, `FundamentalSieveLemmaInput`, and `SmoothNumberTailInput`.

## Batch 2 — Commit `22b6047970b32bf741b4381b3250bb02f847ca40` (Pure-Mathlib G2 & G3)

6. `EpsOai007TruncatedSiteWeight.lean` (verbatim pure-Mathlib proof of `L-erdos-eps-oai007-truncated-site-weight`, G3)
7. `EpsOai007DeletedEnvelope.lean` and `EpsOai007DeletedEnvelope/{Defs,DegBounds,PrimeCosine,DensBound,RareWalks}.lean` (verbatim pure-Mathlib proof of `L-erdos-eps-oai007-deleted-envelope`, G2; only internal module import paths adjusted and `linter.unusedVariables false` added on the top-level file for Lean `v4.36.0` zero-warning builds)

Used via `Community/Oai007CutAndSiteBridge.lean` (`proved_oai007_truncated_site_weight`,
`proved_oai007_deleted_envelope`, `oai007Input_of_wordwiseTrace`) to unconditionally
discharge both the deleted-edge envelope bound (G2) and truncated site-weight mean bound (G3)
inside `OpenAI007WordwiseTraceAndCutInput`, leaving only the wordwise trace moment (G1).
