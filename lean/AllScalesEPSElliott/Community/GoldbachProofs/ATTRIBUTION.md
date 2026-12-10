# Upstream Attribution (`CGandGameEngineLearner/goldbach-proofs`)

The five Lean 4 files in this directory are vendored from the open-source
[`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)
repository at commit `b8f12b89085a8e17c41dca5b8c5e281e3284838a` under the
**Apache License, Version 2.0**:

1. `AnalyticToolsSummationAbel.lean` (minor warning fix: unused binding `hC` renamed to `_hC`)
2. `AnalyticToolsSummationEulerMaclaurin.lean` (verbatim)
3. `PrimeDistributionChebyshev.lean` (verbatim)
4. `KcOmegaFundamentalSieve.lean` (verbatim)
5. `CanfieldErdosPomerance1983SmoothNumbersUniform.lean` (verbatim proof with 5 cosmetic linter silence options for Lean `v4.36.0` zero-warning builds)

All upstream theorem statements and proofs remain intact and are used via
`Community/MertensBridge.lean`, `Community/FundamentalSieveBridge.lean`, and
`Community/SmoothNumberTail{Helpers,Sieve,Proof}.lean` to formally discharge
`MertensInput`, `FundamentalSieveLemmaInput`, and `SmoothNumberTailInput`.
