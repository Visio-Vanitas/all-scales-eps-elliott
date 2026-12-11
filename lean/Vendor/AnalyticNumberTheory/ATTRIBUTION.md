# Upstream Attribution — `AnalyticNumberTheory-Lean` (Minimal 76-Module Cone)

This directory contains the verbatim 76-module minimal transitive dependency cone extracted from
[`lixiang90/AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean)
(as mirrored under `lean/Migrated/lixiang90/AnalyticNumberTheory-Lean/` in
[`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)
at commit `d8ad9df36`), licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)).

These 76 pure-Mathlib modules (zero GRH, zero `sorry`, zero custom axioms) supply the unconditional
Siegel–Walfisz theorem (`SiegelWalfisz.lean`), Prime Number Theorem in Arithmetic Progressions
(`ArithmeticProgressions.lean`), Dirichlet $L$-function Vinogradov–Korobov strips
(`VinogradovStrips.lean`), zero-free region (`ZeroFreeRegion.lean`), and Perron contour machinery
(`HalfIntegerPerron.lean`, `PerronRectangle.lean`) used by `AllScalesEPSElliott.Community.AntBridge`
to unconditionally discharge `ModFiveThetaInput` and `ColemanVKPrimeSumInput`.
