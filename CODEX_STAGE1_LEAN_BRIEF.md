# Codex Formalization Brief: Stage 1 — Unconditional All-Scales EPS Asymptotics (Ω, ω, τ) in Lean 4.36.0

## Objective
Formalize **Stage 1** (All-Scales Unconditional Erdős–Pomerance–Sárközy Asymptotics for $\Omega$, $\omega$, and $\tau$, plus the uniform Local Limit Theorem for $\Omega, \omega$) completely in Lean 4.36.0 in `/Volumes/External/Research/math/all-scales-eps-elliott/`.

Read `/Volumes/External/Research/math/all-scales-eps-elliott/docs/STAGE1_ALL_SCALES_EPS_PROOF.md` and `/Volumes/External/Research/math/all-scales-eps-elliott/scripts/verify_stage1_math.py` first.

## Hard Engineering & TCB Guardrails (NON-NEGOTIABLE)
1. **Toolchain**: Lean `v4.36.0` + Mathlib `fc4f59e5` (`.lake/packages` is ALREADY symlinked to `/Volumes/External/Research/math/buchstab-switching/1+1/.lake/packages`). Do NOT re-download Mathlib or overwrite `.lake/packages`.
2. **TCB Gate**:
   - **ZERO** `sorry`, `admit`, `native_decide`, `Float`, `unsafe`, `@[implemented_by]`, `set_option backward.*`, or custom `axiom` declarations anywhere in the repo!
   - Every exported theorem must be checked in `VerifyAll.lean` via `#print axioms` and have axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
   - Zero compiler warnings (`lake build` clean).
3. **Compilation & Memory Discipline (macOS M4 Pro, 24 GB)**:
   - Put at the top of EVERY `.lean` file:
     ```lean
     set_option autoImplicit false
     set_option relaxedAutoImplicit false
     set_option Elab.async false
     ```
   - **NEVER** `import Mathlib` monolithically! Always use targeted `Mathlib.*` imports (e.g. `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.NumberTheory.ArithmeticFunction.Misc`, `Mathlib.Analysis.InnerProductSpace.Adjoint`, etc.).
   - Keep EVERY `.lean` file **≤ 450 lines** (prefer 150–350 lines). Split cleanly along mathematical boundaries.
   - Wrap `lake build` / `lean` commands in `timeout 180` and compile incrementally module by module (1 `lean` process at a time).
4. **Honest Published Literature Interfaces (ZERO Circularity, ZERO Hidden Claims)**:
   - Place ALL classical published analytic inputs in `lean/AllScalesEPSElliott/LiteratureInputs.lean` as explicit typed `Prop` structures (NOT `axiom`s!).
   - **Strictly permitted published inputs** (every single one must correspond accurately to a real published theorem, with exact DOI/arXiv citation in docstrings):
     1. `ModFiveThetaInput`: Prime Number Theorem mod 5 (Koukoulopoulos 2019, Thm 12.1; same interface as OpenAI 007).
     2. `MRTShortExponentialInput`: Corrected Matomäki–Radziwiłł–Tao (2015 / `arXiv:1503.05121v3`, Thm 1.7) short exponential-sum mean with exact cutoff $Q = \min((\log X)^{1/125}, (\log H)^5)$ and $\sup_\alpha$ outside the integral.
     3. `ColemanVKPrimeSumInput`: Vinogradov–Korobov / Coleman (1990, *Mathematika* 37, Thm 2) + Siegel theorem prime reciprocal cancellation $\left|\sum_{\exp((\log X)^{3/4}) \le p \le X/2} \chi(p) p^{it}/p\right| \le C$ for $q \le (\log(2X^2))^{1/125}$, $|t| \le X^2$ ($\chi$ non-principal or $|t| \ge 2\log\log X$).
     4. `ClassicalPNTPrimeSumInput`: Classical PNT partial summation $\left|\sum_{\exp((\log X)^{1/2}) < p \le X/2} p^{it}/p\right| \le C$ for $(\log X)^{-1/2} \le |t| < 2\log\log X$, plus Mertens' theorem $\sum_{p \le y} 1/p = \log\log y + M_0 + O(1/\log y)$ (`MertensInput`).
     5. `TruncatedGraphTraceInput`: OpenAI 007 (Sept 2026, §§02, 04–06; Braverman 2010 + HR21 forest code) real positive nonbacktracking Hilbert–Schmidt trace bound $\mathbb E_I \|(H^+)^k\|_{\mathrm{HS}}^2 \le (K (C_2 \sqrt W)^J)^{2k}$ for any disjoint prime bands $P_1,\dots,P_J \subset [H_0, e^L]$ with $W \le V_i \le 2W$, any truncated padding set $Q_C \subset (L^C, e^L]$, and any modulus $1 \le l \le e^L$ coprime to $P \cup Q_C$. (NOTE: We MUST PROVE FROM SCRATCH in Lean the reduction from this real nonnegative trace bound to our directed complex operators $A_d^+, A_d^-$ with arbitrary deterministic unimodular weights $|a_{d,q}| \le 1$, the noncommuting transfer lemma `q:noncommuting`, the weighted Schur row bounds, and the block-averaging prefix bound!)
     6. `FundamentalSieveLemmaInput` (Friedlander–Iwaniec *Opera de Cribro* Thm 6.12) & `SmoothNumberTailInput` (de Bruijn / Rankin smooth-part tail $\mathbb P(n_{\le z} > x^{1/R^{1/4}}) \ll \exp(-c R^{1/4})$ and $n_{\le w} > \exp(U^{1/4})$ tail).
   - **FORBIDDEN** in `LiteratureInputs.lean`: Do NOT smuggle in any all-scales correlation theorem, any EPS asymptotic, any local limit theorem, any $Q_C$ anti-concentration lemma, any phase-distance bound, or any CRT decomposition! Those MUST ALL be **PROVED FROM SCRATCH** in Lean 4.36.0!

## Required Modules (Every Single One Fully Proved, 0 sorry, 0 axioms)

Build under `lean/AllScalesEPSElliott/`:
1. **`Defs.lean`** — Exact Mathlib-grounded definitions of `omega` ($\omega(n)$ = number of distinct prime factors), `bigOmega` ($\Omega(n)$ = total prime factors with multiplicity), `tau` ($\tau(n) = (\mathrm{divisors}\, n).\mathrm{card}$), smooth part `smoothPart w n`, rough part `roughPart w n`, `bigOmegaAbove w n`, `additiveChar α n = e(α n)`, `squaredDistance f g X`, `countEqOmega`, `countEqBigOmega`, `countEqTau`, `countDiffBigOmega`, `countDiffOmega`, and the exact odd-part constant `cTau`.
2. **`LiteratureInputs.lean`** — The 6 honest published literature `Prop` interfaces above, carefully audited for zero edge-case bugs.
3. **`TruncatedPadding/`** (3–4 clean modules, all proved from scratch):
   - `MassRetention.lean`: $Q_C = \{L^C < p \le e^L : p \not\equiv 1 \bmod 5, p \nmid l\}$, Markov inequality on tilted weights proving $\frac{1}{2}SV_* \le S_0 \le SV_*$.
   - `AntiConcentration.lean`: **Sol's exact piecewise integral proof** of $\int_{-2}^2 \varphi(t)\,dt \ll L^{-1} + (C\log L / L)^{6/5} \ll L^{-1}$ (splitting $|t| \le 1/B_0$ and $1/B_0 < |t| \le 2$, proving exact $O(L^{-1})$ bound with zero $\log L$ loss!).
   - `NonCoprimeError.lean`: Exact non-coprime defect bound $\le 4\sum_{p \mid r}(1/p + 1/Y) \ll \log L / L^C$ for arbitrary 1-bounded multiplicative (non-completely-multiplicative!) functions $f_1, f_2$, and total bin/subset aggregation $\ll SV_* L^{-8}$.
4. **`DirectedSpectral/`** (4–5 clean modules, all proved from scratch):
   - `HermitianSplit.lean`: For any finite-dimensional matrix $U_d$ with strictly upper-triangular support ($n' > n$) and unimodular weights $|a_{d,q}| \le 1$, prove $A_d^+ = U_d + U_d^*$ and $A_d^- = i(U_d - U_d^*)$ are self-adjoint, $U_d = \frac{1}{2}(A_d^+ - i A_d^-)$, entrywise $|A_d^+| = |A_d^-|$, and deterministic unimodular phase factor-out preserves the trace word majorant.
   - `NoncommutingTransfer.lean`: **Full self-contained proof** of OpenAI 007 Lemma `q:noncommuting`: $\|P(\sum_i B_i) P\| \le 3\max\{a, b, \rho(\mathscr B)\}$ on finite-dimensional complex inner product space!
   - `WeightedSchurAndBlocks.lean`: Weighted Schur inequality (`q:weighted-rows`), two-vector Cauchy–Schwarz testing (`g_{1,t}, g_{2,t}`), and exact block overlap multiplicity $m_N(n, r) = M - r$ with prefix error $O(D_L(R_L/M + M/N + 1/T))$.
   - `PaddingBackwardInduction.lean`: Exact backward induction proof of `q:padding-sum` ($\le K^m$) for arbitrary $Q_C$ and arbitrary deterministic unimodular edge weights $|a_{d,q}| \le 1$.
5. **`HighFrequency/`** (3–4 clean modules, all proved from scratch):
   - `RoughCenteringGrowingL.lean`: Rough-integer Fourier bound with arbitrary unimodular weights $a_z$ (`|a_z| <= 1`), residue class $\ell^1$-norm $= 1$, explicit $l$-splitting giving centering error $O(SV_*(\eta + X^{-1} + L^{-8} + l \cdot 2^J \eta^{-1} L^{-1/20}))$.
   - `ThreeRegimePhaseDistance.lean`: Full proof of the **Three-Regime Unconditional Phase Distance Lower Bound** $D(f_\alpha, \chi n^{it}; X/2)^2 \ge c_2 \alpha^2 U$ (and $\ge c_2 \sqrt U$ for $|\alpha| \in [U^{-1/4}, 1/2]$) uniformly for $q \le (\log(2X^2))^{1/125}$, $|t| \le X^2$, directly from `ColemanVKPrimeSumInput`, `ClassicalPNTPrimeSumInput`, `MertensInput`.
   - `UniformHighFreqCorrelation.lean`: Assembly of the **Uniform Unit-Phase High-Frequency Correlation Theorem** with $L = \exp(\kappa \sqrt U)$ and $1 \le l \le \exp(4 U^{1/4})$, $P^+(l) \le w \le U$: proves $|x^{-1}\sum_{x \le n < 2x} \mathbf 1_{n \equiv b \pmod l} g_0(n)\overline{g_0(n+1)}| \ll \exp(-c_3 \sqrt U)$ for EVERY $x \in [\sqrt X, X]$ and $|\alpha| \in [U^{-1/4}, 1/2]$ (covering both completely multiplicative $\Omega_{>w}$ with $B$-coprimality gate AND non-completely-multiplicative $\omega$!).
6. **`LowFrequency/`** (4–5 clean modules, all proved from scratch):
   - `ExactSmoothCRT.lean`: **Full zero-assumption proof** of the exact $2^{\omega(d_0 d_1)}$-term coprime smooth-part CRT indicator bijection:
     $\mathbf 1_{n_{\le w}=d_0 \land (n+1)_{\le w}=d_1} = \mathbf 1_{(n,B)=1}\mathbf 1_{(n+1,B)=1}\sum_{r_0\mid\mathrm{rad}(d_0)}\sum_{r_1\mid\mathrm{rad}(d_1)}\mu(r_0)\mu(r_1)\mathbf 1_{d_0 r_0\mid n}\mathbf 1_{d_1 r_1\mid n+1}$,
     plus $\gcd(d_0 r_0, d_1 r_1) = 1$ and $l \mid d_0^2 d_1^2$, $P^+(l) \le w$.
   - `FourierCutoffAndPoisson.lean`: Corrected $1/R$ Fourier inversion $\int \eta(R\alpha) e(\alpha m)\,d\alpha = \frac{1}{R}\widehat\eta(2\pi m / R)$ and Poisson summation $\sum_m \frac{1}{R}\widehat\eta(2\pi m / R) = 1$ ($R > 2$), plus Schwartz mean-value error bound for replacing $\Omega_{>w}$ by $\Omega_{w < \cdot \le z}$.
   - `LocalLimitTheorem.lean`: Explicit independent prime jump variables $\mathbf b_p$ (BOTH geometric $\Omega$ and $\{-1,0,1\}$ $\omega$), exact mean $0$ and variance $2/p + O(1/p^2)$, characteristic function Gaussian approximation + tail bound, Gaussian integral $\int_{\mathbb R} e^{-4\pi^2\alpha^2 - 2\pi i y\alpha}\,d\alpha = \frac{1}{2\sqrt\pi} e^{-y^2/4}$, proving the quantitative Local Limit Theorem uniformly in $m \in \mathbb Z$.
   - `TauOddPartConstant.lean`: Squarefree $>w$ reduction ($\tau(n) = \tau(n_{\le w}) 2^{\Omega_{>w}(n)}$), global smooth deletion $E_{\mathrm{smooth}}(x)$ before splitting across $(d_0, d_1)$, first-moment $\tau(n_{\le w}) \le U$ truncation, exact Euler factor identity $\frac{\varphi(p^{a_0+a_1})}{p^{2(a_0+a_1)}} = (1-1/p)p^{-(a_0+a_1)}$ ($a_0+a_1 \ge 1$), and convergence of $c_\tau = \Pr(\sum_p \mathbf C_p = 0)$ with truncation tail $O(1/w)$.
7. **`Assembly/`** (2–3 clean modules, all proved from scratch):
   - `DyadicToPrefix.lean`: Exact exception-free dyadic-to-prefix telescoping from $[x, 2x)$ ($\forall x \in [\sqrt X/2, X/2]$) to $[1, X]$ using $\log\log(X/2^{k+1}) = \log\log X + O(1)$ and geometric summation.
   - `AllScalesEPSMain.lean`: **The 4 Crown Theorems**:
     - `all_scales_eps_bigOmega`
     - `all_scales_eps_omega`
     - `all_scales_eps_tau`
     - `all_scales_llt_bigOmega_and_omega`
   - `VerifyAll.lean`: Imports everything and runs `#print axioms` on EVERY exported public theorem.
8. **`AllScalesEPSElliott.lean`** (root library file importing all modules).

## Deliverable & Verification Checklist
Before finishing, you MUST run and verify ALL of the following:
1. `timeout 180 lake build` succeeds cleanly with **0 errors and 0 warnings** (including cold check on `VerifyAll.lean`).
2. Every single `#print axioms` output in `VerifyAll.lean` is strictly a subset of `[propext, Classical.choice, Quot.sound]`.
3. Hygiene grep across all `lean/**/*.lean` confirms:
   - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Float`, `0` `axiom `, `0` `set_option backward`.
   - Every file `≤ 450` lines.
4. Write a concise `STAGE1_FORMALIZATION_REPORT.md` in `/Volumes/External/Research/math/all-scales-eps-elliott/` summarizing module counts, line counts, theorem counts, `#print axioms` verification, exact literature inputs used, and any mathematical refinements discovered during formalization.
5. Make a local git commit inside `/Volumes/External/Research/math/all-scales-eps-elliott/` (do NOT touch `goldbach-factgraph` or push anything).
