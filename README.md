# Uniform Quantitative Binary Elliott Correlations and Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Modules](https://img.shields.io/badge/Lean-204%20modules%20%7C%2051%2C782%20lines-brightgreen.svg)](lean/AllScalesEPSElliott.lean)
[![Theorems](https://img.shields.io/badge/Verified-2%2C465%20kernel%20theorems%20%7C%200%20sorry%20%7C%200%20custom%20axioms-brightgreen.svg)](lean/AllScalesEPSElliott/VerifyAll.lean)
[![Interfaces](https://img.shields.io/badge/Interfaces-4%20%2B%20G2%2FG3%20discharged%20%7C%204%20remaining-informational.svg)](lean/AllScalesEPSElliott/Community/DischargedInputs.lean)

Preprint manuscript ([`paper/main.pdf`](paper/main.pdf), [`paper/main.tex`](paper/main.tex)) and Lean 4.36.0 formalization of:
1. **Uniform Quantitative Ordinary Binary Elliott Theorem & Two-Sided Symmetry** (`MainTheorem.lean`, `SymmetricElliott.lean`): scale-uniform bounds for arbitrary $1$-bounded complex multiplicative functions $f_1, f_2$ in arithmetic progressions with moving shift $1 \le h \le L^{1/100}$, moving modulus $1 \le l \le L^{\varepsilon_0}$ (normalized $l/X$) or unrestricted $l \ge 1$ (unnormalized $1/X$), arbitrary residue $b \in \mathbb{Z}$, and symmetric non-pretentiousness on either $f_1$ or $f_2$.
2. **Super-Polynomial Twin-$z$-Rough Binary Elliott & Liouville/Möbius Cancellation** (`RoughNumberElliott.lean`): uniform twin-$z$-rough binary Elliott correlations normalized by $l(\log z)^2 / X$, and unconditional polylogarithmic cancellation $(\log X)^{-c}$ over the twin-rough density for $\lambda$ and $\mu$ against arbitrary $1$-bounded multiplicative functions up to super-polynomial roughness $z \le \exp((\log X)^{c_z})$.
3. **Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics & Uniform Local Limit Theorem** (`AllScalesEPSMain.lean`): unconditional, exception-free real-prefix asymptotics for $\Omega(n)=\Omega(n+1)$, $\omega(n)=\omega(n+1)$, and $\tau(n)=\tau(n+1)$ (with $0 < c_\tau < 1$), together with a uniform local limit theorem for $\Omega(n+1)-\Omega(n)$ and $\omega(n+1)-\omega(n)$ over all $m \in \mathbb{Z}$, all with explicit error $O((\log\log X)^{-5/8})$.
4. **All-Scales Two-Point Application Sweep** (`Applications/`): zero-new-interface upgrades of classical 2016–2026 logarithmic-density-1 theorems to all scales with explicit rates:
   - **Joint Mod-$(q_1, q_2)$ Equidistribution & All 4 Liouville/Möbius Sign Patterns** (`SignPatternsAndModQ.lean`, `MobiusSignPatterns.lean`) on `[1, X]` and near-full closed intervals `[X, X + H]` ($X(\log X)^{-c_0} \le H \le X$) with moving $h \le (\log X)^{\theta_h}$ and AP $n \equiv b \pmod l$, $l \le (\log X)^{\theta_l}$.
   - **All-Scales $k$-Fold Piltz Divisor $d_k(n) = d_k(n+h)$ on APs** (`PiltzDivisorEPS.lean`, `ShiftedPiltzDivisorEPS.lean`) for every $k \ge 2$ (prime or composite), $h, l \ge 1$, $b \in \mathbb{Z}$ with $0 < c_{d_k}(h; l, b) < 1$ and error $O_{k,h,l}((\log\log X)^{-5/8})$.
   - **Moving-Shift AP $\omega$ LLT & Shifted AP $\Omega$ LLT** (`ShiftedOmegaLLT.lean`, `ShiftedBigOmegaLLT.lean`): uniform over $1 \le h \le \exp(c_h\sqrt{\log\log X})$ for $\omega(n+h)-\omega(n)$ and fixed $(h, l, b)$ for $\Omega(n+h)-\Omega(n)$, both with $O((\log\log X)^{-5/8})$.
   - **All-Scales 2D Joint Erdős–Kac LLT** (`Joint2DPrefixLLT.lean`): all 4 pairs $(F_1(n), F_2(n+1)) \in \{\Omega, \omega\}^2$, uniformly in $(k_1, k_2) \in \mathbb{Z}^2$ with explicit rate $O((\log\log X)^{-9/8})$ (upgrading Andreevski `arXiv:2610.28328` to all scales).
5. **Corollaries & Sharpness Counterexamples** (`Corollaries.lean`, `NecessityCounterexamples.lean`, `NecessityCRT.lean`): finite-scale quantitative inverse theorem, moving Liouville/Möbius correlations against arbitrary $1$-bounded multiplicative functions, closed-interval cancellation on $[X, 2X]$ and $[X, X+H]$, and five exact zero-input necessity counterexamples.

---

## Main Theorems

### 1. Uniform Quantitative Binary Elliott ([`Stage2Elliott/MainTheorem.lean`](lean/AllScalesEPSElliott/Stage2Elliott/MainTheorem.lean))
Let
$$M_*(f_1; X) := \inf_{\substack{1 \le q \le (\log(2X^2))^{1/125} \\ \chi \bmod q,\; |t| \le X^2}} \mathbb{D}(f_1, \chi n^{it}; X/2)^2, \qquad L := \min\!\Bigl((\log X)^{1/A},\; \exp(\kappa M_*(f_1; X))\Bigr)$$
with $\kappa = 1/40$. There exist absolute constants $A \ge 1000$, $\lambda_0 > 0$, $\varepsilon_0 = \lambda_0/4$, $\beta = \lambda_0/2$, and $C > 0$ such that for every real $X \ge 3$, every pair of $1$-bounded multiplicative functions $f_1, f_2 : \mathbb{N} \to \mathbb{C}$, every integer $1 \le h \le L^{1/100}$, and every residue $b \in \mathbb{Z}$:

- **All moduli, unnormalized** (`uniform_quantitative_binary_elliott_unnormalized`, $\forall\, l \ge 1$):
  $$\frac{1}{X}\left|\sum_{\substack{1 \le n \le X \\ n \equiv b \pmod l}} f_1(n) f_2(n+h)\right| \le C\Bigl(e^{-\kappa\lambda_0 M_*(f_1; X)} + (\log X)^{-\lambda_0/A}\Bigr).$$
- **Moving modulus, normalized** (`uniform_quantitative_binary_elliott_normalized`, $\forall\, 1 \le l \le L^{\varepsilon_0}$):
  $$\frac{l}{X}\left|\sum_{\substack{1 \le n \le X \\ n \equiv b \pmod l}} f_1(n) f_2(n+h)\right| \le C\Bigl(e^{-\kappa\beta M_*(f_1; X)} + (\log X)^{-\beta/A}\Bigr).$$
- **Fixed $(h, l)$ specialization** (`fixed_h_l_quantitative_binary_elliott`): for every fixed $h, l \ge 1$, the normalized estimate holds for all $X \ge 3$ with a constant $C_{h,l} > 0$.

**Corollaries** ([`Stage2Elliott/Corollaries.lean`](lean/AllScalesEPSElliott/Stage2Elliott/Corollaries.lean), [`Stage2Elliott/RoughNumberElliott.lean`](lean/AllScalesEPSElliott/Stage2Elliott/RoughNumberElliott.lean)):
- `uniform_quantitative_inverse_theorem`: correlation $\ge \eta \implies M_*(f_1; X) \le B_1 \log(B_2 / \eta)$.
- `moving_liouville_mobius_vs_arbitrary_multiplicative`: uniform polylogarithmic decay $(\log X)^{-c}$ for $\lambda(n)g(n+h)$ and $\mu(n)g(n+h)$ against arbitrary $1$-bounded multiplicative $g$, with $1 \le h \le (\log X)^{\theta_h}$, $1 \le l \le (\log X)^{\theta_l}$.
- `dyadic_and_near_full_interval_elliott`: prefix-subtraction bounds on $[X, 2X]$ and $[X, X+H]$ for $X(\log X)^{-\beta/(2A)} \le H \le X$.
- `superpolynomial_rough_binary_elliott` & `superpolynomial_rough_liouville_mobius_vs_arbitrary_multiplicative`: writing $P^-(n)$ for the least prime factor of $n$ ($P^-(1) = \infty$), there exist absolute constants $c_z, \theta_h, \theta_l, c, B > 0$ such that uniformly for $2 \le z \le \exp((\log X)^{c_z})$, $1 \le h \le (\log X)^{\theta_h}$, $1 \le l \le (\log X)^{\theta_l}$, $b \in \mathbb{Z}$, and arbitrary $1$-bounded multiplicative $g$,
  $$\frac{l(\log z)^2}{X}\left(\left|\sum_{\substack{1 \le n \le X,\; n \equiv b \pmod l \\ P^-(n) > z,\; P^-(n+h) > z}} \lambda(n) g(n+h)\right| + \left|\sum_{\substack{1 \le n \le X,\; n \equiv b \pmod l \\ P^-(n) > z,\; P^-(n+h) > z}} \mu(n) g(n+h)\right|\right) \le B(\log X)^{-c}.$$
- `stage1_high_frequency_from_stage2`: uniform $\exp(-c\sqrt{\log\log N})$ decay for Stage 1 high-frequency phase correlations.

### 2. Unconditional All-Scales EPS Asymptotics & LLT ([`Assembly/AllScalesEPSMain.lean`](lean/AllScalesEPSElliott/Assembly/AllScalesEPSMain.lean))
Writing $U = \log\log X$, there exists an absolute constant $K > 0$ such that for every sufficiently large real $X$:
- **Uniform Local Limit Theorem** (`all_scales_llt_bigOmega_and_omega`, $\forall\, m \in \mathbb{Z}$, $F \in \{\Omega, \omega\}$):
  $$\left|\frac{1}{X}\#\{1 \le n \le X : F(n+1) - F(n) = m\} - \frac{e^{-m^2/(4U)}}{2\sqrt{\pi U}}\right| \le \frac{K}{U^{5/8}}.$$
- **EPS Asymptotics for $\Omega$ and $\omega$** (`all_scales_eps_bigOmega`, `all_scales_eps_omega`): $m = 0$ specialization.
- **EPS–Hildebrand Asymptotic for $\tau$** (`all_scales_eps_tau`): $0 < c_\tau < 1$ and
  $$\left|\frac{1}{X}\#\{1 \le n \le X : \tau(n) = \tau(n+1)\} - \frac{c_\tau}{2\sqrt{\pi U}}\right| \le \frac{K}{U^{5/8}}.$$

### 3. All-Scales Two-Point Sweep ([`Stage2Elliott/SymmetricElliott.lean`](lean/AllScalesEPSElliott/Stage2Elliott/SymmetricElliott.lean), [`Applications/`](lean/AllScalesEPSElliott/Applications/))
All 11 theorems below require **zero additional external interfaces** beyond the 3 (Stage 2) / 4 (Stage 1) existing `Prop` inputs:
- **Symmetric Two-Sided Stage 2** (`uniform_quantitative_binary_elliott_symmetric`, `dyadic_and_near_full_interval_elliott_symmetric`): normalized prefix and closed near-full interval decay placing non-pretentiousness on either $f_1$ or $f_2$.
- **Joint Mod-$(q_1, q_2)$ Equidistribution** (`all_scales_joint_mod_q_equidistribution`, `all_scales_prime_count_mod_q`): for general integer additive functions $F_1, F_2$ with coprime prime residues $c_i \bmod q_i$ (and all 4 pairs of $(\Omega, \omega)$), uniformly on $[1, X]$ and near-full closed intervals $[X, X+H]$ ($X(\log X)^{-c_0} \le H \le X$) over moving $1 \le h \le (\log X)^{\theta_h}$ and AP $n \equiv b \pmod l$ ($1 \le l \le (\log X)^{\theta_l}$):
  $$\left|\frac{l}{Y}\#\{n \in I_Y : n \equiv b \pmod l,\; F_1(n) \equiv a_1 \pmod{q_1},\; F_2(n+h) \equiv a_2 \pmod{q_2}\} - \frac{1}{q_1 q_2}\right| \le B(\log X)^{-c}.$$
- **All 4 Liouville & Möbius Sign Patterns** (`all_scales_liouville_sign_patterns`, `all_scales_mobius_sign_patterns`): for all $(\varepsilon_1, \varepsilon_2) \in \{-1, 1\}^2$, moving $h \le (\log X)^{\theta_h}$, AP $l \le (\log X)^{\theta_l}$, on both $[1, X]$ and $[X, X+H]$ ($X(\log X)^{-c_0} \le H \le X$), densities $1/4 + O((\log X)^{-c})$ for $(\lambda(n),\lambda(n+h))$ and $\delta_{\mathrm{sqf}}(h; l, b)/4 + O((\log X)^{-c})$ for $(\mu(n),\mu(n+h))$ with $\delta_{\mathrm{sqf}}(h; 1, 0) \ge 1/100$ for all $h \ge 1$.
- **All-Scales $k$-Fold Piltz Divisor on APs** (`all_scales_eps_piltz_divisor`, `all_scales_shifted_ap_piltz_divisor`): for EVERY integer $k \ge 2$ (prime or composite), shift $h \ge 1$, modulus $l \ge 1$, and residue $b \in \mathbb{Z}$, with $0 < c_{d_k}(h; l, b) < 1$ ($c_{d_2}(1; 1, 0) = c_\tau$):
  $$\left|\frac{l}{X}\#\{1 \le n \le X : n \equiv b \pmod l,\; d_k(n) = d_k(n+h)\} - \frac{c_{d_k}(h; l, b)}{2\sqrt{\pi U}}\right| \le \frac{K}{U^{5/8}}.$$
- **Moving-Shift AP $\omega$ LLT & Shifted AP $\Omega$ LLT** (`all_scales_moving_shift_omega_llt`, `all_scales_shifted_ap_bigOmega_llt`): for every fixed progression $n \equiv b \pmod l$, uniformly over $1 \le h \le \exp(c_h\sqrt{U})$ and all $m \in \mathbb{Z}$ for $\omega(n+h)-\omega(n)$, and for every fixed $(h, l, b)$ and all $m \in \mathbb{Z}$ for $\Omega(n+h)-\Omega(n)$, with explicit error $O(U^{-5/8})$.
- **All-Scales 2D Joint Erdős–Kac LLT** (`all_scales_2d_joint_llt`): for all 4 pairs $(F_1, F_2) \in \{\Omega, \omega\}^2$, uniformly over all $(k_1, k_2) \in \mathbb{Z}^2$ and all sufficiently large $X$ (removing the exceptional scales of Andreevski `arXiv:2610.28328`):
  $$\left|\frac{1}{X}\#\{1 \le n \le X : F_1(n) = k_1,\; F_2(n+1) = k_2\} - \frac{e^{-((k_1-U)^2 + (k_2-U)^2)/(2U)}}{2\pi U}\right| \le \frac{K}{U^{9/8}}.$$

### 4. Five Zero-Input Necessity Counterexamples
Machine-checked with zero external literature inputs ([`NecessityCounterexamples.lean`](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCounterexamples.lean), [`NecessityCRT.lean`](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCRT.lean)):
- `legendre_complete_shifted_sum_neg_one`: $\sum_{a \in \mathbb{Z}/r\mathbb{Z}} \psi_r(a)\psi_r(a+h) = -1$ ($r \nmid h$) or $r-1$ ($r \mid h$).
- `primorial_no_loss_ap_counterexample`: $l = \prod_{p \le y} p$, $g = \mathbf{1}_{\gcd(n,l)=1}$, $b = 1$ yields normalized AP mean $1$ with defect $\Delta_g(X) \ge \sum_{p \le y} 1/p$.
- `dead_band_kills_all_band_mass`: vanishing on one band forces $V_*^e = 0$.
- `p_div_h_path_return_counterexample`: $h = 11$, walk $(11, 31, 11)$, $n = 220$ gives positive non-prohibited walk where $11$ disappears and returns.
- `unrestricted_h_crt_counterexample`: for every $N \ge 1$, CRT shift $h \equiv p_n - n \pmod{p_n^2}$ and completely multiplicative $f_2(p_n) = \lambda(n)$ yield $N^{-1}\sum_{n=1}^N \lambda(n)f_2(n+h) = 1$.

---

## Proof Overview

1. **Elementary Case 1 — Large Amplitude Defect** (`Stage2Elliott/ChebyshevElementary.lean`, `ElementaryMean.lean`, `CaseOne.lean`):
   Derives Chebyshev's bound $\theta(x) \ll x$ directly from `ModFiveThetaInput`, applies prime-power factorization of $\log n$ together with $\log X \le \log n + X/n$ and the formally proved Mertens' theorem (`MertensBridge.lean`) to establish the bounded Halberstam–Richert upper bound (`elementary_halberstam_richert_upper`) from scratch, and closes the regime $\max(\Delta_{f_1}(X), \Delta_{f_2}(X)) \ge \lambda_0\log L$ for all $l \ge 1$ and arbitrary $b \in \mathbb{Z}$.
2. **Case 2 — Adaptive Good-Band Selection & Tilted Effective Mass** (`GoodBandSelection.lean`, `TiltedEffectiveMass.lean`):
   Under $\max(\Delta_{f_1}, \Delta_{f_2}) < \lambda_0\log L$ and $M = \lfloor \delta\log L/(6W) \rfloor \ge 25$, Markov's inequality eliminates at most $M/8$ bad bands; selecting $J = \lfloor M/2 \rfloor$ non-consecutive good bands bounds the Euler-product losses by $S^e V_*^e \ge L^{-11\lambda_0} S V_*$. Tilting only the full-divisibility divisor law $\mathbb{P}^{\mathrm{eff}}$ (with inclusion probabilities $4r_p/(p+4r_p) \le 4/(p+4)$) yields $S_0^e \ge \frac{1}{2}L^{-11\lambda_0} S V_* > 0$ while keeping graph weights $u, S, w, \rho$ untilted.
3. **Truncated Padding & Moving-$(h, l)$ Centering** (`TruncatedPadding/`, `MovingCenteringAndDivision.lean`):
   Truncates padding to $Q_C = \{L^{100} < p \le e^L : p \not\equiv 1 \pmod 5\}$ so non-completely-multiplicative errors sum to $O(SV_* L^{-98})$, proves exact $O(L^{-1})$ anti-concentration on $Q_C$ via piecewise integration splitting at $|t| = (100\log L)^{-1}$ (`AntiConcentration.lean`), splits deterministic phases $\operatorname{sgn}_0(f_1(dq)f_2(dq)) = a_{d',q} a_z$, and applies rough fourth-moment Fourier estimates + MRT Theorem 1.7 (`MRTShortExponentialInput`) to bound partial centering with explicit $l\sqrt{h}$ and $lh$ budgets.
4. **Directed Complex Spectral Transfer** (`DirectedSpectral/`, `Stage2Elliott/DirectedGraphCorrelation.lean`, `MatrixTransfer.lean`, `BlockAverage.lean`):
   Splits forward directed edge operators as $U_d = \frac{1}{2}(A_d^+ - i A_d^-)$, establishes the wordwise absolute-expectation Hilbert–Schmidt majorant (`nonbacktracking_hs_word_bound`, complemented by the four-site counterexample `scalar_trace_comparison_counterexample` in `TraceComparison.lean`), proves the complex Hilbert-space noncommuting transfer lemma (`NoncommutingTransfer.lean`), weighted Schur bounds (`WeightedSchurAndBlocks.lean`), backward padding induction (`PaddingBackwardInduction.lean`), and two-vector block-overlap testing. Dividing by $S_0^e$, handling $l \ge L^{\lambda_0}$ trivially and small $L$ via the exact max identity $L^{-\gamma} = \max((\log X)^{-\gamma/A}, e^{-\kappa\gamma M_*})$, closes Theorem 1.1 and immediately yields the super-polynomial twin-$z$-rough corollary (`RoughNumberElliott.lean`).
5. **All-Scales EPS & Uniform LLT** (`HighFrequency/ThreeRegimePhaseDistance.lean`, `LowFrequency/`, `Assembly/`):
   Combines three-regime unconditional phase-distance bounds (`ColemanVKPrimeSumInput` plus the formally discharged `ClassicalPNTPrimeSumProof.lean` and `MertensBridge.lean`) with Theorem 1.1 to obtain uniform $\exp(-c\sqrt{U})$ high-frequency decay for $\Omega$, $\omega$, and $w$-smooth CRT progressions (`ExactSmoothCRT.lean`). Transfers low frequencies to independent prime-jump models via the formally discharged two-dimensional fundamental sieve lemma (`FundamentalSieveBridge.lean`), formally discharged Rankin/CEP smooth-part tail (`SmoothNumberTailProof.lean`), and for $\tau$, exact exponential-moment $\mathbb{E}[d_i^{1/\log w}] \le e^K$ and divisor-moment $\mathbb{E}[\tau(d_i)] \ll \log w$ bounds (`TauArithmeticModelMoment*.lean`), then telescopes exception-free dyadic blocks to all real prefixes $X$ (`DyadicToPrefix.lean`).
6. **Symmetric Stage 2 & All-Scales Two-Point Sweep** (`Stage2Elliott/Symmetric*.lean`, `Stage2Elliott/IntervalPhaseDecay.lean`, `Applications/`):
   Reverses the rough-shift Fourier window to place MRT Theorem 1.7 symmetrically on $f_2$, enabling 2D discrete Fourier equidistribution (`ModQFourierCore.lean`, `SignPatternsAndModQ.lean`) and Möbius 4-pattern decomposition against quantitative squarefree-pair sieve asymptotics (`SquarefreePairs*.lean`, `MobiusSign*.lean`). Extends EPS–Hildebrand to every $k$-fold Piltz divisor $d_k(n)=d_k(n+h)$ on APs via $k$-core decoupling, bad-prime profile conditioning (`FixedBadPrimeSplit.lean`), shifted smooth-pair sieving (`ShiftedSmoothPair*.lean`), and the prime/composite-universal strict inequality $k < \binom{k+1}{2} < k^2$ (`ShiftedPiltzPositivity*.lean`). Exploits exact $p \mid h$ cancellation in $\omega(n+h)-\omega(n)$ for the moving-shift AP LLT up to $h \le \exp(c_h\sqrt{U})$ (`ShiftedOmega*.lean`), and lifts the entire smoothing/unsmoothing/model-LLT pipeline to $\mathbb{Z}^2$ with separable Schwartz kernels and symmetric 2D annulus decay to prove the $O(U^{-9/8})$ 2D joint Erdős–Kac LLT (`Joint2D*.lean`).

---

## Literature Interface Audit (4 Full + G2/G3 Discharged in Pure Mathlib, 4 Remaining)

Every external published theorem is represented as an explicit typed `Prop` structure in [`LiteratureInputs.lean`](lean/AllScalesEPSElliott/LiteratureInputs.lean) (`0` custom `axiom` declarations anywhere). **Four full structures plus two of the three components of `OpenAI007WordwiseTraceAndCutInput` (G2 and G3) are now formally proved unconditionally in pure Mathlib** ([`Community/DischargedInputs.lean`](lean/AllScalesEPSElliott/Community/DischargedInputs.lean), [`Community/Oai007CutAndSiteBridge.lean`](lean/AllScalesEPSElliott/Community/Oai007CutAndSiteBridge.lean)):

### Formally Discharged in Lean 4 (Pure Mathlib, Zero GRH)

| # | Lean `Prop` Interface | Formal Proof in This Repository | Underlying Published Result |
|---|---|---|---|
| 1 | `MertensInput` | [`Community/MertensBridge.lean`](lean/AllScalesEPSElliott/Community/MertensBridge.lean) (`proved_mertens_input`, via `PrimeDistributionChebyshev`) | Mertens' Theorem (1874), *J. Reine Angew. Math.* 78, 46–62. |
| 2 | `ClassicalPNTPrimeSumInput` | [`Community/ClassicalPNTPrimeSumProof.lean`](lean/AllScalesEPSElliott/Community/ClassicalPNTPrimeSumProof.lean) (`classical_pnt_prime_sum_of_mod_five`, Abel partial summation from `ModFiveThetaInput`) | Classical PNT intermediate-height prime sum on $(\exp((\log X)^{1/2}), X/2]$. |
| 3 | `FundamentalSieveLemmaInput` | [`Community/FundamentalSieveBridge.lean`](lean/AllScalesEPSElliott/Community/FundamentalSieveBridge.lean) (`proved_fundamental_sieve_input`, via `KcOmegaFundamentalSieve`) | 2D Fundamental Lemma of Sieve Theory, Friedlander–Iwaniec (2010), Thm. 6.12. |
| 4 | `SmoothNumberTailInput` | [`Community/SmoothNumberTailHelpers.lean`](lean/AllScalesEPSElliott/Community/SmoothNumberTailHelpers.lean), [`SmoothNumberTailSieve.lean`](lean/AllScalesEPSElliott/Community/SmoothNumberTailSieve.lean), [`SmoothNumberTailProof.lean`](lean/AllScalesEPSElliott/Community/SmoothNumberTailProof.lean) (`proved_smooth_number_tail_input`, via Rankin Euler domination + `CanfieldErdosPomerance1983SmoothNumbersUniform`) | Rankin / de Bruijn (1951) & Canfield–Erdős–Pomerance (1983) smooth-part tail. |
| 5 | `OpenAI007WordwiseTraceAndCutInput` (G2: `deleted_envelope`) | [`Community/Oai007CutAndSiteBridge.lean`](lean/AllScalesEPSElliott/Community/Oai007CutAndSiteBridge.lean) (`proved_oai007_deleted_envelope`, via `EpsOai007DeletedEnvelope` + 5 sub-modules) | Unphased deleted-envelope cut bound (`openai/math` `231fff3d` & Appendix A). |
| 6 | `OpenAI007WordwiseTraceAndCutInput` (G3: `truncated_site_weight`) | [`Community/Oai007CutAndSiteBridge.lean`](lean/AllScalesEPSElliott/Community/Oai007CutAndSiteBridge.lean) (`proved_oai007_truncated_site_weight`, via `EpsOai007TruncatedSiteWeight`) | Truncated site-weight mean bound (`openai/math` `231fff3d` & Appendix A). |

### Remaining External Interfaces (4 Pure-Mathlib Statements) & Community Sprint Tasks

With G2 and G3 formally discharged internally (`oai007Input_of_wordwiseTrace`), Stage 2 (`MainTheorem.lean`, `superpolynomial_rough_binary_elliott`, `uniform_quantitative_inverse_theorem`, `dyadic_and_near_full_interval_elliott`) now depends on only **3** remaining statements (`ModFiveThetaInput`, `MRTShortExponentialInput`, and G1 `wordwise_trace` of `OpenAI007WordwiseTraceAndCutInput`). Stage 1 (`AllScalesEPSMain.lean`) and the moving / twin-rough Liouville & Möbius corollaries depend on **4** (`+ ColemanVKPrimeSumInput`).

| # | Lean `Prop` Interface | Published Result | `erdos` Task (`goldbach.tech`) | Pure-Mathlib Status |
|---|---|---|---|---|
| 1 | `ModFiveThetaInput` | PNT mod 5: $\theta(x; 5, a) = \frac{x}{4} + O(xe^{-c\sqrt{\log x}})$, Koukoulopoulos (2019), Thm. 12.1 | [`L-erdos-eps-mod-five-theta`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mod-five-theta) | GRH-conditional proof exists in `goldbach-proofs` (`EpsModFiveTheta.lean`, via `grh-lean`); kept open here for pure unconditional Mathlib. |
| 2 | `ColemanVKPrimeSumInput` | Vinogradov–Korobov / Coleman prime sum (1990), Thm. 2 + Siegel's theorem | [`L-erdos-eps-coleman-vk-prime-sum`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-coleman-vk-prime-sum) | GRH-conditional proof exists in `goldbach-proofs` (`EpsColemanVkPrimeSum.lean`, via `grh-lean`); kept open here for pure unconditional Mathlib. |
| 3 | `MRTShortExponentialInput` | MRT short exponential sums, Matomäki–Radziwiłł–Tao (2015 / `arXiv:1503.05121v3`), Thm. 1.7 | [`L-erdos-eps-mrt-short-exponential`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mrt-short-exponential) | Open — split into 4 parallel pure-Mathlib sub-tasks (M1–M4) below. |
| 4 | `OpenAI007WordwiseTraceAndCutInput` (G1 only) | Unphased nonbacktracking wordwise trace moment (`openai/math` `231fff3d` & Appendix A; G2 & G3 already discharged) | [`L-erdos-eps-oai007-wordwise-trace`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-oai007-wordwise-trace) | Open — split into 4 parallel pure-Mathlib sub-tasks (W1–W4) below. |

To accelerate pure-Mathlib closure of the two remaining open analytic statements (`MRTShortExponentialInput` and `OpenAI007` G1), we have published **8 parallel pure-Mathlib sub-tasks** (`scripts/erdos_sprint_splits.json`, accepted by the `goldbach.tech` Lean worker):

| Sub-Task | Parent Interface | Mathematical Role | Live `erdos` Task (`goldbach.tech`) |
|---|---|---|---|
| M1 | `MRTShortExponentialInput` | Quantitative Halász mean-value theorem (`MRT §2`) | [`L-erdos-eps-mrt-halasz-bound`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mrt-halasz-bound) |
| M2 | `MRTShortExponentialInput` | Complex short-interval $L^2$ variance (`MRT Thm. A.1`) | [`L-erdos-eps-mrt-l2-short-variance`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mrt-l2-short-variance) |
| M3 | `MRTShortExponentialInput` | Major-arc half of MRT Thm. 1.7 ($|\alpha - a/q| \le Q/H$) | [`L-erdos-eps-mrt-major-arc`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mrt-major-arc) |
| M4 | `MRTShortExponentialInput` | Minor-arc half of MRT Thm. 1.7 (Ramaré identity + dispersion; M3 + M4 close MRT Thm. 1.7 directly) | [`L-erdos-eps-mrt-minor-arc`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-mrt-minor-arc) |
| W1 | `OpenAI007` G1 (`wordwise_trace`) | Uniform finite-residue $AC^0$ circuit comparison (Braverman 2010 / `007 §02`) | [`L-erdos-eps-oai007-finite-residue-law`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-oai007-finite-residue-law) |
| W2 | `OpenAI007` G1 (`wordwise_trace`) | Random-prime divisibility rank probability bound (`007 §05`, `q:rank-probability`) | [`L-erdos-eps-oai007-random-prime-rank`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-oai007-random-prime-rank) |
| W3 | `OpenAI007` G1 (`wordwise_trace`) | Nonzero discrete mixed difference $\implies$ minimal active witness cover (`007 §05`, `q:witness-cover`) | [`L-erdos-eps-oai007-witness-cover`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-oai007-witness-cover) |
| W4 | `OpenAI007` G1 (`wordwise_trace`) | Low-rank quotient incidence forest coding pattern bound (`007 §06`, `q:forest-code`) | [`L-erdos-eps-oai007-forest-coding`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-eps-oai007-forest-coding) |

All **20** headline harvest master theorems in [`Community/HarvestAssembly.lean`](lean/AllScalesEPSElliott/Community/HarvestAssembly.lean) now drop `hCut` and `hSite` completely and take only the 3 (Stage 2) or 4 (Stage 1 & Applications) remaining statements (`harvest_binary_elliott_joint`, `harvest_binary_elliott_symmetric`, `harvest_superpolynomial_rough_binary_elliott`, `harvest_quantitative_inverse`, `harvest_closed_interval_elliott`, `harvest_closed_interval_elliott_symmetric`, `harvest_moving_liouville_mobius`, `harvest_superpolynomial_rough_liouville_mobius`, `harvest_all_scales_eps_bigOmega`, `harvest_all_scales_eps_omega`, `harvest_all_scales_eps_tau`, `harvest_joint_mod_q_equidistribution`, `harvest_prime_count_mod_q`, `harvest_liouville_sign_patterns`, `harvest_mobius_sign_patterns`, `harvest_all_scales_eps_piltz_divisor`, `harvest_all_scales_shifted_ap_piltz_divisor`, `harvest_moving_shift_omega_llt`, `harvest_shifted_ap_bigOmega_llt`, `harvest_2d_joint_llt`) with zero type conversion.

---

## Standard Symbol Table

| Symbol | Meaning | Lean 4 Identifier |
|---|---|---|
| $\omega(n), \Omega(n), \tau(n)$ | Distinct / total prime factors; divisor count | `omega`, `bigOmega`, `tau` |
| $n_{\le w}, n_{>w}$ | $w$-smooth and $w$-rough parts of $n$ | `smoothPart w n`, `roughPart w n` |
| $\mathbf{1}_{>z}(n), f_{>z}(n)$ | $z$-rough indicator ($P^-(n) > z$) and $z$-rough restriction | `roughIndicator z n`, `roughRestrict z f` |
| $\mathbb{D}(f,g;Z)^2$ | $\sum_{p \le Z}(1 - \operatorname{Re}(f(p)\overline{g(p)}))/p$ | `squaredDistance f g Z` |
| $M_*(f; X)$ | Infimal pretentious distance ($q \le (\log(2X^2))^{1/125}$, $\|t\| \le X^2$, cutoff $X/2$) | `elliottMStar f X` |
| $L_{A,\kappa}(f; X)$ | $\min((\log X)^{1/A}, \exp(\kappa M_*(f; X)))$ | `elliottScaleL A κ f X` |
| $\Delta_f(X)$ | Amplitude defect $\sum_{p \le X}(1 - \|f(p)\|)/p$ | `amplitudeDefect f X` |
| $\operatorname{sgn}_0(z)$ | $0$ if $z=0$, else $z/\|z\|$ | `sgn0 z` |
| $Q_C$ | Truncated padding $\{L^{100} < p \le e^L : p \not\equiv 1 \pmod 5\}$ | `Stage2Graph.Data.Q` |
| $S, V_*, S^e, V_*^e, S_0^e$ | Untilted and effective Euler/bin masses | `Data.S`, `Data.V`, `effectiveBinMass` |
| $c_\tau \in (0, 1)$ | Odd-part agreement probability for $\tau(n)=\tau(n+1)$ | `cTau` |
| $d_k(n)$ | $k$-fold Piltz divisor function $\prod_{p^e \parallel n} \binom{e+k-1}{k-1}$ | `piltzDivisor k n` |
| $c_{d_k}, c_{d_k}(h; l, b)$ | $k$-core agreement probabilities for $d_k(n)=d_k(n+h)$ | `cPiltz k`, `cPiltzShiftAP` |
| $\delta_{\mathrm{sqf}}(h; l, b)$ | Simultaneous squarefree pair density for $(n, n+h)$ in AP | `sqfPairDensity h l b` |
| $G_U^{(2)}(k_1, k_2)$ | 2D Gaussian density $\exp(-((k_1-U)^2+(k_2-U)^2)/(2U))/(2\pi U)$ | `gaussian2D U k₁ k₂` |

---

## Independent Verification

Toolchain: Lean `v4.36.0` ([`lean-toolchain`](lean-toolchain)), Mathlib commit `fc4f59e5` ([`lake-manifest.json`](lake-manifest.json)).

```bash
# 1. Full build (204 library modules, 51,782 lines, 18,660 jobs, 0 errors, 0 warnings)
lake build

# 2. Exhaustive #print axioms audit (2,465 distinct public kernel theorems + 52 explicit targets;
#    every theorem strictly in {propext, Classical.choice, Quot.sound})
lake env lean lean/AllScalesEPSElliott/VerifyAll.lean

# 3. Static hygiene scan (0 matches)
grep -rnE '\b(sorry|admit|native_decide|Float|unsafe|implemented_by)\b|^[[:space:]]*axiom\b|set_option[[:space:]]+backward\b' lean/

# 4. Python verification scripts (verify_stage1_math.py requires numpy; verify_stage2_redteam.py is stdlib-only)
python3 scripts/verify_stage1_math.py
python3 -I -B scripts/verify_stage2_redteam.py

# 5. Compile manuscript PDF
(cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex)
```

---

## Acknowledgments

We gratefully acknowledge the contributors of [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (Apache-2.0 License, commits `b8f12b89085a8e17c41dca5b8c5e281e3284838a` and `22b6047970b32bf741b4381b3250bb02f847ca40`). Our pure-Mathlib formal discharges of `MertensInput`, `FundamentalSieveLemmaInput`, `SmoothNumberTailInput`, and components G2 (`deleted_envelope`) and G3 (`truncated_site_weight`) of `OpenAI007WordwiseTraceAndCutInput` build directly on their formally verified Lean 4 modules `PrimeDistributionChebyshev`, `KcOmegaFundamentalSieve`, `CanfieldErdosPomerance1983SmoothNumbersUniform`, `EpsOai007TruncatedSiteWeight`, and `EpsOai007DeletedEnvelope` (with its 5 sub-modules `Defs`, `DegBounds`, `PrimeCosine`, `DensBound`, `RareWalks`, together with `AnalyticToolsSummationAbel` and `AnalyticToolsSummationEulerMaclaurin`), vendored under [`lean/AllScalesEPSElliott/Community/GoldbachProofs/`](lean/AllScalesEPSElliott/Community/GoldbachProofs/) with full upstream attribution and license preservation.

---

## Repository Structure

```text
├── paper/
│   ├── main.tex                          # Complete manuscript (incl. twin-rough corollary & Appendix A)
│   ├── refs.bib                          # Bibliography
│   └── main.pdf                          # Compiled PDF
├── lean/
│   ├── AllScalesEPSElliott.lean          # Root library file (204 library modules)
│   └── AllScalesEPSElliott/
│       ├── Defs.lean                     # Core definitions
│       ├── LiteratureInputs.lean         # 8 typed Prop interfaces (4 full + G2/G3 discharged, 4 remaining; 0 custom axioms)
│       ├── Community/                    # 4 full + G2/G3 pure-Mathlib discharges, vendored GoldbachProofs (Apache-2.0), & HarvestGlue/Assembly (20 harvest theorems)
│       ├── TruncatedPadding/             # Q_C mass retention, piecewise O(L^-1) anti-concentration, non-coprime errors
│       ├── DirectedSpectral/             # Hermitian split, 4-site counterexample, wordwise HS bound, noncommuting transfer, Schur, padding induction
│       ├── HighFrequency/                # 3-regime phase distance, rough box sieve & 4th moment, rough MRT shift correlation
│       ├── LowFrequency/                 # Real-integer dyadic LLT O(U^-5/8), exact smooth CRT, tau smooth classes & exponential moments
│       ├── Stage2Elliott/                # Elementary Case 1, good bands, tilted P^eff, moving centering, MainTheorem, SymmetricElliott, IntervalPhaseDecay, RoughNumberElliott, Corollaries, 5 counterexamples
│       ├── Assembly/                     # Dyadic-to-prefix telescoping & AllScalesEPSMain (4 EPS crown theorems)
│       ├── Applications/                 # 39 modules: mod-(q1,q2) equidistribution, 4 Liouville/Möbius sign patterns, k-fold Piltz d_k(n)=d_k(n+h) on APs, moving-shift ω & shifted Ω LLTs, 2D joint Erdős–Kac LLT O(U^-9/8)
│       └── VerifyAll.lean                # Automated kernel axiom verifier across all 2,465 public kernel theorems
├── scripts/
│   ├── erdos_literature_tasks.json       # Exact 6 pure-Mathlib tasks published on goldbach.tech/problems/erdos/
│   ├── erdos_sprint_splits.json          # 8 parallel pure-Mathlib sprint sub-tasks for MRT Thm. 1.7 (M1–M4) & OpenAI 007 G1 (W1–W4)
│   ├── verify_stage1_math.py             # Stage 1 sanity verifier
│   └── verify_stage2_redteam.py          # Stage 2 red-team & counterexample verifier
├── docs/STAGE1_ALL_SCALES_EPS_PROOF.md   # Stage 1 blueprint
├── UNIFIED_STAGE1_STAGE2_REPORT.md       # Detailed verification report
└── README.md
```
