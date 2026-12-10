# Uniform Quantitative Binary Elliott Correlations and Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Modules](https://img.shields.io/badge/Lean-138%20modules%20%7C%2019%2C323%20lines-brightgreen.svg)](lean/AllScalesEPSElliott.lean)
[![Theorems](https://img.shields.io/badge/Verified-420%20public%20theorems%20%7C%200%20sorry%20%7C%200%20custom%20axioms-brightgreen.svg)](lean/AllScalesEPSElliott/VerifyAll.lean)

Preprint manuscript ([`paper/main.pdf`](paper/main.pdf), [`paper/main.tex`](paper/main.tex)) and Lean 4.36.0 formalization of:
1. **Uniform Quantitative Ordinary Binary Elliott Theorem** (`MainTheorem.lean`): scale-uniform bounds for arbitrary $1$-bounded complex multiplicative functions $f_1, f_2$ in arithmetic progressions with moving shift $1 \le h \le L^{1/100}$, moving modulus $1 \le l \le L^{\varepsilon_0}$ (normalized $l/X$) or unrestricted $l \ge 1$ (unnormalized $1/X$), and arbitrary residue $b \in \mathbb{Z}$.
2. **Unconditional All-Scales Erdős–Pomerance–Sárközy Asymptotics & Uniform Local Limit Theorem** (`AllScalesEPSMain.lean`): unconditional, exception-free real-prefix asymptotics for $\Omega(n)=\Omega(n+1)$, $\omega(n)=\omega(n+1)$, and $\tau(n)=\tau(n+1)$ (with $0 < c_\tau < 1$), together with a uniform local limit theorem for $\Omega(n+1)-\Omega(n)$ and $\omega(n+1)-\omega(n)$ over all $m \in \mathbb{Z}$, all with explicit error $O((\log\log X)^{-5/8})$.
3. **Corollaries & Sharpness Counterexamples** (`Corollaries.lean`, `NecessityCounterexamples.lean`, `NecessityCRT.lean`): finite-scale quantitative inverse theorem, moving Liouville/Möbius correlations against arbitrary $1$-bounded multiplicative functions, closed-interval cancellation on $[X, 2X]$ and $[X, X+H]$, and five exact zero-input necessity counterexamples.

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

**Corollaries** ([`Stage2Elliott/Corollaries.lean`](lean/AllScalesEPSElliott/Stage2Elliott/Corollaries.lean)):
- `uniform_quantitative_inverse_theorem`: correlation $\ge \eta \implies M_*(f_1; X) \le B_1 \log(B_2 / \eta)$.
- `moving_liouville_mobius_vs_arbitrary_multiplicative`: uniform polylogarithmic decay $(\log X)^{-c}$ for $\lambda(n)g(n+h)$ and $\mu(n)g(n+h)$ against arbitrary $1$-bounded multiplicative $g$, with $1 \le h \le (\log X)^{\theta_h}$, $1 \le l \le (\log X)^{\theta_l}$.
- `dyadic_and_near_full_interval_elliott`: prefix-subtraction bounds on $[X, 2X]$ and $[X, X+H]$ for $X(\log X)^{-\beta/(2A)} \le H \le X$.
- `stage1_high_frequency_from_stage2`: uniform $\exp(-c\sqrt{\log\log N})$ decay for Stage 1 high-frequency phase correlations.

### 2. Unconditional All-Scales EPS Asymptotics & LLT ([`Assembly/AllScalesEPSMain.lean`](lean/AllScalesEPSElliott/Assembly/AllScalesEPSMain.lean))
Writing $U = \log\log X$, there exists an absolute constant $K > 0$ such that for every sufficiently large real $X$:
- **Uniform Local Limit Theorem** (`all_scales_llt_bigOmega_and_omega`, $\forall\, m \in \mathbb{Z}$, $F \in \{\Omega, \omega\}$):
  $$\left|\frac{1}{X}\#\{1 \le n \le X : F(n+1) - F(n) = m\} - \frac{e^{-m^2/(4U)}}{2\sqrt{\pi U}}\right| \le \frac{K}{U^{5/8}}.$$
- **EPS Asymptotics for $\Omega$ and $\omega$** (`all_scales_eps_bigOmega`, `all_scales_eps_omega`): $m = 0$ specialization.
- **EPS–Hildebrand Asymptotic for $\tau$** (`all_scales_eps_tau`): $0 < c_\tau < 1$ and
  $$\left|\frac{1}{X}\#\{1 \le n \le X : \tau(n) = \tau(n+1)\} - \frac{c_\tau}{2\sqrt{\pi U}}\right| \le \frac{K}{U^{5/8}}.$$

### 3. Five Zero-Input Necessity Counterexamples
Machine-checked with zero external literature inputs ([`NecessityCounterexamples.lean`](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCounterexamples.lean), [`NecessityCRT.lean`](lean/AllScalesEPSElliott/Stage2Elliott/NecessityCRT.lean)):
- `legendre_complete_shifted_sum_neg_one`: $\sum_{a \in \mathbb{Z}/r\mathbb{Z}} \psi_r(a)\psi_r(a+h) = -1$ ($r \nmid h$) or $r-1$ ($r \mid h$).
- `primorial_no_loss_ap_counterexample`: $l = \prod_{p \le y} p$, $g = \mathbf{1}_{\gcd(n,l)=1}$, $b = 1$ yields normalized AP mean $1$ with defect $\Delta_g(X) \ge \sum_{p \le y} 1/p$.
- `dead_band_kills_all_band_mass`: vanishing on one band forces $V_*^e = 0$.
- `p_div_h_path_return_counterexample`: $h = 11$, walk $(11, 31, 11)$, $n = 220$ gives positive non-prohibited walk where $11$ disappears and returns.
- `unrestricted_h_crt_counterexample`: for every $N \ge 1$, CRT shift $h \equiv p_n - n \pmod{p_n^2}$ and completely multiplicative $f_2(p_n) = \lambda(n)$ yield $N^{-1}\sum_{n=1}^N \lambda(n)f_2(n+h) = 1$.

---

## Proof Overview

1. **Elementary Case 1 — Large Amplitude Defect** (`Stage2Elliott/ChebyshevElementary.lean`, `ElementaryMean.lean`, `CaseOne.lean`):
   Derives Chebyshev's bound $\theta(x) \ll x$ directly from `ModFiveThetaInput`, applies prime-power factorization of $\log n$ together with $\log X \le \log n + X/n$ and Mertens' theorem (`MertensInput`) to prove the bounded Halberstam–Richert upper bound (`elementary_halberstam_richert_upper`) from scratch, and closes the regime $\max(\Delta_{f_1}(X), \Delta_{f_2}(X)) \ge \lambda_0\log L$ for all $l \ge 1$ and arbitrary $b \in \mathbb{Z}$.
2. **Case 2 — Adaptive Good-Band Selection & Tilted Effective Mass** (`GoodBandSelection.lean`, `TiltedEffectiveMass.lean`):
   Under $\max(\Delta_{f_1}, \Delta_{f_2}) < \lambda_0\log L$ and $M = \lfloor \delta\log L/(6W) \rfloor \ge 25$, Markov's inequality eliminates at most $M/8$ bad bands; selecting $J = \lfloor M/2 \rfloor$ non-consecutive good bands bounds the Euler-product losses by $S^e V_*^e \ge L^{-11\lambda_0} S V_*$. Tilting only the full-divisibility divisor law $\mathbb{P}^{\mathrm{eff}}$ (with inclusion probabilities $4r_p/(p+4r_p) \le 4/(p+4)$) yields $S_0^e \ge \frac{1}{2}L^{-11\lambda_0} S V_* > 0$ while keeping graph weights $u, S, w, \rho$ untilted.
3. **Truncated Padding & Moving-$(h, l)$ Centering** (`TruncatedPadding/`, `MovingCenteringAndDivision.lean`):
   Truncates padding to $Q_C = \{L^{100} < p \le e^L : p \not\equiv 1 \pmod 5\}$ so non-completely-multiplicative errors sum to $O(SV_* L^{-98})$, proves exact $O(L^{-1})$ anti-concentration on $Q_C$ via piecewise integration splitting at $|t| = (100\log L)^{-1}$ (`AntiConcentration.lean`), splits deterministic phases $\operatorname{sgn}_0(f_1(dq)f_2(dq)) = a_{d',q} a_z$, and applies rough fourth-moment Fourier estimates + MRT Theorem 1.7 (`MRTShortExponentialInput`) to bound partial centering with explicit $l\sqrt{h}$ and $lh$ budgets.
4. **Directed Complex Spectral Transfer** (`DirectedSpectral/`, `Stage2Elliott/DirectedGraphCorrelation.lean`, `MatrixTransfer.lean`, `BlockAverage.lean`):
   Splits forward directed edge operators as $U_d = \frac{1}{2}(A_d^+ - i A_d^-)$, establishes the wordwise absolute-expectation Hilbert--Schmidt majorant (`nonbacktracking_hs_word_bound`, complemented by the four-site counterexample `scalar_trace_comparison_counterexample` in `TraceComparison.lean`), proves the complex Hilbert-space noncommuting transfer lemma (`NoncommutingTransfer.lean`), weighted Schur bounds (`WeightedSchurAndBlocks.lean`), backward padding induction (`PaddingBackwardInduction.lean`), and two-vector block-overlap testing. Dividing by $S_0^e$, handling $l \ge L^{\lambda_0}$ trivially and small $L$ via the exact max identity $L^{-\gamma} = \max((\log X)^{-\gamma/A}, e^{-\kappa\gamma M_*})$, closes Theorem 1.1.
5. **All-Scales EPS & Uniform LLT** (`HighFrequency/ThreeRegimePhaseDistance.lean`, `LowFrequency/`, `Assembly/`):
   Combines three-regime unconditional phase-distance bounds (`ColemanVKPrimeSumInput`, `ClassicalPNTPrimeSumInput`, `MertensInput`) with Theorem 1.1 to obtain uniform $\exp(-c\sqrt{U})$ high-frequency decay for $\Omega$, $\omega$, and $w$-smooth CRT progressions (`ExactSmoothCRT.lean`). Transfers low frequencies to independent prime-jump models via the two-dimensional fundamental sieve lemma (`FundamentalSieveLemmaInput`), Rankin tail (`SmoothNumberTailInput`), and for $\tau$, exact exponential-moment $\mathbb{E}[d_i^{1/\log w}] \le e^K$ and divisor-moment $\mathbb{E}[\tau(d_i)] \ll \log w$ bounds (`TauArithmeticModelMoment*.lean`), then telescopes exception-free dyadic blocks to all real prefixes $X$ (`DyadicToPrefix.lean`).

---

## External Literature Interfaces ([`LiteratureInputs.lean`](lean/AllScalesEPSElliott/LiteratureInputs.lean))

All eight external published analytic inputs are passed as explicit typed `Prop` structures (`0` custom `axiom` declarations anywhere in the repository). Stage 2 (`MainTheorem.lean`) depends only on interfaces 1, 2, 3, and 8; Stage 1 (`AllScalesEPSMain.lean`) depends on all 8; all 5 necessity counterexamples depend on `0` interfaces.

| # | Lean `Prop` Interface | Lean Statement Summary (`LiteratureInputs.lean`) | Corresponding Published Result |
|---|---|---|---|
| 1 | `ModFiveThetaInput` | `∃ c > 0, ∃ B > 0, ∀ᶠ x, ∀ ones : Bool, \|thetaModFive ones x - (if ones then 1/4 else 3/4) * x\| ≤ B * x * exp (-c * √(log x))` | **Prime Number Theorem mod 5**: $\theta(x; 5, a) = \frac{x}{\varphi(5)} + O(x e^{-c\sqrt{\log x}})$, Koukoulopoulos, *The Distribution of Prime Numbers* (2019), Thm. 12.1 (DOI: `10.1090/gsm/203`). |
| 2 | `MertensInput` | `∃ M, ∃ B > 0, ∀ᶠ x, \|primeMass (primesTo x) - log (log x) - M\| ≤ B / log x` | **Mertens' Theorem**: $\sum_{p \le x} \frac{1}{p} = \log\log x + M + O(1/\log x)$, Mertens (1874), *J. Reine Angew. Math.* 78, 46–62 (DOI: `10.1515/crll.1874.78.46`). |
| 3 | `MRTShortExponentialInput` | `∃ B > 0, ∀ X H, 10 ≤ H → H ≤ X → ∀ f (1-bdd mult.), ∀ α, ∫_0^X ‖shortSum f α H x‖ ≤ B * H * X * (exp (-mrtDistance f X (mrtQ X H) / 20) + log (log H) / log H + 1 / (log X)^(1/700))` | **MRT Short Exponential Sums**: $\sup_{\alpha} \int_0^X |\sum_{x < n \le x+H} f(n)e(\alpha n)|\,dx \ll HX(e^{-\mathcal{M}(f;X,Q)/20} + \frac{\log\log H}{\log H} + (\log X)^{-1/700})$ with $Q = \min((\log X)^{1/125}, (\log H)^5)$, Matomäki–Radziwiłł–Tao (2015 / `arXiv:1503.05121v3`), Thm. 1.7. |
| 4 | `ColemanVKPrimeSumInput` | `∃ B > 0, ∀ᶠ X, ∀ q ≤ (log (2*X^2))^(1/125), ∀ χ t, \|t\| ≤ X^2 → (χ ≠ 1 ∨ 2*log (log X) ≤ \|t\|) → ‖∑ p ∈ vkBand X, twistedChar χ t p / p‖ ≤ B` | **Vinogradov–Korobov / Coleman Prime Sum**: $\sum_{\exp((\log X)^{3/4}) \le p \le X/2} \chi(p)p^{it}/p = O(1)$ for $q \le (\log(2X^2))^{1/125}$, $|t| \le X^2$, Coleman (1990), *Mathematika* 37, Thm. 2 (DOI: `10.1112/S0025579300013000`) + Siegel's theorem (cf. Tao–Teräväinen `arXiv:2512.01739v2`, §4.1). |
| 5 | `ClassicalPNTPrimeSumInput` | `∃ B > 0, ∀ᶠ X, ∀ t, (log X)^(-1/2) ≤ \|t\| → \|t\| < 2*log (log X) → ‖∑ p ∈ pntBand X, archPhase t p / p‖ ≤ B` | **Classical PNT Intermediate-Height Prime Sum**: $\sum_{\exp((\log X)^{1/2}) < p \le X/2} p^{it}/p = O(1)$ for $(\log X)^{-1/2} \le |t| < 2\log\log X$ via PNT + partial summation (cf. `arXiv:2512.01739v2`, §4.1). |
| 6 | `FundamentalSieveLemmaInput` | `∃ C > 0, ∀ z D X K bad, 2 ≤ z → z < D → 0 < X → (card(bad p) ≤ min 2 (p-1)) → (divisibility remainder ≤ ν) → \|#sifted - X * V\| ≤ C * (X * V * exp (-log D / log z) + D * log D)` | **2D Fundamental Lemma of Sieve Theory**: Friedlander–Iwaniec, *Opera de Cribro* (2010), Thm. 6.12 (DOI: `10.1090/coll/057`), specialized to at most two forbidden classes per prime. |
| 7 | `SmoothNumberTailInput` | `∃ B > 0, ∃ c > 0, ∀ N z T, 2 ≤ z → z ≤ T → T ≤ N → #{1 ≤ n ≤ N : smoothPart z n > T} ≤ B * N * exp (-c * log T / log z)` | **Rankin / de Bruijn Smooth-Part Tail**: $\#\{1 \le n \le N : n_{\le z} > T\} \ll N \exp(-c\log T / \log z)$, de Bruijn (1951) (DOI: `10.1016/S1385-7258(51)50008-2`; cf. `arXiv:2512.01739v2`, §§4.2, 4.5). |
| 8 | `OpenAI007WordwiseTraceAndCutInput` | `∃ C₁ C₂ Ccut > 0, ∀ A ≥ max 1000 (C₁+20), ∀ W ≥ 10, ∀ᶠ L, ∀ G : Stage2Graph.Data, G.Admissible A → (∀ j ∈ G.bins, G.wordMoment j ≤ (G.K * (C₂*√W)^G.J)^(2*⌊L⌋₊)) ∧ (∑ j, G.deletedEnvelope j ≤ Ccut * G.S * G.V * (2^G.J * (G.K⁻¹ + L^(-100) + exp (-2*W*G.J)) + exp (-L^(9/10)))) ∧ (truncated site-weight mean ≤ 2 * N * G.S)` | **Unphased Nonbacktracking Wordwise Trace, Cut Envelope, and Truncated Site-Weight Mean**: OpenAI (Sept. 2026, `openai/math` commit `231fff3d`, §§02–06: `q:trace`, `q:cuts`, finite-law comparison via Braverman 2010), stated on the unphased arithmetic graph for truncated $Q_C$, skipped bands, and moving $(h,l)$. Self-contained mathematical proof in [`paper/main.pdf`](paper/main.pdf), Appendix A. |

---

## Standard Symbol Table

| Symbol | Meaning | Lean 4 Identifier |
|---|---|---|
| $\omega(n), \Omega(n), \tau(n)$ | Distinct / total prime factors; divisor count | `omega`, `bigOmega`, `tau` |
| $n_{\le w}, n_{>w}$ | $w$-smooth and $w$-rough parts of $n$ | `smoothPart w n`, `roughPart w n` |
| $\mathbb{D}(f,g;Z)^2$ | $\sum_{p \le Z}(1 - \operatorname{Re}(f(p)\overline{g(p)}))/p$ | `squaredDistance f g Z` |
| $M_*(f; X)$ | Infimal pretentious distance ($q \le (\log(2X^2))^{1/125}$, $\|t\| \le X^2$, cutoff $X/2$) | `elliottMStar f X` |
| $L_{A,\kappa}(f; X)$ | $\min((\log X)^{1/A}, \exp(\kappa M_*(f; X)))$ | `elliottScaleL A κ f X` |
| $\Delta_f(X)$ | Amplitude defect $\sum_{p \le X}(1 - \|f(p)\|)/p$ | `amplitudeDefect f X` |
| $\operatorname{sgn}_0(z)$ | $0$ if $z=0$, else $z/\|z\|$ | `sgn0 z` |
| $Q_C$ | Truncated padding $\{L^{100} < p \le e^L : p \not\equiv 1 \pmod 5\}$ | `Stage2Graph.Data.Q` |
| $S, V_*, S^e, V_*^e, S_0^e$ | Untilted and effective Euler/bin masses | `Data.S`, `Data.V`, `effectiveBinMass` |
| $c_\tau \in (0, 1)$ | Odd-part agreement probability for $\tau(n)=\tau(n+1)$ | `cTau` |

---

## Independent Verification

Toolchain: Lean `v4.36.0` ([`lean-toolchain`](lean-toolchain)), Mathlib commit `fc4f59e5` ([`lake-manifest.json`](lake-manifest.json)).

```bash
# 1. Full build (138 modules, 19,323 lines, 7,946 jobs, 0 errors, 0 warnings)
lake build

# 2. Exhaustive #print axioms audit (1,099 distinct public kernel theorems + 16 explicit targets = 1,115 checks;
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

## Repository Structure

```text
├── paper/
│   ├── main.tex                          # Complete manuscript (incl. Appendix A unphased engine proof)
│   ├── refs.bib                          # Bibliography
│   └── main.pdf                          # Compiled 23-page PDF
├── lean/
│   ├── AllScalesEPSElliott.lean          # Root library file
│   └── AllScalesEPSElliott/
│       ├── Defs.lean                     # Core definitions
│       ├── LiteratureInputs.lean         # 8 typed Prop interfaces (0 custom axioms)
│       ├── TruncatedPadding/             # Q_C mass retention, piecewise O(L^-1) anti-concentration, non-coprime errors
│       ├── DirectedSpectral/             # Hermitian split, 4-site counterexample, wordwise HS bound, noncommuting transfer, Schur, padding induction
│       ├── HighFrequency/                # 3-regime phase distance, rough box sieve & 4th moment, rough MRT shift correlation
│       ├── LowFrequency/                 # Real-integer dyadic LLT O(U^-5/8), exact smooth CRT, tau smooth classes & exponential moments
│       ├── Stage2Elliott/                # Elementary Case 1, good bands, tilted P^eff, moving centering, MainTheorem, Corollaries, 5 counterexamples
│       ├── Assembly/                     # Dyadic-to-prefix telescoping & AllScalesEPSMain (4 EPS crown theorems)
│       └── VerifyAll.lean                # Automated kernel axiom verifier across all 1,099 public kernel theorems
├── scripts/
│   ├── verify_stage1_math.py             # Stage 1 sanity verifier
│   └── verify_stage2_redteam.py          # Stage 2 red-team & counterexample verifier
├── docs/STAGE1_ALL_SCALES_EPS_PROOF.md   # Stage 1 blueprint
├── UNIFIED_STAGE1_STAGE2_REPORT.md       # Detailed verification report
└── README.md
```
