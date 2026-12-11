import AllScalesEPSElliott.Community.AntBridge.ColemanVK_TwistedPsi
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AllScalesEPSElliott.Community.HarvestGlue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Unconditional Pure-Mathlib Discharge of `ColemanVKPrimeSumInput` (`L-erdos-eps-coleman-vk-prime-sum`)

Discharges `AllScalesEPSElliott.Community.CommunityColemanVKStmt` (and hence
`AllScalesEPSElliott.ColemanVKPrimeSumInput`) unconditionally from `AnalyticNumberTheory-Lean`,
with zero unfinished proofs, zero custom axioms, and zero GRH:

- **Large frequencies** `exp (c₀ * (log X)^(3/8)) ≤ |t| ≤ X^2` (any `χ`):
  `ColemanVK_TwistedPsi.norm_psiCharTwisted_large_t` + real-weight Abel summation.
- **Small frequencies, nonprincipal `χ ≠ 1`**:
  `SiegelWalfisz.norm_psiChar_siegelWalfisz` + oscillatory Abel summation.
- **Small frequencies, principal `χ = 1`, `2 * log (log X) ≤ |t|`**:
  `PrimeNumberTheorem.abs_psi_sub_id_le_exp` + oscillatory Abel summation + integration by parts
  on the main integral `∫ exp(i t log u) / (u log u) du`.
-/

namespace AllScalesEPSElliott.AntBridge

open Complex Real Filter Finset Set MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

/-! ### Part 1: Analytic & Abel-Summation Helpers -/

private lemma intervalIntegrable_partialSum_mul_continuousOn {𝕜 : Type*} [RCLike 𝕜]
    (c : ℕ → 𝕜) {g : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * g u) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let M : ℝ := ∑ k ∈ Finset.Icc 1 ⌊b⌋₊, ‖c k‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmeas_sum : Measurable (fun u : ℝ => ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) :=
    (measurable_of_countable (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, c k)).comp Nat.measurable_floor
  have hdom : IntegrableOn (fun u : ℝ => M * ‖g u‖) (Set.Icc a b) :=
    hg.norm.integrableOn_Icc.const_mul M
  refine hdom.mono'
    (hmeas_sum.aestronglyMeasurable.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hu.2)

private lemma integral_inv_mul_log_sq_eq {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / (u * (Real.log u) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(Real.log x)⁻¹) (1 / (u * (Real.log u) ^ 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := ha1.trans_le hu.1
    have hu0 : u ≠ 0 := (zero_lt_one.trans hu1).ne'
    have hlu : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    convert ((Real.hasDerivAt_log hu0).inv hlu).neg using 1
    field_simp [hu0, hlu]
  have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
  have hc : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (Real.log u) ^ 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 2))
      fun u hu => mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
        (pow_ne_zero 2 (Real.log_pos (ha1.trans_le hu.1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [one_div]
  ring

private lemma integral_inv_mul_log_sq_le_one {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / (u * (Real.log u) ^ 2) ≤ 1 := by
  rw [integral_inv_mul_log_sq_eq ha hab]
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have hlb : 0 < Real.log b := (zero_lt_one.trans_le hla).trans_le (Real.log_le_log ha0 hab)
  have h1 : 1 / Real.log a ≤ 1 := div_le_one_of_le₀ hla (by linarith)
  have h2 : 0 ≤ 1 / Real.log b := by positivity
  linarith

private lemma hasDerivAt_realWeight {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun x : ℝ => (x * Real.log x)⁻¹)
      (-(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2)) u := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  have hlu : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have hmul : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u := by
    refine ((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0)).congr_deriv ?_
    field_simp [hu0]
  convert hmul.inv (mul_ne_zero hu0 hlu) using 1
  field_simp [hu0, hlu]

private lemma continuousOn_realWeightDeriv {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => -(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2)) (Set.Icc a b) := by
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha.trans_le hu.1)).ne'
  refine (hlog.add continuousOn_const).neg.div ((continuousOn_pow 2).mul (hlog.pow 2)) fun u hu =>
    mul_ne_zero (pow_ne_zero 2 (zero_lt_one.trans (ha.trans_le hu.1)).ne')
      (pow_ne_zero 2 (Real.log_pos (ha.trans_le hu.1)).ne')

private def phaseWeight (t : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) * (((u * Real.log u)⁻¹ : ℝ) : ℂ)

private def phaseWeightDeriv (t : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) *
    (((t : ℂ) * I * (Real.log u : ℂ) - ((Real.log u + 1 : ℝ) : ℂ)) /
      (((u ^ 2 * (Real.log u) ^ 2 : ℝ) : ℂ)))

private lemma hasDerivAt_phaseWeight (t : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (phaseWeight t) (phaseWeightDeriv t u) u := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  have hlu : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have hlog_c : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu0).ofReal_comp
  have hexp_arg : HasDerivAt (fun x : ℝ => ((t * Real.log x : ℝ) : ℂ) * I)
      ((t : ℂ) * ((u⁻¹ : ℝ) : ℂ) * I) u := by
    have h1 : (fun x : ℝ => ((t * Real.log x : ℝ) : ℂ) * I) =
        fun x : ℝ => (t : ℂ) * (Real.log x : ℂ) * I := by
      ext x; push_cast; ring
    rw [h1]
    exact (hlog_c.const_mul (t : ℂ)).mul_const I
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((t * Real.log x : ℝ) : ℂ) * I))
      (Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) * ((t : ℂ) * ((u⁻¹ : ℝ) : ℂ) * I)) u :=
    hexp_arg.cexp
  have hwt : HasDerivAt (fun x : ℝ => (((x * Real.log x)⁻¹ : ℝ) : ℂ))
      (((-(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2) : ℝ) : ℂ)) u :=
    (hasDerivAt_realWeight hu).ofReal_comp
  have hprod := hexp.mul hwt
  refine hprod.congr_deriv ?_
  dsimp only [phaseWeightDeriv]
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
  have hluc : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlu
  push_cast
  field_simp [huc, hluc]
  ring

private lemma continuousOn_phaseWeightDeriv (t : ℝ) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (phaseWeightDeriv t) (Set.Icc a b) := by
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha.trans_le hu.1)).ne'
  have hlog_c : ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hlog
  have hexp : ContinuousOn (fun u : ℝ => Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)) (Set.Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul continuousOn_const)
  have hnum : ContinuousOn (fun u : ℝ =>
      (t : ℂ) * I * (Real.log u : ℂ) - ((Real.log u + 1 : ℝ) : ℂ)) (Set.Icc a b) :=
    (continuousOn_const.mul hlog_c).sub
      (Complex.continuous_ofReal.comp_continuousOn (hlog.add continuousOn_const))
  have hden : ContinuousOn (fun u : ℝ => ((u ^ 2 * (Real.log u) ^ 2 : ℝ) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuousOn_pow 2).mul (hlog.pow 2))
  refine hexp.mul (hnum.div hden fun u hu => Complex.ofReal_ne_zero.mpr ?_)
  exact mul_ne_zero (pow_ne_zero 2 (zero_lt_one.trans (ha.trans_le hu.1)).ne')
    (pow_ne_zero 2 (Real.log_pos (ha.trans_le hu.1)).ne')

private lemma norm_phaseWeight (t : ℝ) {u : ℝ} (hu : 1 < u) :
    ‖phaseWeight t u‖ = (u * Real.log u)⁻¹ := by
  dsimp only [phaseWeight]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg]
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlu : 0 < Real.log u := Real.log_pos hu
  positivity

private lemma norm_phaseWeightDeriv_le (t : ℝ) {u : ℝ} (hu : Real.exp 1 ≤ u) :
    ‖phaseWeightDeriv t u‖ ≤ (|t| + 2) / (u ^ 2 * Real.log u) := by
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlu1 : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu
  have hlu0 : 0 < Real.log u := by linarith
  dsimp only [phaseWeightDeriv]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ u ^ 2 * (Real.log u) ^ 2)]
  have hnum : ‖(t : ℂ) * I * (Real.log u : ℂ) - ((Real.log u + 1 : ℝ) : ℂ)‖ ≤
      (|t| + 2) * Real.log u := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hlu0.le,
      Real.norm_of_nonneg (by linarith)]
    linarith
  calc ‖(t : ℂ) * I * (Real.log u : ℂ) - ((Real.log u + 1 : ℝ) : ℂ)‖ /
        (u ^ 2 * (Real.log u) ^ 2)
      ≤ ((|t| + 2) * Real.log u) / (u ^ 2 * (Real.log u) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (|t| + 2) / (u ^ 2 * Real.log u) := by field_simp [hu0.ne', hlu0.ne']

/-- Oscillatory Abel-summation error bound for an arbitrary `ℂ`-valued step sequence `E(u)`. -/
private lemma norm_abel_oscillatory_error_le {E : ℝ → ℂ} {t a b : ℝ}
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun u : ℝ => E u * phaseWeightDeriv t u) volume a b)
    (hE : ∀ u ∈ Set.Icc a b, ‖E u‖ * (|t| + 2) ≤ u / Real.log u) :
    ‖E b * phaseWeight t b - E a * phaseWeight t a -
        ∫ u in a..b, E u * phaseWeightDeriv t u‖ ≤ 3 := by
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have hbd_pt : ∀ u ∈ Set.Icc a b, ‖E u * phaseWeight t u‖ ≤ 1 := by
    intro u hu
    have hu1 : 1 < u := ha1.trans_le hu.1
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (ha.trans hu.1)
    rw [norm_mul, norm_phaseWeight t hu1]
    have hEu : ‖E u‖ ≤ u / Real.log u := by
      have h1 := hE u hu
      have h2 : 1 ≤ |t| + 2 := by linarith [abs_nonneg t]
      nlinarith only [h1, h2, norm_nonneg (E u)]
    calc ‖E u‖ * (u * Real.log u)⁻¹
        ≤ (u / Real.log u) * (u * Real.log u)⁻¹ :=
          mul_le_mul_of_nonneg_right hEu (by positivity)
      _ = 1 / (Real.log u) ^ 2 := by field_simp [hu0.ne', (show 0 < Real.log u by linarith).ne']
      _ ≤ 1 := div_le_one_of_le₀ (by nlinarith only [hlu]) (by positivity)
  have htri : ‖E b * phaseWeight t b - E a * phaseWeight t a -
        ∫ u in a..b, E u * phaseWeightDeriv t u‖ ≤
      ‖E b * phaseWeight t b‖ + ‖E a * phaseWeight t a‖ +
        ‖∫ u in a..b, E u * phaseWeightDeriv t u‖ := by
    have h1 := norm_sub_le (E b * phaseWeight t b - E a * phaseWeight t a)
      (∫ u in a..b, E u * phaseWeightDeriv t u)
    have h2 := norm_sub_le (E b * phaseWeight t b) (E a * phaseWeight t a)
    linarith
  have hint_bd : ‖∫ u in a..b, E u * phaseWeightDeriv t u‖ ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
      (f := fun u : ℝ => E u * phaseWeightDeriv t u)
    have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
    have hc_rhs : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (Real.log u) ^ 2)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 2))
        fun u hu => mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
          (pow_ne_zero 2 (Real.log_pos (ha1.trans_le hu.1)).ne')
    have h2 : ∫ u in a..b, ‖E u * phaseWeightDeriv t u‖ ≤
        ∫ u in a..b, (1 : ℝ) / (u * (Real.log u) ^ 2) := by
      refine intervalIntegral.integral_mono_on hab hint.norm hc_rhs.intervalIntegrable fun u hu => ?_
      have hu_e : Real.exp 1 ≤ u := ha.trans hu.1
      have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu_e
      have hlu0 : 0 < Real.log u := by linarith [(Real.le_log_iff_exp_le hu0).mpr hu_e]
      rw [norm_mul]
      calc ‖E u‖ * ‖phaseWeightDeriv t u‖
          ≤ ‖E u‖ * ((|t| + 2) / (u ^ 2 * Real.log u)) :=
            mul_le_mul_of_nonneg_left (norm_phaseWeightDeriv_le t hu_e) (norm_nonneg _)
        _ = (‖E u‖ * (|t| + 2)) / (u ^ 2 * Real.log u) := by ring
        _ ≤ (u / Real.log u) / (u ^ 2 * Real.log u) :=
            div_le_div_of_nonneg_right (hE u hu) (by positivity)
        _ = 1 / (u * (Real.log u) ^ 2) := by field_simp [hu0.ne', hlu0.ne']
    exact (h1.trans h2).trans (integral_inv_mul_log_sq_le_one ha hab)
  linarith [hbd_pt b ⟨hab, le_rfl⟩, hbd_pt a ⟨le_rfl, hab⟩]

/-- Integration-by-parts bound on the oscillatory main term
`b * phaseWeight t b - a * phaseWeight t a - ∫_a^b u * phaseWeightDeriv t u du` for `1 ≤ |t|`. -/
private lemma norm_oscillatory_main_term_le {t a b : ℝ}
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (ht : 1 ≤ |t|) :
    ‖(b : ℂ) * phaseWeight t b - (a : ℂ) * phaseWeight t a -
        ∫ u in a..b, (u : ℂ) * phaseWeightDeriv t u‖ ≤ 3 := by
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
  have hc_pw : ContinuousOn (phaseWeight t) (Set.Icc a b) := by
    refine (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul continuousOn_const)).mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hlog).inv₀ fun u hu =>
        mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
          (Real.log_pos (ha1.trans_le hu.1)).ne'))
  have hc_upwd : ContinuousOn (fun u : ℝ => (u : ℂ) * phaseWeightDeriv t u) (Set.Icc a b) :=
    Complex.continuous_ofReal.continuousOn.mul (continuousOn_phaseWeightDeriv t ha1)
  have hc_sum : ContinuousOn (fun u : ℝ => phaseWeight t u + (u : ℂ) * phaseWeightDeriv t u) (Set.Icc a b) :=
    hc_pw.add hc_upwd
  have hftc1 : (b : ℂ) * phaseWeight t b - (a : ℂ) * phaseWeight t a =
      ∫ u in a..b, (phaseWeight t u + (u : ℂ) * phaseWeightDeriv t u) := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => (u : ℂ) * phaseWeight t u) (fun u hu => ?_)
      ((hc_sum.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
    rw [Set.uIcc_of_le hab] at hu
    have h1 := ((hasDerivAt_id' u).ofReal_comp).mul (hasDerivAt_phaseWeight t (ha1.trans_le hu.1))
    exact h1.congr_deriv (by simp)
  have hmain_eq : (b : ℂ) * phaseWeight t b - (a : ℂ) * phaseWeight t a -
      ∫ u in a..b, (u : ℂ) * phaseWeightDeriv t u = ∫ u in a..b, phaseWeight t u := by
    rw [hftc1, intervalIntegral.integral_add
      ((hc_pw.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
      ((hc_upwd.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)]
    ring
  rw [hmain_eq]
  let H : ℝ → ℂ := fun u =>
    Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) / ((t : ℂ) * I * (Real.log u : ℂ))
  let R : ℝ → ℂ := fun u =>
    Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) / ((t : ℂ) * I * ((u * (Real.log u) ^ 2 : ℝ) : ℂ))
  have hc_R : ContinuousOn R (Set.Icc a b) := by
    refine (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)).mul continuousOn_const)).div
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.mul (hlog.pow 2)))) fun u hu => ?_
    refine mul_ne_zero (mul_ne_zero htc Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ?_)
    exact mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
      (pow_ne_zero 2 (Real.log_pos (ha1.trans_le hu.1)).ne')
  have hc_sub : ContinuousOn (fun u : ℝ => phaseWeight t u - R u) (Set.Icc a b) := hc_pw.sub hc_R
  have hftc2 : ∫ u in a..b, (phaseWeight t u - R u) = H b - H a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_)
      ((hc_sub.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := ha1.trans_le hu.1
    have hu0 : u ≠ 0 := (zero_lt_one.trans hu1).ne'
    have hlu : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
    have hluc : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlu
    have hlog_c : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu0).ofReal_comp
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((t * Real.log x : ℝ) : ℂ) * I))
        (Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) * ((t : ℂ) * ((u⁻¹ : ℝ) : ℂ) * I)) u := by
      have harg : HasDerivAt (fun x : ℝ => ((t * Real.log x : ℝ) : ℂ) * I)
          ((t : ℂ) * ((u⁻¹ : ℝ) : ℂ) * I) u := by
        have h1 : (fun x : ℝ => ((t * Real.log x : ℝ) : ℂ) * I) =
            fun x : ℝ => (t : ℂ) * (Real.log x : ℂ) * I := by ext x; push_cast; ring
        rw [h1]
        exact (hlog_c.const_mul (t : ℂ)).mul_const I
      exact harg.cexp
    have hden : HasDerivAt (fun x : ℝ => (t : ℂ) * I * (Real.log x : ℂ))
        ((t : ℂ) * I * ((u⁻¹ : ℝ) : ℂ)) u :=
      hlog_c.const_mul ((t : ℂ) * I)
    have hdiv := hexp.div hden (mul_ne_zero (mul_ne_zero htc Complex.I_ne_zero) hluc)
    refine hdiv.congr_deriv ?_
    dsimp only [phaseWeight, R]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [htc, Complex.I_ne_zero, huc, hluc]
  have hsplit : ∫ u in a..b, phaseWeight t u = H b - H a + ∫ u in a..b, R u := by
    rw [← hftc2, intervalIntegral.integral_sub
      ((hc_pw.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
      ((hc_R.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)]
    ring
  rw [hsplit]
  have hnorm_H : ∀ u : ℝ, Real.exp 1 ≤ u → ‖H u‖ ≤ 1 := by
    intro u hu
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
    have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu
    dsimp only [H]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
    exact div_le_one_of_le₀ (by nlinarith only [ht, hlu]) (by positivity)
  have hnorm_R : ‖∫ u in a..b, R u‖ ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := R)
    have hc_rhs : ContinuousOn (fun u : ℝ => (1 : ℝ) / (u * (Real.log u) ^ 2)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.div (continuousOn_id.mul (hlog.pow 2))
        fun u hu => mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
          (pow_ne_zero 2 (Real.log_pos (ha1.trans_le hu.1)).ne')
    have h2 : ∫ u in a..b, ‖R u‖ ≤ ∫ u in a..b, (1 : ℝ) / (u * (Real.log u) ^ 2) := by
      refine intervalIntegral.integral_mono_on hab
        ((hc_R.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable).norm
        hc_rhs.intervalIntegrable fun u hu => ?_
      have hu0 : 0 < u := (Real.exp_pos 1).trans_le (ha.trans hu.1)
      have hlu : 0 < Real.log u := by linarith [(Real.le_log_iff_exp_le hu0).mpr (ha.trans hu.1)]
      dsimp only [R]
      rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : 0 ≤ u * (Real.log u) ^ 2)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_mul_of_one_le_left (by positivity) ht)
    exact (h1.trans h2).trans (integral_inv_mul_log_sq_le_one ha hab)
  have htri : ‖H b - H a + ∫ u in a..b, R u‖ ≤ ‖H b‖ + ‖H a‖ + ‖∫ u in a..b, R u‖ := by
    have t1 := norm_add_le (H b - H a) (∫ u in a..b, R u)
    have t2 := norm_sub_le (H b) (H a)
    linarith
  linarith [hnorm_H b (ha.trans hab), hnorm_H a ha]

/-! ### Part 2: Prime-Band vs. von Mangoldt Reduction -/

private lemma norm_band_sub_Ioc_primes_le {Y Z : ℝ}
    (f : ℕ → ℂ) (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1 / (p : ℝ))
    (inst : DecidablePred (fun p : ℕ => Y ≤ (p : ℝ))) :
    ‖Finset.sum (@Finset.filter ℕ (fun p : ℕ => Y ≤ (p : ℝ)) inst (Nat.primesLE ⌊Z⌋₊)) f -
        Finset.sum ((Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime) f‖ ≤ 1 := by
  let S := @Finset.filter ℕ (fun p : ℕ => Y ≤ (p : ℝ)) inst (Nat.primesLE ⌊Z⌋₊)
  let S' := (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime
  have hsub : S' ⊆ S := by
    intro p hp
    simp only [S', S, Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE_eq_filter_Icc_one,
      Finset.mem_Icc] at hp ⊢
    refine ⟨⟨⟨hp.2.one_lt.le, hp.1.2⟩, hp.2⟩, ?_⟩
    exact (Nat.lt_of_floor_lt hp.1.1).le
  have hsdiff_sub : S \ S' ⊆ {⌊Y⌋₊} := by
    intro p hp
    simp only [Finset.mem_sdiff, S, S', Finset.mem_filter, Finset.mem_Ioc,
      Nat.primesLE_eq_filter_Icc_one, Finset.mem_Icc, Finset.mem_singleton] at hp ⊢
    have hle : ⌊Y⌋₊ ≤ p := by
      have h1 := Nat.floor_mono hp.1.2
      rwa [Nat.floor_natCast] at h1
    have hnotgt : ¬ ⌊Y⌋₊ < p := fun hgt => hp.2 ⟨⟨hgt, hp.1.1.1.2⟩, hp.1.1.2⟩
    omega
  have hdiff_eq : Finset.sum S f - Finset.sum S' f = Finset.sum (S \ S') f := by
    have h := Finset.sum_sdiff hsub (f := f)
    linear_combination -h
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ S \ S', ‖f p‖ ≤ (1 : ℝ) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    simp only [S, Finset.mem_filter, Nat.primesLE_eq_filter_Icc_one] at hpS
    have hp_pr : p.Prime := hpS.1.2
    refine (hf p hp_pr).trans ?_
    exact div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_lt.le) (by positivity)
  calc ∑ p ∈ S \ S', ‖f p‖
      ≤ ∑ _p ∈ S \ S', (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((S \ S').card : ℝ) := by simp
    _ ≤ (({⌊Y⌋₊} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsdiff_sub
    _ = 1 := by simp

private lemma sum_Icc_nonPrime_vonMangoldt_le (u : ℝ) :
    ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (if k.Prime then (0 : ℝ) else Λ k) ≤
      (Real.log 4 + 4) * 3 * Real.sqrt u := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊u⌋₊) Nat.Prime Λ
  have hpsi : Chebyshev.psi u = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, Λ k := by
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have htheta : Chebyshev.theta u = ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, Λ p := by
    rw [Chebyshev.theta, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have heq : ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (if k.Prime then (0 : ℝ) else Λ k) =
      Chebyshev.psi u - Chebyshev.theta u := by
    have h1 : ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (if k.Prime then (0 : ℝ) else Λ k) =
        ∑ k ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n => ¬n.Prime), Λ k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> rfl
    rw [h1, hpsi, htheta, ← hsplit]
    ring
  rw [heq]
  have hap : psiAP u 1 0 = Chebyshev.psi u ∧ thetaAP u 1 0 = Chebyshev.theta u := by
    constructor
    · rw [psiAP, hpsi]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp [Nat.ModEq, Nat.mod_one]
    · rw [thetaAP, Chebyshev.theta, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp [Nat.ModEq, Nat.mod_one]
  have hbd := abs_psiAP_sub_thetaAP_le u 1 0
  rw [hap.1, hap.2] at hbd
  exact (le_abs_self _).trans hbd

private lemma norm_Ioc_primes_sub_vonMangoldt_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (w : ℕ → ℂ) (hw : ∀ n : ℕ, ‖w n‖ ≤ 1) :
    ‖Finset.sum ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ)) -
        Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
          (fun n => w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤
      5 * ((Real.log 4 + 4) * 3) := by
  have ha2 : 2 ≤ a := by linarith [Real.exp_one_gt_d9]
  have hfloor_a : 2 ≤ ⌊a⌋₊ := Nat.le_floor ha2
  have hprime_eq : Finset.sum ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ)) =
      Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
        (fun n => if n.Prime then w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hpr
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
      have hln : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp [hn0, hln]
    · rfl
  rw [hprime_eq, ← Finset.sum_sub_distrib]
  have hstep1 : ‖Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (fun n =>
        (if n.Prime then w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) -
          w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤
      Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
        (fun n => (if n.Prime then (0 : ℝ) else Λ n) * ((n : ℝ) * Real.log n)⁻¹) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    split_ifs with hpr
    · simp
    · rw [zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) * Real.log n)⁻¹)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw n)) (by positivity)
  refine hstep1.trans ?_
  let c : ℕ → ℝ := fun k => if k.Prime then 0 else Λ k
  let g : ℝ → ℝ := fun u => (u * Real.log u)⁻¹
  have ha1 : 1 < a := by linarith
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ g u :=
    fun u hu => (hasDerivAt_realWeight (ha1.trans_le hu.1)).differentiableAt
  have hEq : Set.EqOn (deriv g) (fun u : ℝ => -(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2))
      (Set.Icc a b) :=
    fun u hu => (hasDerivAt_realWeight (ha1.trans_le hu.1)).deriv
  have hcont : ContinuousOn (deriv g) (Set.Icc a b) :=
    (continuousOn_realWeightDeriv ha1).congr hEq
  have hAbel := abel_summation_Ioc_one c (by linarith : 0 ≤ a) hab hdiff hcont
  change ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * g k ≤ _
  rw [hAbel]
  let K : ℝ := (Real.log 4 + 4) * 3
  have hK : 0 < K := by dsimp [K]; positivity
  have hterm_b : (∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * g b ≤ K := by
    have hb0 : 0 < b := by linarith
    have hlb : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr (ha.trans hab)
    have hsqrt_le : Real.sqrt b ≤ b := (Real.sqrt_le_left hb0.le).mpr (by nlinarith)
    calc (∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * (b * Real.log b)⁻¹
        ≤ (K * Real.sqrt b) * (b * Real.log b)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_Icc_nonPrime_vonMangoldt_le b) (by positivity)
      _ ≤ (K * b) * (b * 1)⁻¹ := by
          gcongr
      _ = K := by field_simp [hb0.ne']
  have hterm_a : 0 ≤ (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * g a := by
    have hS : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k := Finset.sum_nonneg fun k _ => by
      dsimp [c]; split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    have hga : 0 ≤ g a := by
      have ha0 : 0 < a := by linarith
      have hla : 0 < Real.log a := Real.log_pos ha1
      dsimp [g]; positivity
    exact mul_nonneg hS hga
  have hint_neg : -(∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u) ≤ 4 * K := by
    rw [← intervalIntegral.integral_neg]
    have hint1 : IntervalIntegrable
        (fun u : ℝ => -((∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u)) volume a b :=
      (intervalIntegrable_partialSum_mul_continuousOn c hab hcont).neg
    have hrpow_cont : ContinuousOn (fun u : ℝ => 2 * K * u ^ (-(3 / 2 : ℝ))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun u hu => ?_)
      exact Real.continuousAt_rpow_const u _ (Or.inl (by linarith [hu.1]))
    have hmono : ∫ u in a..b, -((∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u) ≤
        ∫ u in a..b, 2 * K * u ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hab hint1 hrpow_cont.intervalIntegrable fun u hu => ?_
      have hu_e : Real.exp 1 ≤ u := ha.trans hu.1
      have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu_e
      have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_e
      rw [hEq hu]
      have hpos_der : (Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2) ≤ 2 / u ^ 2 := by
        have h1 : Real.log u + 1 ≤ 2 * (Real.log u) ^ 2 := by nlinarith only [hlu]
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hu0)]
        nlinarith only [h1, sq_pos_of_pos hu0]
      have hpow_eq : Real.sqrt u * (2 / u ^ 2) = 2 * u ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, show (2 : ℝ) / u ^ 2 = 2 * (u ^ (2 : ℕ))⁻¹ by ring,
          ← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le]
        calc u ^ (1 / 2 : ℝ) * (2 * u ^ (-((2 : ℕ) : ℝ)))
            = 2 * (u ^ (1 / 2 : ℝ) * u ^ (-(2 : ℝ))) := by push_cast; ring
          _ = 2 * u ^ ((1 / 2 : ℝ) + -(2 : ℝ)) := by rw [← Real.rpow_add hu0]
          _ = 2 * u ^ (-(3 / 2 : ℝ)) := by norm_num
      calc -((∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) *
              (-(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2)))
          = (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * ((Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2)) := by
              ring
        _ ≤ (K * Real.sqrt u) * (2 / u ^ 2) :=
            mul_le_mul (sum_Icc_nonPrime_vonMangoldt_le u) hpos_der (by positivity) (by positivity)
        _ = K * (Real.sqrt u * (2 / u ^ 2)) := by ring
        _ = 2 * K * u ^ (-(3 / 2 : ℝ)) := by rw [hpow_eq]; ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have h0_notin : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_notin⟩)]
    have hexp : (-(3 / 2 : ℝ)) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    have ha_inv : a ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hb_nn : 0 ≤ b ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hint_le2 : (b ^ (-(1 / 2 : ℝ)) - a ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) ≤ 2 := by
      have heq : (b ^ (-(1 / 2 : ℝ)) - a ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) =
          2 * a ^ (-(1 / 2 : ℝ)) - 2 * b ^ (-(1 / 2 : ℝ)) := by ring
      rw [heq]; linarith
    nlinarith only [hK, hint_le2]
  linarith

/-! ### Part 3: The Three Frequency / Character Regimes -/

/-- Case 1 (Large `|t|`): Real-weight Abel summation from `norm_psiCharTwisted_large_t`. -/
private lemma norm_sum_large_t_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hpsi : ∀ u ∈ Set.Icc a b, ‖psiCharTwisted u χ t‖ ≤ u / (Real.log u) ^ 2) :
    ‖Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => (χ (n : ZMod q) * archPhase t n) * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 4 := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q) * (Λ n : ℂ) * archPhase t n
  let g : ℝ → ℂ := fun u => (((u * Real.log u)⁻¹ : ℝ) : ℂ)
  have hcongr : Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => (χ (n : ZMod q) * archPhase t n) * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) =
      Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (fun n => c n * g n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [c, g]; ring
  rw [hcongr]
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ g u :=
    fun u hu => (hasDerivAt_realWeight (ha1.trans_le hu.1)).ofReal_comp.differentiableAt
  have hEq : Set.EqOn (deriv g)
      (fun u : ℝ => (((-(Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2) : ℝ) : ℂ))) (Set.Icc a b) :=
    fun u hu => (hasDerivAt_realWeight (ha1.trans_le hu.1)).ofReal_comp.deriv
  have hcont : ContinuousOn (deriv g) (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_realWeightDeriv ha1)).congr hEq
  rw [abel_summation_Ioc_one c (by linarith : 0 ≤ a) hab hdiff hcont]
  have htri : ‖(∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * g b - (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * g a -
        ∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u‖ ≤
      ‖(∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * g b‖ + ‖(∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * g a‖ +
        ‖∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u‖ := by
    have t1 := norm_sub_le ((∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * g b - (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * g a)
      (∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u)
    have t2 := norm_sub_le ((∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * g b)
      ((∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * g a)
    linarith
  have hbd_pt : ∀ u ∈ Set.Icc a b, ‖(∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * g u‖ ≤ 1 := by
    intro u hu
    have hu_e : Real.exp 1 ≤ u := ha.trans hu.1
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu_e
    have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_e
    have hlu0 : 0 < Real.log u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (u * Real.log u)⁻¹)]
    calc ‖psiCharTwisted u χ t‖ * (u * Real.log u)⁻¹
        ≤ (u / (Real.log u) ^ 2) * (u * Real.log u)⁻¹ :=
          mul_le_mul_of_nonneg_right (hpsi u hu) (by positivity)
      _ = 1 / (Real.log u) ^ 3 := by field_simp [hu0.ne', hlu0.ne']
      _ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hlu) (by positivity)
  have hint_bd : ‖∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u‖ ≤ 2 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
      (f := fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u)
    have hint_lhs := intervalIntegrable_partialSum_mul_continuousOn c hab hcont
    have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
    have hc_rhs : ContinuousOn (fun u : ℝ => (2 : ℝ) * ((1 : ℝ) / (u * (Real.log u) ^ 2)))
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.mul (hlog_cont.pow 2))
        fun u hu => mul_ne_zero (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
          (pow_ne_zero 2 (Real.log_pos (ha1.trans_le hu.1)).ne'))
    have h2 : ∫ u in a..b, ‖(∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv g u‖ ≤
        ∫ u in a..b, 2 * ((1 : ℝ) / (u * (Real.log u) ^ 2)) := by
      refine intervalIntegral.integral_mono_on hab hint_lhs.norm hc_rhs.intervalIntegrable fun u hu => ?_
      have hu_e : Real.exp 1 ≤ u := ha.trans hu.1
      have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu_e
      have hlu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_e
      have hlu0 : 0 < Real.log u := by linarith
      rw [hEq hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by linarith : 0 < Real.log u + 1),
        abs_of_pos (by positivity : 0 < u ^ 2 * (Real.log u) ^ 2)]
      have hder_le : (Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2) ≤ 2 / (u ^ 2 * Real.log u) := by
        calc (Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2)
            ≤ (2 * Real.log u) / (u ^ 2 * (Real.log u) ^ 2) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 2 / (u ^ 2 * Real.log u) := by field_simp [hu0.ne', hlu0.ne']
      calc ‖psiCharTwisted u χ t‖ * ((Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2))
          ≤ (u / (Real.log u) ^ 2) * (2 / (u ^ 2 * Real.log u)) :=
            mul_le_mul (hpsi u hu) hder_le (by positivity) (by positivity)
        _ = (2 * (1 / (u * (Real.log u) ^ 2))) * (1 / Real.log u) := by
            field_simp [hu0.ne', hlu0.ne']
        _ ≤ 2 * (1 / (u * (Real.log u) ^ 2)) :=
            mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hlu hlu0.le)
    rw [intervalIntegral.integral_const_mul] at h2
    linarith [h1.trans h2, integral_inv_mul_log_sq_le_one ha hab]
  linarith [hbd_pt b ⟨hab, le_rfl⟩, hbd_pt a ⟨le_rfl, hab⟩]

/-- Case 2 (Small `|t|`, `χ ≠ 1`): Oscillatory Abel summation from `psiChar` cancellation. -/
private lemma norm_sum_small_t_nonprincipal_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hpsi : ∀ u ∈ Set.Icc a b, ‖psiChar u χ‖ * (|t| + 2) ≤ u / Real.log u) :
    ‖Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => (χ (n : ZMod q) * archPhase t n) * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 3 := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q) * (Λ n : ℂ)
  have hcongr : Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => (χ (n : ZMod q) * archPhase t n) * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) =
      Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (fun n => c n * phaseWeight t n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [c, phaseWeight, archPhase]; ring
  rw [hcongr]
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ (phaseWeight t) u :=
    fun u hu => (hasDerivAt_phaseWeight t (ha1.trans_le hu.1)).differentiableAt
  have hEq : Set.EqOn (deriv (phaseWeight t)) (phaseWeightDeriv t) (Set.Icc a b) :=
    fun u hu => (hasDerivAt_phaseWeight t (ha1.trans_le hu.1)).deriv
  have hcont : ContinuousOn (deriv (phaseWeight t)) (Set.Icc a b) :=
    (continuousOn_phaseWeightDeriv t ha1).congr hEq
  rw [abel_summation_Ioc_one c (by linarith : 0 ≤ a) hab hdiff hcont]
  have hc_eq : ∀ u : ℝ, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) = psiChar u χ := fun _ => rfl
  have hint_congr : ∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv (phaseWeight t) u =
      ∫ u in a..b, psiChar u χ * phaseWeightDeriv t u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [hEq hu, hc_eq u]
  rw [hc_eq b, hc_eq a, hint_congr]
  have hint_E : IntervalIntegrable (fun u : ℝ => psiChar u χ * phaseWeightDeriv t u) volume a b := by
    have h := intervalIntegrable_partialSum_mul_continuousOn c hab (continuousOn_phaseWeightDeriv t ha1)
    simpa only [hc_eq] using h
  exact norm_abel_oscillatory_error_le (E := fun u => psiChar u χ) ha hab hint_E hpsi

/-- Case 3 (Small `|t|`, `χ = 1`, `1 ≤ |t|`): Oscillatory Abel summation + IBP on main term. -/
private lemma norm_sum_small_t_principal_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (t : ℝ) (ht : 1 ≤ |t|)
    (hpsi : ∀ u ∈ Set.Icc a b, |Chebyshev.psi u - u| * (|t| + 2) ≤ u / Real.log u) :
    ‖Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => archPhase t n * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 6 := by
  let c : ℕ → ℂ := fun n => (Λ n : ℂ)
  have hcongr : Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
      (fun n => archPhase t n * (Λ n : ℂ) *
        ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) =
      Finset.sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (fun n => c n * phaseWeight t n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [c, phaseWeight, archPhase]; ring
  rw [hcongr]
  have ha1 : 1 < a := by linarith [Real.exp_one_gt_d9]
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ (phaseWeight t) u :=
    fun u hu => (hasDerivAt_phaseWeight t (ha1.trans_le hu.1)).differentiableAt
  have hEq : Set.EqOn (deriv (phaseWeight t)) (phaseWeightDeriv t) (Set.Icc a b) :=
    fun u hu => (hasDerivAt_phaseWeight t (ha1.trans_le hu.1)).deriv
  have hcont : ContinuousOn (deriv (phaseWeight t)) (Set.Icc a b) :=
    (continuousOn_phaseWeightDeriv t ha1).congr hEq
  rw [abel_summation_Ioc_one c (by linarith : 0 ≤ a) hab hdiff hcont]
  have hS_eq : ∀ u : ℝ, ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k = (Chebyshev.psi u : ℂ) := by
    intro u
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    simp [c]
  let E : ℝ → ℂ := fun u => ((Chebyshev.psi u - u : ℝ) : ℂ)
  have hS_split : ∀ u : ℝ, ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k = (u : ℂ) + E u := by
    intro u; rw [hS_eq]; dsimp only [E]; push_cast; ring
  have hint_c : IntervalIntegrable
      (fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * phaseWeightDeriv t u) volume a b :=
    intervalIntegrable_partialSum_mul_continuousOn c hab (continuousOn_phaseWeightDeriv t ha1)
  have hint_u : IntervalIntegrable (fun u : ℝ => (u : ℂ) * phaseWeightDeriv t u) volume a b :=
    ((Complex.continuous_ofReal.continuousOn.mul (continuousOn_phaseWeightDeriv t ha1)).mono
      (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hint_E : IntervalIntegrable (fun u : ℝ => E u * phaseWeightDeriv t u) volume a b := by
    have heq : (fun u : ℝ => E u * phaseWeightDeriv t u) =
        fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * phaseWeightDeriv t u -
          (u : ℂ) * phaseWeightDeriv t u := by
      ext u; rw [hS_split u]; ring
    rw [heq]
    exact hint_c.sub hint_u
  have hint_split : ∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv (phaseWeight t) u =
      (∫ u in a..b, (u : ℂ) * phaseWeightDeriv t u) +
        (∫ u in a..b, E u * phaseWeightDeriv t u) := by
    have h1 : ∫ u in a..b, (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) * deriv (phaseWeight t) u =
        ∫ u in a..b, ((u : ℂ) * phaseWeightDeriv t u + E u * phaseWeightDeriv t u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      rw [hEq hu, hS_split u]; ring
    rw [h1, intervalIntegral.integral_add hint_u hint_E]
  rw [hS_split b, hS_split a, hint_split]
  have halg : ((b : ℂ) + E b) * phaseWeight t b - ((a : ℂ) + E a) * phaseWeight t a -
      ((∫ u in a..b, (u : ℂ) * phaseWeightDeriv t u) +
        (∫ u in a..b, E u * phaseWeightDeriv t u)) =
      ((b : ℂ) * phaseWeight t b - (a : ℂ) * phaseWeight t a -
        ∫ u in a..b, (u : ℂ) * phaseWeightDeriv t u) +
      (E b * phaseWeight t b - E a * phaseWeight t a -
        ∫ u in a..b, E u * phaseWeightDeriv t u) := by ring
  rw [halg]
  have hmain := norm_oscillatory_main_term_le ha hab ht
  have herr := norm_abel_oscillatory_error_le ha hab hint_E (fun u hu => by
    have : ‖E u‖ = |Chebyshev.psi u - u| := by dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [this]; exact hpsi u hu)
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Part 4: Main Assembly (`CommunityColemanVKStmt` & `ColemanVKPrimeSumInput`) -/

private lemma eventually_exp_mul_rpow_beats_linear {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, C * L * Real.exp (-(γ / 2) * L ^ (3 / 8 : ℝ)) ≤ 1 := by
  have ho := (isLittleO_rpow_exp_pos_mul_atTop (8 / 3 : ℝ) (by positivity : 0 < γ / 2)).bound
    (by positivity : 0 < 1 / C)
  have ht : Tendsto (fun L : ℝ => L ^ (3 / 8 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)
  filter_upwards [ht.eventually ho, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have hL38 : 0 < L ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1 : (L ^ (3 / 8 : ℝ)) ^ (8 / 3 : ℝ) ≤ (1 / C) * Real.exp ((γ / 2) * L ^ (3 / 8 : ℝ)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL38.le _),
      abs_of_pos (Real.exp_pos _)] using hL
  have hpow : (L ^ (3 / 8 : ℝ)) ^ (8 / 3 : ℝ) = L := by
    rw [← Real.rpow_mul hL0.le]; norm_num
  rw [hpow] at h1
  have h2 : C * L ≤ Real.exp ((γ / 2) * L ^ (3 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 hC.le
    rwa [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] at this
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h2

/-- Unconditional pure-Mathlib proof of `CommunityColemanVKStmt`
(`L-erdos-eps-coleman-vk-prime-sum`). -/
theorem communityColemanVKStmt_proved : Community.CommunityColemanVKStmt := by
  obtain ⟨C_sw, hC_sw, γ_sw, hγ_sw, hsw⟩ := norm_psiChar_siegelWalfisz 1 (by norm_num)
  obtain ⟨C_pnt, hC_pnt, γ_pnt, hγ_pnt, hpnt⟩ := abs_psi_sub_id_le_exp
  let c₀ : ℝ := min (γ_sw / 2) (γ_pnt / 2)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀_sw : c₀ ≤ γ_sw / 2 := min_le_left _ _
  have hc₀_pnt : c₀ ≤ γ_pnt / 2 := min_le_right _ _
  let B : ℝ := 1 + 5 * ((Real.log 4 + 4) * 3) + 6
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have hL_ev : ∀ᶠ L : ℝ in atTop,
      4 ≤ L ∧
      2 ≤ L ^ (3 / 4 : ℝ) ∧
      2 * Real.log L ≥ 1 ∧
      (3 * L) ^ (1 / 125 : ℝ) ≤ L ^ (3 / 4 : ℝ) ∧
      2 ≤ Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ∧
      (3 * C_sw) * L * Real.exp (-(γ_sw / 2) * L ^ (3 / 8 : ℝ)) ≤ 1 ∧
      (3 * C_pnt) * L * Real.exp (-(γ_pnt / 2) * L ^ (3 / 8 : ℝ)) ≤ 1 ∧
      L ^ (3 / 4 : ℝ) + Real.log 2 ≤ L := by
    have hq_lt : ∀ᶠ L : ℝ in atTop, (3 * L) ^ (1 / 125 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
      have ht : Tendsto (fun L : ℝ => L ^ (3 / 4 - 1 / 125 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 125)
      filter_upwards [ht.eventually_ge_atTop ((3 : ℝ) ^ (1 / 125 : ℝ)),
        eventually_gt_atTop (0 : ℝ)] with L hL hL0
      rw [Real.mul_rpow (by norm_num) hL0.le]
      have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le (1 / 125 : ℝ))
      rw [← Real.rpow_add hL0, show (3 / 4 - 1 / 125 : ℝ) + 1 / 125 = 3 / 4 by norm_num] at hmul
      exact hmul
    have hY_lt : ∀ᶠ L : ℝ in atTop, L ^ (3 / 4 : ℝ) + Real.log 2 ≤ L := by
      have ht : Tendsto (fun L : ℝ => L ^ (1 / 4 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [ht.eventually_ge_atTop 2, eventually_ge_atTop (2 * Real.log 2),
        eventually_gt_atTop (0 : ℝ)] with L hL hL2 hL0
      have h1 : 2 * L ^ (3 / 4 : ℝ) ≤ L := by
        have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le (3 / 4 : ℝ))
        rw [← Real.rpow_add hL0, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
        exact hmul
      linarith
    filter_upwards [
      eventually_ge_atTop (4 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop (1 / 2 : ℝ),
      hq_lt,
      (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hc₀).mpr
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)))).eventually_ge_atTop 2,
      eventually_exp_mul_rpow_beats_linear (by positivity : 0 < 3 * C_sw) hγ_sw,
      eventually_exp_mul_rpow_beats_linear (by positivity : 0 < 3 * C_pnt) hγ_pnt,
      hY_lt
    ] with L h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, by linarith, h4, h5, h6, h7, h8⟩
  filter_upwards [norm_psiCharTwisted_large_t hc₀, Real.tendsto_log_atTop.eventually hL_ev,
    eventually_ge_atTop (4 : ℝ)] with X hlarge hL hX4
  obtain ⟨hL4, hL34_2, h2ll, hq_le_L34, hexp_ge2, hsw_beat, hpnt_beat, hY_le_X2⟩ := hL
  set L : ℝ := Real.log X
  set Y₀ : ℝ := Real.exp (L ^ (3 / 4 : ℝ))
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hY₀_ge_e : Real.exp 1 ≤ Y₀ := Real.exp_le_exp.mpr (by linarith)
  have hY₀_ge2 : 2 ≤ Y₀ := by linarith [Real.exp_one_gt_d9]
  have hY₀_le_X2 : Y₀ ≤ X / 2 := by
    have h1 : Real.exp (L ^ (3 / 4 : ℝ)) * 2 ≤ Real.exp L := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      exact Real.exp_le_exp.mpr hY_le_X2
    rw [Real.exp_log hX0] at h1
    linarith
  have hlog2X2_le : Real.log (2 * X ^ 2) ≤ 3 * L := by
    have h1 : 2 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX4]
    calc Real.log (2 * X ^ 2) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * L := by rw [Real.log_pow]; norm_num; rfl
  have hlog2X2_nn : 0 ≤ Real.log (2 * X ^ 2) := Real.log_nonneg (by nlinarith only [hX4])
  intro q hq hq_bd χ t ht_hi hor
  have hq_le_L34' : (q : ℝ) ≤ L ^ (3 / 4 : ℝ) :=
    hq_bd.trans ((Real.rpow_le_rpow hlog2X2_nn hlog2X2_le (by norm_num)).trans hq_le_L34)
  let w : ℕ → ℂ := fun n => χ (n : ZMod q) * archPhase t n
  have hw : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n => by
    dsimp only [w]
    rw [norm_mul, show ‖archPhase t n‖ = 1 by unfold archPhase; exact Complex.norm_exp_ofReal_mul_I _]
    rw [mul_one]
    exact χ.norm_le_one (n : ZMod q)
  change ‖Finset.sum (@Finset.filter ℕ (fun p : ℕ => Y₀ ≤ (p : ℝ))
      (fun _ => Classical.propDecidable _) (Nat.primesLE ⌊X / 2⌋₊)) (fun p => w p / (p : ℂ))‖ ≤ B
  let S_band := @Finset.filter ℕ (fun p : ℕ => Y₀ ≤ (p : ℝ))
    (fun _ => Classical.propDecidable _) (Nat.primesLE ⌊X / 2⌋₊)
  change ‖Finset.sum S_band (fun p => w p / (p : ℂ))‖ ≤ B
  have hstep_band : ‖Finset.sum S_band (fun p => w p / (p : ℂ)) -
      Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ))‖ ≤ 1 :=
    norm_band_sub_Ioc_primes_le (Y := Y₀) (Z := X / 2) (fun p => w p / (p : ℂ))
      (fun p _ => by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hw p) (Nat.cast_nonneg p))
      (fun _ => Classical.propDecidable _)
  have hstep_pp := norm_Ioc_primes_sub_vonMangoldt_le hY₀_ge_e hY₀_le_X2 w hw
  have hgoal_le : ‖Finset.sum S_band (fun p => w p / (p : ℂ))‖ ≤
      1 + 5 * ((Real.log 4 + 4) * 3) +
        ‖Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
          (fun n => w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ := by
    have t1 := norm_le_norm_sub_add
      (Finset.sum S_band (fun p => w p / (p : ℂ)))
      (Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ)))
    have t2 := norm_le_norm_sub_add
      (Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ)))
      (Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
        (fun n => w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)))
    linarith only [t1, t2, hstep_band, hstep_pp]
  by_cases hbig : Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ≤ |t|
  · -- Regime 1: Large `|t|` (any `χ`)
    have hsum6 : ‖Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
        (fun n => w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 4 :=
      norm_sum_large_t_le hY₀_ge_e hY₀_le_X2 χ t fun u hu =>
        hlarge q hq hq_bd χ t hbig ht_hi u hu.1 (hu.2.trans (by linarith))
    dsimp only [B]
    linarith only [hgoal_le, hsum6]
  · -- Small `|t| < exp (c₀ * L^(3/8))`
    push Not at hbig
    have ht_plus2 : |t| + 2 ≤ 2 * Real.exp (c₀ * L ^ (3 / 8 : ℝ)) := by linarith
    by_cases hχ : χ ≠ 1
    · -- Regime 2: Nonprincipal `χ ≠ 1`, small `|t|`
      have hsum3 : ‖Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
          (fun n => w n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 3 := by
        refine norm_sum_small_t_nonprincipal_le hY₀_ge_e hY₀_le_X2 χ t fun u hu => ?_
        have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hY₀_ge_e.trans hu.1)
        have hu2 : 2 ≤ u := hY₀_ge2.trans hu.1
        have hlogu_lo : L ^ (3 / 4 : ℝ) ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu.1
        have hlogu_hi : Real.log u ≤ L := Real.log_le_log hu0 (hu.2.trans (by linarith))
        have hlogu_pos : 0 < Real.log u := by linarith
        have hq_logu : (q : ℝ) ≤ (Real.log u) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact hq_le_L34'.trans hlogu_lo
        have hsqrt_lo : L ^ (3 / 8 : ℝ) ≤ Real.sqrt (Real.log u) := by
          rw [Real.sqrt_eq_rpow]
          have h1 := Real.rpow_le_rpow (by positivity) hlogu_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hL0.le, show (3 / 4 : ℝ) * (1 / 2) = 3 / 8 by norm_num] at h1
          exact h1
        have hpsi_u := hsw u q χ hu2 hq hq_logu hχ
        have hexp_comb : Real.exp (-γ_sw * Real.sqrt (Real.log u)) *
            Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ≤ Real.exp (-(γ_sw / 2) * L ^ (3 / 8 : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : γ_sw * L ^ (3 / 8 : ℝ) ≤ γ_sw * Real.sqrt (Real.log u) :=
            mul_le_mul_of_nonneg_left hsqrt_lo hγ_sw.le
          have h2 : c₀ * L ^ (3 / 8 : ℝ) ≤ (γ_sw / 2) * L ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hc₀_sw (Real.rpow_nonneg hL0.le _)
          linarith
        rw [le_div_iff₀ hlogu_pos]
        calc ‖psiChar u χ‖ * (|t| + 2) * Real.log u
            ≤ (C_sw * u * Real.exp (-γ_sw * Real.sqrt (Real.log u))) *
                (2 * Real.exp (c₀ * L ^ (3 / 8 : ℝ))) * L := by
              have h1 := mul_le_mul hpsi_u ht_plus2 (by positivity) (by positivity)
              exact mul_le_mul h1 hlogu_hi hlogu_pos.le (by positivity)
          _ = u * ((2 * C_sw) * L *
                (Real.exp (-γ_sw * Real.sqrt (Real.log u)) * Real.exp (c₀ * L ^ (3 / 8 : ℝ)))) := by
              ring
          _ ≤ u * ((3 * C_sw) * L * Real.exp (-(γ_sw / 2) * L ^ (3 / 8 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ hu0.le
              have h23 : (2 * C_sw) * L ≤ (3 * C_sw) * L := by nlinarith only [hC_sw, hL0]
              exact mul_le_mul h23 hexp_comb (by positivity) (by positivity)
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left hsw_beat hu0.le
          _ = u := mul_one u
      dsimp only [B]
      linarith only [hgoal_le, hsum3]
    · -- Regime 3: Principal `χ = 1`, `2 * log (log X) ≤ |t| < exp (c₀ * L^(3/8))`
      push Not at hχ
      have ht_ge1 : 1 ≤ |t| := by
        rcases hor with hne | h2t
        · exact absurd hχ hne
        · linarith
      have hq_lt_Y₀ : (q : ℝ) < Y₀ := by
        have hlt : L ^ (3 / 4 : ℝ) < Real.exp (L ^ (3 / 4 : ℝ)) := by
          linarith [Real.add_one_le_exp (L ^ (3 / 4 : ℝ))]
        exact hq_le_L34'.trans_lt hlt
      have hprime_triv : Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime)
            (fun p => w p / (p : ℂ)) =
          Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime)
            (fun p => archPhase t p / (p : ℂ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_gt_q : q < p := by
          have h1 : Y₀ < (p : ℝ) := Nat.lt_of_floor_lt hp.1.1
          exact_mod_cast hq_lt_Y₀.trans h1
        have hcop : p.Coprime q :=
          hp.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hp_gt_q)
        have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
        dsimp only [w]
        rw [hχ, MulChar.one_apply hunit, one_mul]
      have hstep_pp1 := norm_Ioc_primes_sub_vonMangoldt_le hY₀_ge_e hY₀_le_X2 (archPhase t)
        (fun n => by unfold archPhase; rw [Complex.norm_exp_ofReal_mul_I])
      have hsum6 : ‖Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
          (fun n => archPhase t n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))‖ ≤ 6 := by
        refine norm_sum_small_t_principal_le hY₀_ge_e hY₀_le_X2 t ht_ge1 fun u hu => ?_
        have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hY₀_ge_e.trans hu.1)
        have hu2 : 2 ≤ u := hY₀_ge2.trans hu.1
        have hlogu_lo : L ^ (3 / 4 : ℝ) ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu.1
        have hlogu_hi : Real.log u ≤ L := Real.log_le_log hu0 (hu.2.trans (by linarith))
        have hlogu_pos : 0 < Real.log u := by linarith
        have hsqrt_lo : L ^ (3 / 8 : ℝ) ≤ Real.sqrt (Real.log u) := by
          rw [Real.sqrt_eq_rpow]
          have h1 := Real.rpow_le_rpow (by positivity) hlogu_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hL0.le, show (3 / 4 : ℝ) * (1 / 2) = 3 / 8 by norm_num] at h1
          exact h1
        have hpsi_u := hpnt u hu2
        have hexp_comb : Real.exp (-γ_pnt * Real.sqrt (Real.log u)) *
            Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ≤ Real.exp (-(γ_pnt / 2) * L ^ (3 / 8 : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : γ_pnt * L ^ (3 / 8 : ℝ) ≤ γ_pnt * Real.sqrt (Real.log u) :=
            mul_le_mul_of_nonneg_left hsqrt_lo hγ_pnt.le
          have h2 : c₀ * L ^ (3 / 8 : ℝ) ≤ (γ_pnt / 2) * L ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hc₀_pnt (Real.rpow_nonneg hL0.le _)
          linarith
        rw [le_div_iff₀ hlogu_pos]
        calc |Chebyshev.psi u - u| * (|t| + 2) * Real.log u
            ≤ (C_pnt * u * Real.exp (-γ_pnt * Real.sqrt (Real.log u))) *
                (2 * Real.exp (c₀ * L ^ (3 / 8 : ℝ))) * L := by
              have h1 := mul_le_mul hpsi_u ht_plus2 (by positivity) (by positivity)
              exact mul_le_mul h1 hlogu_hi hlogu_pos.le (by positivity)
          _ = u * ((2 * C_pnt) * L *
                (Real.exp (-γ_pnt * Real.sqrt (Real.log u)) * Real.exp (c₀ * L ^ (3 / 8 : ℝ)))) := by
              ring
          _ ≤ u * ((3 * C_pnt) * L * Real.exp (-(γ_pnt / 2) * L ^ (3 / 8 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ hu0.le
              have h23 : (2 * C_pnt) * L ≤ (3 * C_pnt) * L := by nlinarith only [hC_pnt, hL0]
              exact mul_le_mul h23 hexp_comb (by positivity) (by positivity)
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left hpnt_beat hu0.le
          _ = u := mul_one u
      have htri1 := norm_le_norm_sub_add
        (Finset.sum S_band (fun p => w p / (p : ℂ)))
        (Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime) (fun p => w p / (p : ℂ)))
      have htri2 := norm_le_norm_sub_add
        (Finset.sum ((Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊).filter Nat.Prime) (fun p => archPhase t p / (p : ℂ)))
        (Finset.sum (Finset.Ioc ⌊Y₀⌋₊ ⌊X / 2⌋₊)
          (fun n => archPhase t n * (Λ n : ℂ) * ((((n : ℝ) * Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)))
      rw [hprime_triv] at htri1 hstep_band
      dsimp only [B]
      linarith only [htri1, htri2, hstep_band, hstep_pp1, hsum6]

/-- Unconditional pure-Mathlib construction of `ColemanVKPrimeSumInput`. -/
theorem colemanVKPrimeSumInput_proved : ColemanVKPrimeSumInput :=
  Community.colemanVKPrimeSumInput_of_community communityColemanVKStmt_proved

end

end AllScalesEPSElliott.AntBridge
