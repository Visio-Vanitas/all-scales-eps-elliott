import AllScalesEPSElliott.Stage2Elliott.ChebyshevElementary
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Elementary derivation of `ClassicalPNTPrimeSumInput` directly from `ModFiveThetaInput`
via real/imaginary Abel partial summation on `(exp ((log X)^(1/2)), X/2]`.
-/

namespace AllScalesEPSElliott

open Real Filter Finset MeasureTheory
open scoped Topology

noncomputable section

private def primeLogCoeff (n : ℕ) : ℝ :=
  if n.Prime then log (n : ℝ) else 0

private theorem primeLogCoeff_sum (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, primeLogCoeff n = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  unfold primeLogCoeff
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n; simp [Nat.mem_primesLE, and_comm]

private theorem theta_classical_error (hθ : ModFiveThetaInput) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ B * x * exp (-c * √(log x)) := by
  obtain ⟨c, hc, B, hB, he⟩ := hθ.estimate
  refine ⟨c, hc, 2 * B, by positivity, he.mono fun x hx => ?_⟩
  rw [← thetaModFive_sum]
  have h1 := hx true; have h2 := hx false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have hsplit : thetaModFive true x + thetaModFive false x - x =
      (thetaModFive true x - 1 / 4 * x) + (thetaModFive false x - 3 / 4 * x) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private theorem recWeight_integral_eq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x * log x)⁻¹) = log (log b) - log (log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (log x))
  · intro x hx
    have hx1 : 1 < x := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have hh := (hasDerivAt_log (log_pos hx1).ne').comp x (hasDerivAt_log (zero_lt_one.trans hx1).ne')
    simpa [Function.comp_def, mul_comm, inv_mul_eq_div] using hh
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.mul (continuousOn_id.log (fun x hx =>
      (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne'))).inv₀
      fun x hx => (mul_pos (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
        (log_pos (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))).ne'

private theorem inv_log_sq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x * (log x) ^ 2)⁻¹) = (log a)⁻¹ - (log b)⁻¹ := by
  rw [show (log a)⁻¹ - (log b)⁻¹ = -(log b)⁻¹ - -(log a)⁻¹ by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -(log x)⁻¹)
  · intro x hx
    have hx1 : 1 < x := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have h1 := ((hasDerivAt_log (zero_lt_one.trans hx1).ne').inv (log_pos hx1).ne').neg
    convert h1 using 1
    field_simp [(zero_lt_one.trans hx1).ne', (log_pos hx1).ne']
  · apply ContinuousOn.intervalIntegrable
    have hlog : ContinuousOn log (Set.uIcc a b) :=
      continuousOn_id.log (fun x hx =>
        (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne')
    exact (continuousOn_id.mul (hlog.pow 2)).inv₀ fun x hx =>
      (mul_pos (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
        (sq_pos_of_pos (log_pos (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)))).ne'

private def trigKern (isSin : Bool) (t x : ℝ) : ℝ :=
  (if isSin then sin (t * log x) else cos (t * log x)) / (x * log x)

private theorem trigKern_hasDerivAt (isSin : Bool) (t : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (trigKern isSin t)
      (((if isSin then t * cos (t * log x) else -t * sin (t * log x)) * log x -
        (if isSin then sin (t * log x) else cos (t * log x)) * (log x + 1)) /
          (x * log x) ^ 2) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog0 : 0 < log x := log_pos hx
  have hden : x * log x ≠ 0 := (mul_pos hx0 hlog0).ne'
  have harg : HasDerivAt (fun y => t * log y) (t * x⁻¹) x := (hasDerivAt_log hx0.ne').const_mul t
  have hden_d : HasDerivAt (fun y => y * log y) (log x + 1) x := by
    have h := (hasDerivAt_id x).mul (hasDerivAt_log hx0.ne')
    convert h using 1
    · ext y; rfl
    · rw [one_mul, id_eq, mul_inv_cancel₀ hx0.ne']
  cases isSin with
  | false =>
    have hnum : HasDerivAt (fun y => cos (t * log y)) (-sin (t * log x) * (t * x⁻¹)) x := harg.cos
    convert hnum.div hden_d hden using 1
    · ext y; simp [trigKern]
    · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hx0.ne', hlog0.ne']
  | true =>
    have hnum : HasDerivAt (fun y => sin (t * log y)) (cos (t * log x) * (t * x⁻¹)) x := harg.sin
    convert hnum.div hden_d hden using 1
    · ext y; simp [trigKern]
    · simp only [↓reduceIte]; field_simp [hx0.ne', hlog0.ne']

private theorem trigKern_deriv_bound (isSin : Bool) (t : ℝ) {x : ℝ} (hx : exp 1 ≤ x) :
    |deriv (trigKern isSin t) x| ≤ (|t| + 2) / (x ^ 2 * log x) := by
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog1 : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hlog0 : 0 < log x := by linarith
  rw [(trigKern_hasDerivAt isSin t hx1).deriv, abs_div, abs_of_pos (sq_pos_of_pos (mul_pos hx0 hlog0))]
  have hnum : |((if isSin then t * cos (t * log x) else -t * sin (t * log x)) * log x -
      (if isSin then sin (t * log x) else cos (t * log x)) * (log x + 1))| ≤
      (|t| + 2) * log x := by
    have h1 : |(if isSin then t * cos (t * log x) else -t * sin (t * log x)) * log x| ≤
        |t| * log x := by
      rw [abs_mul, abs_of_pos hlog0]
      apply mul_le_mul_of_nonneg_right _ hlog0.le
      cases isSin with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one _)
      | true =>
        simp only [↓reduceIte, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)
    have h2 : |(if isSin then sin (t * log x) else cos (t * log x)) * (log x + 1)| ≤
        2 * log x := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < log x + 1)]
      have htr : |(if isSin then sin (t * log x) else cos (t * log x))| ≤ 1 := by
        cases isSin <;> simp [abs_cos_le_one, abs_sin_le_one]
      calc _ ≤ 1 * (log x + 1) := mul_le_mul_of_nonneg_right htr (by linarith)
        _ ≤ 2 * log x := by linarith
    exact (abs_sub _ _).trans (by linarith)
  calc _ ≤ ((|t| + 2) * log x) / (x * log x) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (|t| + 2) / (x ^ 2 * log x) := by field_simp [hx0.ne', hlog0.ne']

private theorem trigKern_main_integral (isSin : Bool) {t a b : ℝ}
    (ht : t ≠ 0) (ha : 1 < a) (hab : a ≤ b) :
    |∫ x in a..b, trigKern isSin t x| ≤ 2 / (|t| * log a) := by
  have hlogA : 0 < log a := log_pos ha
  have hlogB : 0 < log b := log_pos (ha.trans_le hab)
  let F : ℝ → ℝ := fun x =>
    (if isSin then -cos (t * log x) else sin (t * log x)) / (t * log x)
  let R : ℝ → ℝ := fun x =>
    (if isSin then -cos (t * log x) else sin (t * log x)) / (t * x * (log x) ^ 2)
  have hFderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (trigKern isSin t x - R x) x := by
    intro x hx
    have hx1 : 1 < x := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have hx0 : 0 < x := zero_lt_one.trans hx1; have hlog0 : 0 < log x := log_pos hx1
    have harg : HasDerivAt (fun y => t * log y) (t * x⁻¹) x := (hasDerivAt_log hx0.ne').const_mul t
    have hden0 : t * log x ≠ 0 := mul_ne_zero ht hlog0.ne'
    cases isSin with
    | false =>
      convert harg.sin.div harg hden0 using 1
      · ext y; simp [F]
      · simp only [trigKern, R, Bool.false_eq_true, ↓reduceIte]; field_simp [ht, hx0.ne', hlog0.ne']
    | true =>
      convert harg.cos.neg.div harg hden0 using 1
      · ext y; simp [F]
      · simp only [trigKern, R, ↓reduceIte, Pi.neg_apply]; field_simp [ht, hx0.ne', hlog0.ne']
  have hlogC : ContinuousOn log (Set.uIcc a b) :=
    continuousOn_id.log (fun x hx =>
      (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne')
  have hcontK : ContinuousOn (trigKern isSin t) (Set.uIcc a b) := by
    have hnum : ContinuousOn (fun x => if isSin then sin (t * log x) else cos (t * log x)) (Set.uIcc a b) := by
      cases isSin with
      | false => exact Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlogC)
      | true => exact Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hlogC)
    exact hnum.div (continuousOn_id.mul hlogC) fun x hx =>
      (mul_pos (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
        (log_pos (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))).ne'
  have hcontR : ContinuousOn R (Set.uIcc a b) := by
    have hnum : ContinuousOn (fun x => if isSin then -cos (t * log x) else sin (t * log x)) (Set.uIcc a b) := by
      cases isSin with
      | false => exact Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hlogC)
      | true => exact (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlogC)).neg
    exact hnum.div ((continuousOn_const.mul continuousOn_id).mul (hlogC.pow 2)) fun x hx =>
      mul_ne_zero (mul_ne_zero ht (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne')
        (pow_ne_zero 2 (log_pos (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv
    (hcontK.sub hcontR).intervalIntegrable
  rw [intervalIntegral.integral_sub hcontK.intervalIntegrable hcontR.intervalIntegrable] at hftc
  have heq : (∫ x in a..b, trigKern isSin t x) = (F b - F a) + ∫ x in a..b, R x := by linarith
  have hFb : |F b| ≤ (|t| * log b)⁻¹ := by
    dsimp [F]; rw [abs_div, abs_mul, abs_of_pos hlogB, ← one_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (abs_nonneg t) hlogB.le)
    cases isSin <;> simp [abs_cos_le_one, abs_sin_le_one]
  have hFa : |F a| ≤ (|t| * log a)⁻¹ := by
    dsimp [F]; rw [abs_div, abs_mul, abs_of_pos hlogA, ← one_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (abs_nonneg t) hlogA.le)
    cases isSin <;> simp [abs_cos_le_one, abs_sin_le_one]
  have hRint : |∫ x in a..b, R x| ≤ |t|⁻¹ * ((log a)⁻¹ - (log b)⁻¹) := by
    have hnorm : |∫ x in a..b, R x| ≤ ∫ x in a..b, |R x| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have hpt : ∀ x ∈ Set.Icc a b, |R x| ≤ |t|⁻¹ * (x * (log x) ^ 2)⁻¹ := by
      intro x hx
      have hx1 : 1 < x := ha.trans_le hx.1
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlogx : 0 < log x := log_pos hx1
      dsimp [R]; rw [abs_div, abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (sq_pos_of_pos hlogx)]
      have htr : |(if isSin then -cos (t * log x) else sin (t * log x))| ≤ 1 := by
        cases isSin <;> simp [abs_cos_le_one, abs_sin_le_one]
      calc _ ≤ 1 / (|t| * x * (log x) ^ 2) := div_le_div_of_nonneg_right htr (by positivity)
        _ = |t|⁻¹ * (x * (log x) ^ 2)⁻¹ := by field_simp [hx0.ne', hlogx.ne']
    have hcontB : ContinuousOn (fun x : ℝ => |t|⁻¹ * (x * (log x) ^ 2)⁻¹) (Set.uIcc a b) :=
      continuousOn_const.mul ((continuousOn_id.mul (hlogC.pow 2)).inv₀ fun x hx =>
        (mul_pos (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
          (sq_pos_of_pos (log_pos (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)))).ne')
    have hmono := intervalIntegral.integral_mono_on hab (hcontR.abs.intervalIntegrable (μ := volume))
      (hcontB.intervalIntegrable (μ := volume)) hpt
    rw [intervalIntegral.integral_const_mul, inv_log_sq_integral ha hab] at hmono
    exact hnorm.trans hmono
  rw [heq]
  have htri : |F b - F a + ∫ x in a..b, R x| ≤ |F b| + |F a| + |∫ x in a..b, R x| := by
    linarith [abs_add_le (F b - F a) (∫ x in a..b, R x), abs_sub (F b) (F a)]
  have h1 : |F b| + |F a| + |∫ x in a..b, R x| ≤
      (|t| * log b)⁻¹ + (|t| * log a)⁻¹ + |t|⁻¹ * ((log a)⁻¹ - (log b)⁻¹) := by linarith
  refine (htri.trans h1).trans_eq ?_
  have htpos : 0 < |t| := abs_pos.mpr ht
  field_simp [htpos.ne', hlogA.ne', hlogB.ne']; ring

private theorem trig_sum_bound (isSin : Bool) {c B a b t : ℝ}
    (hc : 0 < c) (hB : 0 < B) (ha : exp 1 ≤ a) (hab : a ≤ b) (ht : t ≠ 0)
    (hθ : ∀ x ∈ Set.Icc a b, |Chebyshev.theta x - x| ≤ B * x * exp (-c * √(log x))) :
    |∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        (if isSin then sin (t * log (p : ℝ)) else cos (t * log (p : ℝ))) / (p : ℝ)| ≤
      2 / (|t| * log a) + 2 * B +
        B * (|t| + 2) * exp (-c * √(log a)) * (log (log b) - log (log a)) := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hlogA1 : 1 ≤ log a := (le_log_iff_exp_le ha0).mpr ha
  let f := trigKern isSin t
  have hfd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := fun x hx =>
    (trigKern_hasDerivAt isSin t (ha1.trans_le hx.1)).differentiableAt
  have hcontD : ContinuousOn (deriv f) (Set.Icc a b) := by
    have hlog : ContinuousOn log (Set.Icc a b) :=
      continuousOn_id.log (fun x hx => (zero_lt_one.trans (ha1.trans_le hx.1)).ne')
    have hsin : ContinuousOn (fun x => sin (t * log x)) (Set.Icc a b) :=
      Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hlog)
    have hcos : ContinuousOn (fun x => cos (t * log x)) (Set.Icc a b) :=
      Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlog)
    refine ContinuousOn.congr (f := fun x =>
      ((if isSin then t * cos (t * log x) else -t * sin (t * log x)) * log x -
        (if isSin then sin (t * log x) else cos (t * log x)) * (log x + 1)) /
          (x * log x) ^ 2) ?_ (fun x hx => (trigKern_hasDerivAt isSin t (ha1.trans_le hx.1)).deriv)
    have hnum : ContinuousOn (fun x =>
      (if isSin then t * cos (t * log x) else -t * sin (t * log x)) * log x -
        (if isSin then sin (t * log x) else cos (t * log x)) * (log x + 1)) (Set.Icc a b) := by
      cases isSin with
      | false => exact ((continuousOn_const.mul hsin).mul hlog).sub (hcos.mul (hlog.add continuousOn_const))
      | true => exact ((continuousOn_const.mul hcos).mul hlog).sub (hsin.mul (hlog.add continuousOn_const))
    exact hnum.div ((continuousOn_id.mul hlog).pow 2) fun x hx =>
      pow_ne_zero 2 (mul_pos (zero_lt_one.trans (ha1.trans_le hx.1)) (log_pos (ha1.trans_le hx.1))).ne'
  have hfi : IntegrableOn (deriv f) (Set.Icc a b) := hcontD.integrableOn_Icc
  have hsum_abel := sum_mul_eq_sub_sub_integral_mul primeLogCoeff ha0.le hab hfd hfi
  simp_rw [primeLogCoeff_sum] at hsum_abel
  rw [← intervalIntegral.integral_of_le hab] at hsum_abel
  have hsum_eq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f (n : ℝ) * primeLogCoeff n) =
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        (if isSin then sin (t * log (p : ℝ)) else cos (t * log (p : ℝ))) / (p : ℝ) := by
    rw [sum_filter]; apply sum_congr rfl; intro n _
    by_cases hp : n.Prime
    · have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [primeLogCoeff, hp, ↓reduceIte, f, trigKern]; field_simp [hl]
    · simp [primeLogCoeff, hp]
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => (hfd x (Set.uIcc_of_le hab ▸ hx)).hasDerivAt)
    (fun x _ => hasDerivAt_id x)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi) intervalIntegrable_const
  simp only [mul_one, id_eq] at hI
  have hiD : IntervalIntegrable (fun x => deriv f x * x) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi).mul_continuousOn continuousOn_id
  have hiθ : IntervalIntegrable (fun x => deriv f x * Chebyshev.theta x) volume a b := by
    simp_rw [← primeLogCoeff_sum]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc primeLogCoeff ha0.le hfi)
  have hdiff : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        (if isSin then sin (t * log (p : ℝ)) else cos (t * log (p : ℝ))) / (p : ℝ)) =
      (∫ x in a..b, f x) + f b * (Chebyshev.theta b - b) - f a * (Chebyshev.theta a - a) -
        ∫ x in a..b, deriv f x * (Chebyshev.theta x - x) := by
    have hsub_int : (∫ x in a..b, deriv f x * (Chebyshev.theta x - x)) =
        (∫ x in a..b, deriv f x * Chebyshev.theta x) - ∫ x in a..b, deriv f x * x := by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hiθ hiD
    rw [← hsum_eq, hsum_abel, hI, hsub_int]; ring
  have hend (x : ℝ) (hx : x ∈ Set.Icc a b) : |f x * (Chebyshev.theta x - x)| ≤ B := by
    have hx1 : 1 < x := ha1.trans_le hx.1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlogx1 : 1 ≤ log x := hlogA1.trans (log_le_log ha0 hx.1)
    rw [abs_mul]
    have hfx : |f x| ≤ (x * log x)⁻¹ := by
      dsimp [f, trigKern]; rw [abs_div, abs_of_pos (mul_pos hx0 (by linarith)), ← one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      cases isSin <;> simp [abs_cos_le_one, abs_sin_le_one]
    have hexp : exp (-c * √(log x)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
    calc |f x| * |Chebyshev.theta x - x|
        ≤ (x * log x)⁻¹ * (B * x * exp (-c * √(log x))) :=
          mul_le_mul hfx (hθ x hx) (abs_nonneg _) (by positivity)
      _ ≤ (x * log x)⁻¹ * (B * x * 1) := by gcongr
      _ = B / log x := by field_simp [hx0.ne']
      _ ≤ B := div_le_self hB.le hlogx1
  have herr_int : |∫ x in a..b, deriv f x * (Chebyshev.theta x - x)| ≤
      B * (|t| + 2) * exp (-c * √(log a)) * (log (log b) - log (log a)) := by
    have hInt_err : IntervalIntegrable (fun x => deriv f x * (Chebyshev.theta x - x)) volume a b := by
      simpa only [mul_sub] using hiθ.sub hiD
    have hcontM : ContinuousOn (fun x => B * (|t| + 2) * exp (-c * √(log a)) * (x * log x)⁻¹) (Set.uIcc a b) := by
      have hlog : ContinuousOn log (Set.uIcc a b) :=
        continuousOn_id.log (fun x hx =>
          (zero_lt_one.trans (ha1.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne')
      exact continuousOn_const.mul ((continuousOn_id.mul hlog).inv₀ fun x hx =>
        (mul_pos (zero_lt_one.trans (ha1.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
          (log_pos (ha1.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))).ne')
    have hpt : ∀ x ∈ Set.Icc a b, |deriv f x * (Chebyshev.theta x - x)| ≤
        B * (|t| + 2) * exp (-c * √(log a)) * (x * log x)⁻¹ := by
      intro x hx
      have hx1 : 1 < x := ha1.trans_le hx.1; have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlogx : 0 < log x := log_pos hx1
      have hexp_mono : exp (-c * √(log x)) ≤ exp (-c * √(log a)) :=
        exp_le_exp.mpr (by have := sqrt_le_sqrt (log_le_log ha0 hx.1); nlinarith)
      rw [abs_mul]
      calc |deriv f x| * |Chebyshev.theta x - x|
          ≤ ((|t| + 2) / (x ^ 2 * log x)) * (B * x * exp (-c * √(log x))) :=
            mul_le_mul (trigKern_deriv_bound isSin t (ha.trans hx.1)) (hθ x hx) (abs_nonneg _) (by positivity)
        _ ≤ ((|t| + 2) / (x ^ 2 * log x)) * (B * x * exp (-c * √(log a))) := by gcongr
        _ = B * (|t| + 2) * exp (-c * √(log a)) * (x * log x)⁻¹ := by field_simp [hx0.ne', hlogx.ne']
    have hmono := intervalIntegral.integral_mono_on hab hInt_err.abs hcontM.intervalIntegrable hpt
    rw [intervalIntegral.integral_const_mul, recWeight_integral_eq ha1 hab] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans hmono
  rw [hdiff]
  have h1 := abs_sub ((∫ x in a..b, f x) + f b * (Chebyshev.theta b - b) - f a * (Chebyshev.theta a - a))
    (∫ x in a..b, deriv f x * (Chebyshev.theta x - x))
  have h2 := abs_sub ((∫ x in a..b, f x) + f b * (Chebyshev.theta b - b)) (f a * (Chebyshev.theta a - a))
  have h3 := abs_add_le (∫ x in a..b, f x) (f b * (Chebyshev.theta b - b))
  linarith [trigKern_main_integral isSin ht ha1 hab, hend b ⟨hab, le_rfl⟩, hend a ⟨le_rfl, hab⟩]

/-- Unconditional derivation of `ClassicalPNTPrimeSumInput` from `ModFiveThetaInput`. -/
theorem classical_pnt_prime_sum_of_mod_five (hθ : ModFiveThetaInput) :
    ClassicalPNTPrimeSumInput := by
  obtain ⟨c, hc, B, hB, hE⟩ := theta_classical_error hθ
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hE
  refine ⟨4 * B + 6, by positivity, ?_⟩
  have ha_tend : Tendsto (fun X : ℝ => exp ((log X) ^ (1 / 2 : ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop)
  have hsmall_err : ∀ᶠ X : ℝ in atTop,
      B * (2 * log (log X) + 2) * exp (-c * (log X) ^ (1 / 4 : ℝ)) * log (log X) ≤ 1 := by
    have hlog4 : Tendsto (fun X : ℝ => (log X) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_log_atTop
    have h1 : Tendsto (fun u : ℝ => u ^ 2 * exp (-c * u)) atTop (nhds 0) := by
      have h0 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop hc)).const_mul (c ^ 2)⁻¹
      convert h0 using 1
      · ext u; dsimp [Function.comp_def]; rw [neg_mul]; field_simp [hc.ne']
      · simp
    have hdecay : Tendsto (fun u : ℝ => B * (2 * (4 * log u) + 2) * exp (-c * u) * (4 * log u))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul (B * 64))
      filter_upwards [eventually_ge_atTop (exp 1)] with u hu
      have hu1 : 1 ≤ u := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hu
      have hlu : 0 ≤ log u := log_nonneg hu1
      have hlu_le : log u ≤ u := log_le_self (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfac : (2 * (4 * log u) + 2) * (4 * log u) ≤ 64 * u ^ 2 := by nlinarith
      calc B * (2 * (4 * log u) + 2) * exp (-c * u) * (4 * log u)
          = B * ((2 * (4 * log u) + 2) * (4 * log u)) * exp (-c * u) := by ring
        _ ≤ B * (64 * u ^ 2) * exp (-c * u) := by gcongr
        _ = B * 64 * (u ^ 2 * exp (-(c * u))) := by rw [neg_mul]; ring
    filter_upwards [(hdecay.comp hlog4).eventually (Iio_mem_nhds zero_lt_one),
      eventually_gt_atTop (exp 1)] with X hX hXe
    have hlogX : 1 < log X := (lt_log_iff_exp_lt (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hXe))).mpr hXe
    have hlog_eq : 4 * log ((log X) ^ (1 / 4 : ℝ)) = log (log X) := by
      rw [log_rpow (by linarith)]; ring
    change B * (2 * (4 * log ((log X) ^ (1 / 4 : ℝ))) + 2) *
      exp (-c * (log X) ^ (1 / 4 : ℝ)) * (4 * log ((log X) ^ (1 / 4 : ℝ))) < 1 at hX
    rw [hlog_eq] at hX; exact hX.le
  filter_upwards [ha_tend.eventually_ge_atTop (max (exp 1) x₀), hsmall_err,
    eventually_ge_atTop (exp 16)] with X ha_big herr hX16 t ht_lo ht_hi
  let a := exp ((log X) ^ (1 / 2 : ℝ))
  let b := X / 2
  have ha_e : exp 1 ≤ a := (le_max_left _ _).trans ha_big
  have ha_x0 : x₀ ≤ a := (le_max_right _ _).trans ha_big
  have hXpos : 0 < X := (exp_pos _).trans_le hX16
  have hlogX16 : 16 ≤ log X := (le_log_iff_exp_le hXpos).mpr hX16
  have hlogX1 : 1 < log X := by linarith
  have hab : a ≤ b := by
    have hsq4 : 4 ≤ √(log X) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hlog2 : log 2 ≤ 2 := log_le_self (by norm_num)
    have hsub : log 2 ≤ log X - (log X) ^ (1 / 2 : ℝ) := by
      rw [← sqrt_eq_rpow]
      have hsq : √(log X) * √(log X) = log X := mul_self_sqrt (by linarith)
      nlinarith
    dsimp only [a, b]
    rw [← exp_log (div_pos hXpos (by norm_num : (0 : ℝ) < 2)), exp_le_exp,
      log_div hXpos.ne' (by norm_num)]
    linarith
  have ht_ne : t ≠ 0 := by
    intro h0; rw [h0, abs_zero] at ht_lo
    linarith [rpow_pos_of_pos (zero_lt_one.trans hlogX1) (-(1 / 2) : ℝ)]
  have hloga : log a = (log X) ^ (1 / 2 : ℝ) := log_exp _
  have hsqa : √(log a) = (log X) ^ (1 / 4 : ℝ) := by
    rw [hloga, sqrt_eq_rpow, ← rpow_mul (by linarith)]; norm_num
  have ht_loga : 2 / (|t| * log a) ≤ 2 := by
    have h1 : 1 ≤ |t| * log a := by
      rw [hloga]
      have hmul := mul_le_mul_of_nonneg_right ht_lo (rpow_nonneg (by linarith : 0 ≤ log X) (1 / 2 : ℝ))
      rw [← rpow_add (by linarith : 0 < log X)] at hmul
      simpa using hmul
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hloglog_le : log (log b) - log (log a) ≤ log (log X) := by
    have hba : log b ≤ log X := log_le_log (show 0 < b by dsimp only [b]; linarith)
      (show b ≤ X by dsimp only [b]; linarith)
    have hlb : log (log b) ≤ log (log X) :=
      log_le_log (log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (ha_e.trans hab))) hba
    have hla : 0 ≤ log (log a) := log_nonneg ((le_log_iff_exp_le (exp_pos _)).mpr ha_e)
    linarith
  have hband_eq : pntBand X = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p; simp only [pntBand, primesTo, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hpa⟩; exact ⟨⟨(Nat.floor_lt (exp_pos _).le).mpr hpa, hpb⟩, hp⟩
    · rintro ⟨⟨hpa, hpb⟩, hp⟩; exact ⟨⟨hpb, hp⟩, (Nat.floor_lt (exp_pos _).le).mp hpa⟩
  have hsplit_C : (∑ p ∈ pntBand X, archPhase t p / (p : ℂ)) =
      ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, cos (t * log (p : ℝ)) / (p : ℝ) : ℝ) : ℂ) +
      ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, sin (t * log (p : ℝ)) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [hband_eq, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    unfold archPhase
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_div, mul_div_right_comm]
    push_cast; rfl
  have hcos := trig_sum_bound false hc hB ha_e hab ht_ne (fun x hx => hx₀ x (ha_x0.trans hx.1))
  have hsin := trig_sum_bound true hc hB ha_e hab ht_ne (fun x hx => hx₀ x (ha_x0.trans hx.1))
  have herr_step : B * (|t| + 2) * exp (-c * √(log a)) * (log (log b) - log (log a)) ≤ 1 := by
    rw [hsqa]
    have hloglogX : 0 ≤ log (log X) := log_nonneg hlogX1.le
    have hlog_nonneg : 0 ≤ log (log b) - log (log a) :=
      sub_nonneg.mpr (log_le_log (log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ha_e))
        (log_le_log (exp_pos _) hab))
    have hmul_nonneg : 0 ≤ B * (2 * log (log X) + 2) * exp (-c * (log X) ^ (1 / 4 : ℝ)) := by
      positivity
    exact (show B * (|t| + 2) * exp (-c * (log X) ^ (1 / 4 : ℝ)) * (log (log b) - log (log a)) ≤
      B * (2 * log (log X) + 2) * exp (-c * (log X) ^ (1 / 4 : ℝ)) * log (log X) by gcongr).trans herr
  rw [hsplit_C]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Bool.false_eq_true, ↓reduceIte] at hcos hsin
  linarith

end
end AllScalesEPSElliott
