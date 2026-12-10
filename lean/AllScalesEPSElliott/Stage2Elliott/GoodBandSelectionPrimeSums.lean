import AllScalesEPSElliott.TruncatedPadding.PrimeBands
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Real Filter Finset MeasureTheory
open scoped Topology

noncomputable section

private def classCoeff (ones : Bool) (n : ℕ) : ℝ :=
  if n.Prime ∧ decide (n % 5 = 1) = ones then log n else 0

private def density (ones : Bool) : ℝ := if ones then 1/4 else 3/4

private theorem classCoeff_sum (ones : Bool) (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, classCoeff ones n = thetaModFive ones x := by
  unfold thetaModFive primesTo classCoeff
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp [Nat.mem_primesLE, and_left_comm,and_assoc,and_comm]

private theorem uniform_theta (h : ModFiveThetaInput) :
    ∀ᶠ x : ℝ in atTop, ∀ ones : Bool, |thetaModFive ones x - density ones*x| ≤ x/100 := by
  obtain ⟨c,hc,B,hB,hθ⟩ := h.estimate
  have ht := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (100*B/c)
  filter_upwards [hθ,ht,eventually_ge_atTop (1:ℝ)] with x hx hbig hx1 ones
  change 100*B/c ≤ √(log x) at hbig
  have hE : 100*B ≤ exp (c*√(log x)) := by
    have hb := (div_le_iff₀ hc).mp hbig
    linarith only [hb,Real.add_one_le_exp (c*√(log x))]
  refine (hx ones).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right hE (by linarith only [hx1] : 0 ≤ x)]

/-- Abel summation for a positive decreasing test. The endpoint cost involves the lower
endpoint alone, independently of the ratio b/a. -/
private theorem class_weight_comparison (ones : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hθ : ∀ x ∈ Set.Icc a b, |thetaModFive ones x-density ones*x| ≤ x/100)
    (hfd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hfi : IntegrableOn (deriv f) (Set.Icc a b))
    (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ deriv f x ≤ 0) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * classCoeff ones n) -
      density ones * (∫ x in a..b, f x)| ≤ ((∫ x in a..b, f x) + 2*a*f a)/100 := by
  let C := density ones
  let D := fun x => deriv f x * x
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi
  have hiD : IntervalIntegrable D volume a b := hi.mul_continuousOn continuousOn_id
  have hiθ : IntervalIntegrable (fun x => deriv f x * thetaModFive ones x) volume a b := by
    simp_rw [← classCoeff_sum]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc (classCoeff ones) ha hfi)
  have hsum := sum_mul_eq_sub_sub_integral_mul (classCoeff ones) ha hab hfd hfi
  simp_rw [classCoeff_sum] at hsum
  rw [← intervalIntegral.integral_of_le hab] at hsum
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := (hfd x (Set.uIcc_of_le hab ▸ hx)).hasDerivAt
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hi intervalIntegrable_const
  simp only [mul_one,id_eq] at hI
  have hlow := intervalIntegral.integral_mono_on hab ((hiD.const_mul (C+1/100))) hiθ
    (fun x hx => by
      change (C+1/100)*(deriv f x*x) ≤ deriv f x*thetaModFive ones x
      have hh := (abs_le.mp (hθ x hx)).2
      have := mul_le_mul_of_nonpos_left
        (show thetaModFive ones x ≤ (C+1/100)*x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  have hhigh := intervalIntegral.integral_mono_on hab hiθ ((hiD.const_mul (C-1/100)))
    (fun x hx => by
      change deriv f x*thetaModFive ones x ≤ (C-1/100)*(deriv f x*x)
      have hh := (abs_le.mp (hθ x hx)).1
      have := mul_le_mul_of_nonpos_left
        (show (C-1/100)*x ≤ thetaModFive ones x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  rw [intervalIntegral.integral_const_mul] at hlow hhigh
  have hend (x : ℝ) (hx : x ∈ Set.Icc a b) :
      -(f x*x/100) ≤ f x*(thetaModFive ones x-C*x) ∧
        f x*(thetaModFive ones x-C*x) ≤ f x*x/100 := by
    have hh := abs_le.mp (hθ x hx)
    exact ⟨by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.1 (hn x hx).1],
      by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.2 (hn x hx).1]⟩
  have hb := hend b ⟨hab,le_rfl⟩
  have ha' := hend a ⟨le_rfl,hab⟩
  change ∫ t in a..b, f t = f b*b-f a*a-∫ t in a..b, D t at hI
  rw [hsum,hI,abs_le]
  change _ ≤ _ - C*_ ∧ _ - C*_ ≤ _
  constructor <;> linarith only [ha'.1,ha'.2,hb.1,hb.2,hlow,hhigh]

private def recWeight (x : ℝ) := (x * log x)⁻¹

private theorem recWeight_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt recWeight (-(log x+1)/(x*log x)^2) x := by
  have hp := zero_lt_one.trans hx
  convert ((hasDerivAt_id x).mul (hasDerivAt_log hp.ne')).inv
    (mul_pos hp (log_pos hx)).ne' using 1
  · rfl
  · dsimp
    field_simp

private theorem recWeight_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, recWeight t) = log (log b) - log (log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (log x))
  · intro x hx
    have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have hh := (hasDerivAt_log (log_pos hx1).ne').comp x (hasDerivAt_log (zero_lt_one.trans hx1).ne')
    simpa [recWeight,mul_comm, Function.comp_def] using hh
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.mul (continuousOn_id.log (fun x hx =>
      (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne'))).inv₀
      fun x hx => by
        have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
        exact (mul_pos (zero_lt_one.trans hx1) (log_pos hx1)).ne'

/-- Modulo-five reciprocal prime mass on an interval open at the left endpoint. -/
def modFiveInterval (ones : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => n.Prime ∧ decide (n%5=1) = ones

theorem modFive_interval_reciprocal (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |primeMass (modFiveInterval ones a b) -
        (if ones then 1/4 else 3/4)*(log (log b)-log (log a))| ≤
      ((log (log b)-log (log a))+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (exp 1)] with a hax ha b hab ones
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ha
  have hx1 {x : ℝ} (hx : x ∈ Set.Icc a b) := ha1.trans_le hx.1
  have hc : ContinuousOn (deriv recWeight) (Set.Icc a b) := by
    have hl : ContinuousOn log (Set.Icc a b) :=
      continuousOn_id.log (fun x hx => (zero_lt_one.trans (hx1 hx)).ne')
    apply ContinuousOn.congr (f := fun x => -(log x + 1)/(x*log x)^2) _ (fun x hx => (recWeight_deriv (hx1 hx)).deriv)
    exact (hl.add continuousOn_const).neg.div ((continuousOn_id.mul hl).pow 2)
      fun x hx => pow_ne_zero 2 (mul_pos (zero_lt_one.trans (hx1 hx)) (log_pos (hx1 hx))).ne'
  have hh := class_weight_comparison ones (zero_lt_one.trans ha1).le hab recWeight
    (fun x hx => hx₀ x (hax.trans hx.1) ones)
    (fun x hx => (recWeight_deriv (hx1 hx)).differentiableAt) hc.integrableOn_Icc
    (fun x hx => by
      rw [(recWeight_deriv (hx1 hx)).deriv]
      have := (log_pos (hx1 hx)).le
      constructor
      · exact inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans (hx1 hx)).le this)
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (sq_nonneg _))
  have hsum : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, recWeight n * classCoeff ones n) =
      primeMass (modFiveInterval ones a b) := by
    rw [primeMass,modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hh : n.Prime ∧ decide (n%5=1) = ones
    · have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hh.1.one_lt)
      simp [classCoeff,hh,recWeight]
      field_simp
    · simp [classCoeff,hh]
  rw [hsum,recWeight_integral ha1 hab] at hh
  refine hh.trans ?_
  have hla : 1 ≤ log a := (le_log_iff_exp_le (zero_lt_one.trans ha1)).mpr ha
  have ha0 := zero_lt_one.trans ha1
  have hal : a * recWeight a = (log a)⁻¹ := by unfold recWeight; field_simp
  linarith only [show 2*a*recWeight a ≤ 2 by
    rw [mul_assoc,hal]; linarith only [inv_le_one_of_one_le₀ hla]]

theorem modFive_interval_log_weight (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |(∑ p ∈ modFiveInterval ones a b, log p / p) -
        (if ones then 1/4 else 3/4)*(log b-log a)| ≤ ((log b-log a)+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop (0:ℝ)] with a hax ha b hab ones
  have hp {x : ℝ} (hx : x ∈ Set.Icc a b) := ha.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt (fun t : ℝ => t⁻¹) (-(x^2)⁻¹) x := by
    convert (hasDerivAt_id x).inv (hp hx).ne' using 1
    · rfl
    · simp [div_eq_mul_inv]
  have H : ContinuousOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) :=
    (((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hp hx).ne')).neg).congr
      (fun x hx => (hd x hx).deriv)
  have hh := class_weight_comparison ones ha.le hab (fun t : ℝ => t⁻¹)
    (fun x hx => hx₀ x (hax.trans hx.1) ones) (fun x hx => (hd x hx).differentiableAt)
    H.integrableOn_Icc (fun x hx => ⟨inv_nonneg.mpr (hp hx).le,
      (hd x hx).deriv ▸ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))⟩)
  rw [integral_inv_of_pos ha (ha.trans_le hab), log_div (ha.trans_le hab).ne' ha.ne'] at hh
  have heq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹ * classCoeff ones n) =
      ∑ p ∈ modFiveInterval ones a b, log p / p := by
    rw [modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime ∧ decide (n%5=1) = ones <;> simp [classCoeff,h,div_eq_mul_inv,mul_comm]
  simpa [heq, density, mul_assoc,ha.ne'] using hh

end
end AllScalesEPSElliott
