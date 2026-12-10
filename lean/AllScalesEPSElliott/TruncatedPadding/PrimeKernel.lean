import AllScalesEPSElliott.TruncatedPadding.AntiConcentration
import Mathlib.NumberTheory.AbelSummation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Topology

noncomputable section

private def coeff (n : ℕ) : ℝ := if n.Prime ∧ n%5 ≠ 1 then log n else 0

private theorem coeff_sum (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, coeff n = thetaModFive false x := by
  unfold thetaModFive primesTo
  rw [Finset.sum_filter]
  simp only [coeff, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp [Nat.mem_primesLE, and_assoc, and_comm, and_left_comm]

private theorem theta_envelope (h : ModFiveThetaInput) :
    ∃ D > (0:ℝ), ∀ᶠ x : ℝ in atTop,
      |thetaModFive false x - 3/4*x| ≤ D * x / log x := by
  obtain ⟨c, hc, K, hK, he⟩ := h.estimate
  refine ⟨2*K/c^2, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hl := Real.log_pos hx1
  have he2 := Real.pow_div_factorial_le_exp (c*√(log x)) (mul_nonneg hc.le (Real.sqrt_nonneg (log x))) 2
  norm_num [mul_pow, Real.sq_sqrt hl.le] at he2
  have hmul : exp (-(c*√(log x))) ≤ 2 / (c^2 * log x) := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he2
  have hp := hx false
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  refine hp.trans ?_
  calc
    K*x*exp (-c*√(log x)) = K*x*exp (-(c*√(log x))) := by rw [neg_mul]
    _ ≤ K*x*(2/(c^2*log x)) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

private def testWeight (t x : ℝ) := (1-cos (t*log x))/(x*log x)
private def dWeight (t x : ℝ) :=
  (t*sin (t*log x)*log x - (1-cos (t*log x))*(log x+1))/(x*log x)^2

private theorem test_deriv {t x : ℝ} (hx : 1 < x) :
    HasDerivAt (testWeight t) (dWeight t x) x := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hlog := Real.hasDerivAt_log hx0.ne'
  have hcos := (Real.hasDerivAt_cos (t*log x)).comp x (hlog.const_mul t)
  convert ((hasDerivAt_const x (1:ℝ)).sub hcos).div ((hasDerivAt_id x).mul hlog)
    (mul_pos hx0 hl).ne' using 1
  all_goals try rfl
  dsimp [dWeight]
  field_simp
  ring

private theorem deriv_bound {t x : ℝ} (ht : |t| ≤ 2) (hx : 1 ≤ log x) (hx0 : 0 < x) :
    |dWeight t x| ≤ 6 / (x^2 * log x) := by
  have hl := zero_lt_one.trans_le hx
  have hc : |1-cos (t*log x)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith only [Real.neg_one_le_cos (t*log x)]
  have hs : |t*sin (t*log x)*log x| ≤ 2*log x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul ht (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)) hl.le
  have hsc : |(1-cos (t*log x))*(log x+1)| ≤ 2*(log x+1) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hx] : 0 ≤ log x+1)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  unfold dWeight
  rw [abs_div, abs_of_nonneg (sq_nonneg (x*log x)), div_le_div_iff₀ (sq_pos_of_pos (mul_pos hx0 hl))
    (mul_pos (sq_pos_of_pos hx0) hl)]
  have hh := (abs_sub _ _).trans (add_le_add hs hsc)
  have hnum : |t*sin (t*log x)*log x - (1-cos (t*log x))*(log x+1)| ≤ 6*log x := by
    linarith only [hh,hx]
  calc
    _ ≤ (6*log x)*(x^2*log x) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

private theorem weight_bound {x : ℝ} (hx : 1 < x) (t : ℝ) :
    |testWeight t x| ≤ 2 / (x*log x) := by
  have hp := mul_pos (zero_lt_one.trans hx) (Real.log_pos hx)
  rw [testWeight, abs_div, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  exact div_le_div_of_nonneg_right (by linarith only [Real.neg_one_le_cos (t*log x)]) hp.le

private theorem prime_kernel_abel {a b t D : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    (ht : |t| ≤ 2) (hD : 0 ≤ D)
    (hE : ∀ x ∈ Set.Icc a b, |thetaModFive false x - 3/4*x| ≤ D*x/log x) :
    3/4 * paddingKernel (log a) (log b) t - 10*D ≤
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, testWeight t p * coeff p := by
  have hx1 {x : ℝ} (hx : a ≤ x) : 1 < x :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (ha.trans hx)
  have hxlog {x : ℝ} (hx : a ≤ x) : 1 ≤ log x :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans (hx1 hx))).mpr (ha.trans hx)
  have hnz (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (zero_lt_one.trans (hx1 hx.1)).ne'
  have hlnz (x : ℝ) (hx : x ∈ Set.Icc a b) : log x ≠ 0 := (Real.log_pos (hx1 hx.1)).ne'
  have hlc : ContinuousOn log (Set.Icc a b) := continuousOn_id.log hnz
  have hpc : ContinuousOn (fun x => t * log x) (Set.Icc a b) := continuousOn_const.mul hlc
  have hdc : ContinuousOn (dWeight t) (Set.Icc a b) := by
    unfold dWeight
    exact (((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hpc)).mul hlc).sub
      ((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hpc)).mul
        (hlc.add continuousOn_const))).div ((continuousOn_id.mul hlc).pow 2)
        (fun x hx => pow_ne_zero _ (mul_ne_zero (hnz x hx) (hlnz x hx)))
  have hdI : IntegrableOn (deriv (testWeight t)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    exact hdc.congr (fun x hx => (test_deriv (t:=t) (hx1 hx.1)).deriv)
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt (testWeight t) (deriv (testWeight t) x) x :=
    (test_deriv (t:=t) (hx1 (Set.uIcc_of_le hab ▸ hx).1)).differentiableAt.hasDerivAt
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdI
  have hθi : IntervalIntegrable (fun x => deriv (testWeight t) x * thetaModFive false x) volume a b := by
    simp_rw [← coeff_sum]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc coeff (zero_lt_one.trans (hx1 le_rfl)).le hdI)
  have hAbel := sum_mul_eq_sub_sub_integral_mul coeff (zero_lt_one.trans (hx1 le_rfl)).le
    hab (fun x hx => (test_deriv (t:=t) (hx1 hx.1)).differentiableAt) hdI
  simp_rw [coeff_sum] at hAbel
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  rw [hAbel]
  let E (x : ℝ) := thetaModFive false x - 3/4*x
  have hEnd (x : ℝ) (hx : x ∈ Set.Icc a b) : |testWeight t x * E x| ≤ 2*D := by
    have hx0 := zero_lt_one.trans (hx1 hx.1)
    have hl := hxlog hx.1
    have hl0 := zero_lt_one.trans_le hl
    rw [abs_mul]
    refine (mul_le_mul (weight_bound (hx1 hx.1) t) (hE x hx) (abs_nonneg _)
      (by positivity)).trans ?_
    rw [show 2 / (x*log x) * (D*x/log x) = (2*D)/(log x)^2 by field_simp]
    exact div_le_self (by positivity) (one_le_pow₀ hl)
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc a b) :
      deriv (testWeight t) x * E x ≤ 6*D * (x⁻¹/(log x)^2) := by
    have hx0 := zero_lt_one.trans (hx1 hx.1)
    have hl := hxlog hx.1
    have hl0 := zero_lt_one.trans_le hl
    refine (le_abs_self _).trans ?_
    rw [abs_mul, (test_deriv (t:=t) (hx1 hx.1)).deriv]
    refine (mul_le_mul (deriv_bound ht hl hx0) (hE x hx) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹ / (log x)^2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_id.inv₀ hnz).div (hlc.pow 2) (fun x hx => pow_ne_zero _ (hlnz x hx))
  have hxmul : IntervalIntegrable (fun x => deriv (testWeight t) x * x) volume a b :=
    hi.mul_continuousOn continuousOn_id
  have herr : (∫ x in a..b, deriv (testWeight t) x * thetaModFive false x) -
      (3/4) * (∫ x in a..b, deriv (testWeight t) x * x) ≤ 6*D := by
    rw [← intervalIntegral.integral_const_mul]
    have hlin : IntervalIntegrable (fun x => (3/4)*(deriv (testWeight t) x*x)) volume a b :=
      hxmul.const_mul _
    rw [← intervalIntegral.integral_sub hθi hlin]
    have hm := intervalIntegral.integral_mono_on hab (hθi.sub hlin)
      (hcont.intervalIntegrable.const_mul (6*D)) (fun x hx => by
        convert hpoint x hx using 1; dsimp [E]; ring)
    refine hm.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq (hx1 le_rfl) (hx1 hab)]
    have hh : (log a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hxlog le_rfl)
    have hz := inv_nonneg.mpr (Real.log_pos (hx1 hab)).le
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hh, hz] : (log a)⁻¹ - (log b)⁻¹ ≤ 1)
      (show 0 ≤ 6*D by positivity)]
  have hf := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hi intervalIntegrable_const
  simp only [mul_one, id_eq] at hf
  have hs : (∫ x in a..b, testWeight t x) = paddingKernel (log a) (log b) t := by
    have hr : ContinuousOn (fun y : ℝ => (1-cos (t*y))/y) (log '' Set.uIcc a b) := by
      apply ((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn).div
        continuousOn_id
      rintro _ ⟨x,hx,rfl⟩
      exact (Real.log_pos (hx1 (Set.uIcc_of_le hab ▸ hx).1)).ne'
    have hli : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.inv₀ (fun _ hx => (zero_lt_one.trans (hx1 hx.1)).ne')
    refine Eq.trans (intervalIntegral.integral_congr fun x hx => ?_)
      (intervalIntegral.integral_comp_mul_deriv' (fun x hx => Real.hasDerivAt_log
        (zero_lt_one.trans (hx1 (Set.uIcc_of_le hab ▸ hx).1)).ne') hli hr)
    dsimp [testWeight]
    ring
  rw [hs] at hf
  have hbnd := abs_le.mp (hEnd b ⟨hab, le_rfl⟩)
  have habnd := abs_le.mp (hEnd a ⟨le_rfl, hab⟩)
  dsimp [E] at hbnd habnd
  linarith only [hbnd.1, habnd.2, herr, hf]

private theorem padding_denominator (Q : Finset ℕ) (t : ℝ) (hQ : ∀ p ∈ Q, p.Prime) :
    (∑ p ∈ Q, (1-cos (t*log p))/(p:ℝ)) - 8 ≤
      ∑ p ∈ Q, (1-cos (t*log p))/((p:ℝ)+4) := by
  let v (n : ℕ) : ℝ := if n = 0 then 1 else (n:ℝ)⁻¹
  have hdiff (p : ℕ) : 0 ≤ v p - v (p+1) := by
    rcases p with _ | p
    · simp [v]
    · dsimp [v]
      simp only [Nat.cast_add_one]
      exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  have hsum : (∑ p ∈ Q, (v p - v (p+1))) ≤ 1 := by
    let N := Q.sup id + 1
    have hsub : Q ⊆ range N := fun p hp => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hdiff p)).trans ?_
    rw [Finset.sum_range_sub']
    simp [v]
  have hterm (p : ℕ) (hp : p ∈ Q) :
      (1-cos (t*log p))/(p:ℝ) - (1-cos (t*log p))/((p:ℝ)+4) ≤ 8 * (v p - v (p+1)) := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hQ p hp).pos
    simp only [v, (hQ p hp).ne_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add_one]
    have hcos := Real.neg_one_le_cos (t * log p)
    have hc : (1 - cos (t*log p)) * 4 ≤ 8 := by linarith only [hcos]
    calc
      _ = ((1-cos (t*log p))*4)/((p:ℝ)*(p+4)) := by field_simp; ring
      _ ≤ 8 / ((p:ℝ)*(p+1)) := div_le_div₀ (by norm_num) hc (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hp0.le)
      _ = _ := by field_simp; ring
  have he := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  linarith only [he, hsum]

private theorem cut_sum {L t : ℝ} {C l : ℕ} (hL : 0 ≤ L)
    (hl : ∀ p : ℕ, p.Prime → p ∣ l → (p:ℝ) ≤ L^C) :
    (∑ p ∈ Ioc ⌊L^C⌋₊ ⌊exp L⌋₊, testWeight t p * coeff p) =
      ∑ p ∈ paddingPrimes L C l, (1-cos (t*log p))/(p:ℝ) := by
  let S := (Finset.Ioc ⌊L^C⌋₊ ⌊exp L⌋₊).filter (fun p : ℕ => p.Prime ∧ p%5 ≠ 1)
  have hS : S = paddingPrimes L C l := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_Ioc, paddingPrimes, primesTo,
      Nat.mem_primesLE, Nat.floor_lt (pow_nonneg hL C)]
    constructor
    · rintro ⟨⟨hcut,hmax⟩,hp,h5⟩
      exact ⟨⟨hmax,hp⟩,hcut,h5,fun h => hcut.not_ge (hl p hp h)⟩
    · tauto
  rw [← hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime ∧ p%5 ≠ 1
  · have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.1.one_lt)
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    unfold coeff testWeight
    split_ifs
    field_simp
  · simp [coeff, hp]

/-- Uniform prime-to-integral estimate from the fixed-modulus theta estimate.
Prime divisors of l below the truncation remove no eligible prime. -/
theorem paddingPrimeKernel_bound (h : ModFiveThetaInput) (C : ℕ) (hC : C ≠ 0) :
    ∃ A > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ l : ℕ,
      (∀ p : ℕ, p.Prime → p ∣ l → (p:ℝ) ≤ L^C) →
      ∀ t ∈ Set.Icc (0:ℝ) 2, paddingCharacteristic (paddingPrimes L C l) t ≤
        A * exp (-(6/5) * paddingKernel (C * log L) L t) := by
  obtain ⟨D,hD,he⟩ := theta_envelope h
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp he
  have hlin := isLittleO_log_rpow_atTop (r:=1) (by norm_num) |>.bound
    (show (0:ℝ)<1/(C:ℝ) by positivity [Nat.pos_of_ne_zero hC])
  refine ⟨exp (16*D + 64/5), exp_pos _, ?_⟩
  filter_upwards [(tendsto_pow_atTop hC).eventually_ge_atTop (max x₀ (exp 1)),
    eventually_gt_atTop (1:ℝ), hlin] with L hthr hL hsmall
  have hL0 := zero_lt_one.trans hL
  have hc0 : 0 < (C:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC
  simp only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_pos hL).le, abs_of_pos hL0] at hsmall
  have hlog : C * log L ≤ L := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc0] at hsmall
    linarith only [hsmall]
  have hh : L^C ≤ exp L := by
    rw [← Real.log_le_iff_le_exp (pow_pos hL0 C), Real.log_pow]
    exact hlog
  intro l hl t ht
  have hp := prime_kernel_abel (t := t) ((le_max_right _ _).trans hthr) hh
    (by simpa only [abs_of_nonneg ht.1] using ht.2)
    hD.le (fun x hx => hx₀ x (((le_max_left _ _).trans hthr).trans hx.1))
  rw [Real.log_pow, Real.log_exp, cut_sum hL0.le hl] at hp
  let Q := paddingPrimes L C l
  have hq (p : ℕ) (hp : p ∈ Q) : p.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hden := padding_denominator Q t hq
  refine (paddingCharacteristic_exp Q t).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  change (3/4:ℝ)*paddingKernel _ _ _ - _ ≤ ∑ p ∈ Q, _ at hp
  linarith only [hp,hden]

/-- The actual truncated prime characteristic product has integral O(1/L), uniformly
over the admissible moduli. The implied constant is allowed to depend on fixed C. -/
theorem paddingCharacteristic_integral (h : ModFiveThetaInput) (C : ℕ) (hC : C ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ l : ℕ,
      (∀ p : ℕ, p.Prime → p ∣ l → (p:ℝ) ≤ L^C) →
      (∫ t in (-2:ℝ)..2, paddingCharacteristic (paddingPrimes L C l) t) ≤ K/L := by
  obtain ⟨A,hA,ha⟩ := paddingPrimeKernel_bound h C hC
  have hc : 0 < (C:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC
  have hlin := isLittleO_log_rpow_atTop (r:=1) (by norm_num) |>.bound
    (show (0:ℝ)<1/(C:ℝ) by positivity)
  refine ⟨2*(A*exp (18/5))*(5+2*(6*(C:ℝ))^(6/5:ℝ)), by positivity, ?_⟩
  filter_upwards [ha, eventually_gt_atTop (1:ℝ), hlin,
    Real.tendsto_log_atTop.eventually_ge_atTop (1/(C:ℝ))] with L he hL hsmall hbig
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_pos hL).le,
    abs_of_pos (zero_lt_one.trans hL)] at hsmall
  rw [one_div_mul_eq_div, le_div_iff₀ hc] at hsmall
  rw [div_le_iff₀ hc] at hbig
  intro l hl
  apply paddingIntegral_inverse (Nat.cast_nonneg C) hL.le (by linarith only [hbig])
    (by linarith only [hsmall]) hA.le
  · unfold paddingCharacteristic
    fun_prop
  · intro t
    simp [paddingCharacteristic, neg_mul]
  · exact he l hl

end
end AllScalesEPSElliott
