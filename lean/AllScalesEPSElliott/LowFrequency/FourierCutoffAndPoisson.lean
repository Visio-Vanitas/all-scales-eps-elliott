import AllScalesEPSElliott.Defs
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open MeasureTheory Complex
open scoped SchwartzMap FourierTransform

namespace AllScalesEPSElliott

/-- The Fourier transform with angular frequency and negative exponential. -/
noncomputable def angularFourier (η : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, η t * Complex.exp (↑(-(u * t)) * I)

private theorem integral_dilate (η : ℝ → ℂ) (s : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (∫ a : ℝ, η (R * a) * Complex.exp (↑(-(s * a)) * I)) =
      (↑|R⁻¹| : ℂ) * angularFourier η (s / R) := by
  have h (a : ℝ) : s / R * (R * a) = s * a := by field_simp
  simpa only [angularFourier, h, Complex.real_smul, smul_eq_mul] using
    (Measure.integral_comp_mul_left
      (fun t : ℝ => η t * Complex.exp (↑(-(s / R * t)) * I)) R)

/-- Dilation of an even cutoff gives the reciprocal Jacobian in Fourier inversion. -/
theorem fourier_cutoff_integral (η : ℝ → ℂ) (heven : Function.Even η)
    {R : ℝ} (hR : 0 < R) (m : ℤ) :
    (∫ a : ℝ, η (R * a) * Complex.exp (↑(2 * Real.pi * m * a) * I)) =
      (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R) := by
  have h := integral_dilate η (-(2 * Real.pi * m)) (R := -R) (neg_ne_zero.mpr hR.ne')
  change ∀ t, η (-t) = η t at heven
  simpa only [neg_mul, heven, neg_neg, neg_div_neg_eq, inv_neg, abs_neg,
    abs_of_pos (inv_pos.mpr hR), Complex.ofReal_inv, one_div] using h

/-- Poisson summation for a smooth cutoff supported on the interval of radius two. -/
theorem fourier_cutoff_poisson (η : 𝓢(ℝ, ℂ)) (hzero : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) {R : ℝ} (hR : 2 < R) :
    (∑' m : ℤ, (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R)) = 1 := by
  have hpos : 0 < R := lt_trans zero_lt_two hR
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 R hpos.ne')
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e η
  have hf (t : ℝ) : f t = η (R * t) := by
    change η (t * R) = η (R * t)
    rw [mul_comm]
  have hF (m : ℤ) : (𝓕 f) (m : ℝ) =
      (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    convert integral_dilate η (2 * Real.pi * m) hpos.ne' using 1
    · apply integral_congr_ae
      filter_upwards with t
      rw [hf, smul_eq_mul, mul_comm]
      congr 3
      push_cast
      ring
    · rw [abs_of_pos (inv_pos.mpr hpos), Complex.ofReal_inv, one_div]
  have hsum := f.tsum_eq_tsum_fourier 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hF, hf] at hsum
  rw [← hsum, tsum_eq_single 0]
  · simpa using hzero
  · intro n hn
    apply hsupp
    rw [abs_mul, abs_of_pos hpos]
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
    exact hR.trans_le (le_mul_of_one_le_right hpos.le hn')

/-- A perturbation of size at most one keeps the full polynomial decay of
the derivative in a mean-value estimate for a Schwartz function. -/
theorem schwartz_shift_bound (F : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |h| ≤ 1 →
      ‖F (x + h) - F x‖ ≤ C / (1 + |x|) ^ k * |h| := by
  let D := SchwartzMap.derivCLM ℝ ℂ F
  let B := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) D
  have hB (z : ℝ) : (1 + |z|) ^ k * ‖deriv F z‖ ≤ B := by
    simpa [B, D, Real.norm_eq_abs, SchwartzMap.derivCLM_apply] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl D z
  have hB0 : 0 ≤ B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hB 0)
  refine ⟨2 ^ k * B, by positivity, fun x h hh ↦ ?_⟩
  have bound (z : ℝ) (hz : z ∈ Metric.closedBall x 1) :
      ‖deriv F z‖ ≤ 2 ^ k * B / (1 + |x|) ^ k := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hz
    have htri := abs_sub_le x z 0
    rw [sub_zero, sub_zero, abs_sub_comm x z] at htri
    have hx : 1 + |x| ≤ 2 * (1 + |z|) := by linarith [abs_nonneg z]
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc
      _ ≤ (2 * (1 + |z|)) ^ k * ‖deriv F z‖ := by gcongr
      _ = 2 ^ k * ((1 + |z|) ^ k * ‖deriv F z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact hB z
  have hM := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (F.hasDerivAt z).differentiableAt) bound
    (Metric.mem_closedBall_self zero_le_one)
    (show x + h ∈ Metric.closedBall x 1 by simpa [Metric.mem_closedBall, Real.dist_eq] using hh)
  simpa [Real.norm_eq_abs] using hM

private theorem angular_schwartz (η : 𝓢(ℝ, ℂ)) :
    ∃ F : 𝓢(ℝ, ℂ), ∀ t : ℝ, F t = angularFourier η t := by
  let c := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 η), fun t ↦ ?_⟩
  change (𝓕 η) (t * c) = angularFourier η t
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, angularFourier]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm]
  congr 3
  dsimp [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem rough_factorization (z n : ℕ) (hn : n ≠ 0) :
    (roughPart z n).factorization = n.factorization.filter (z < ·) := by
  let g := n.factorization.filter (z < ·)
  have h₁ : smoothPart z n = (n.factorization.filter (· ≤ z)).prod (· ^ ·) := by
    rw [Finsupp.prod_filter_index]; rfl
  have hm : smoothPart z n * g.prod (· ^ ·) = n := by
    rw [h₁]
    simpa only [g, ← not_le, Finsupp.prod_filter_mul_prod_filter_not] using
      (Nat.prod_factorization_pow_eq_self hn)
  have hp : 0 < smoothPart z n := by
    by_contra! h
    have h' : smoothPart z n = 0 := by omega
    simp [h'] at hm
    exact hn hm.symm
  have hr : roughPart z n = g.prod (· ^ ·) := by
    unfold roughPart
    calc
      _ = (smoothPart z n * g.prod (· ^ ·)) / smoothPart z n := congrArg (· / smoothPart z n) hm.symm
      _ = _ := Nat.mul_div_cancel_left _ hp
  rw [hr, Nat.factorization_prod_pow_eq_self]
  intro p h
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1

/-- Number of prime factors with multiplicity in the interval (w,z]. -/
def bigOmegaBand (w z n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p ↦ w < p ∧ p ≤ z), n.factorization p

private theorem above_eq_sum (z n : ℕ) (hn : n ≠ 0) :
    bigOmegaAbove z n = ∑ p ∈ n.primeFactors.filter (z < ·), n.factorization p := by
  rw [bigOmegaAbove, bigOmega, ArithmeticFunction.cardFactors_eq_sum_factorization,
    rough_factorization z n hn, Finsupp.sum_filter_index]
  rfl

theorem bigOmegaAbove_band_add {w z n : ℕ} (hwz : w ≤ z) (hn : n ≠ 0) :
    bigOmegaAbove w n = bigOmegaBand w z n + bigOmegaAbove z n := by
  rw [above_eq_sum w n hn, above_eq_sum z n hn, bigOmegaBand]
  have h := Finset.sum_filter_add_sum_filter_not (n.primeFactors.filter (w < ·))
    (· ≤ z) n.factorization
  simpa only [Finset.filter_filter, not_le, and_iff_right_of_imp (fun h ↦ lt_of_le_of_lt hwz h)]
    using h.symm

/-- Each prime counted in the upper tail contributes at least log z to log n. -/
theorem bigOmegaAbove_log_bound {z n : ℕ} (hz : 1 < z) (hn : n ≠ 0) :
    (bigOmegaAbove z n : ℝ) ≤ Real.log n / Real.log z := by
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hz))]
  have hzpow : z ^ bigOmegaAbove z n ≤ n := by
    rw [above_eq_sum z n hn, ← Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ n.primeFactors.filter (z < ·), p ^ n.factorization p :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.le _
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset ..)
        (fun _ _ ↦ Nat.zero_le _) (fun p hp _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hlog := Real.log_le_log (by positivity : 0 < (z : ℝ) ^ bigOmegaAbove z n)
    (by exact_mod_cast hzpow : (z : ℝ) ^ bigOmegaAbove z n ≤ n)
  rwa [Real.log_pow] at hlog

/-- Pointwise Schwartz error when the phase difference at consecutive integers
retains only primes between the cutoffs. The estimate is uniform in the target m. -/
theorem fourier_cutoff_band_error (η : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w z n : ℕ}, w ≤ z → 1 < z → 0 < n →
      ∀ {R : ℝ}, 0 < R → ∀ m : ℤ,
      let s := 2 * Real.pi / R
      let band := s * ((bigOmegaBand w z (n + 1) : ℝ) - bigOmegaBand w z n - m)
      let full := s * ((bigOmegaAbove w (n + 1) : ℝ) - bigOmegaAbove w n - m)
      let E := s * (Real.log (n + 1) / Real.log z)
      E ≤ 1 → ‖angularFourier η full - angularFourier η band‖ ≤ C / (1 + |band|) ^ k * E := by
  obtain ⟨F, hF⟩ := angular_schwartz η
  obtain ⟨C, hC, hshift⟩ := schwartz_shift_bound F k
  refine ⟨C, hC, ?_⟩
  intro w z n hwz hz hn R hR m s band full E hE
  let d := (bigOmegaAbove z (n + 1) : ℝ) - bigOmegaAbove z n
  have hpos : 0 ≤ s := by dsimp [s]; positivity
  have hfull : full = band + s * d := by
    dsimp [full, band, d]
    rw [bigOmegaAbove_band_add hwz (Nat.succ_ne_zero n), bigOmegaAbove_band_add hwz hn.ne']
    push_cast
    ring
  have ht : |d| ≤ Real.log (n + 1) / Real.log z := by
    have h₀ := bigOmegaAbove_log_bound hz hn.ne'
    have h₁ := bigOmegaAbove_log_bound hz (Nat.succ_ne_zero n)
    push_cast at h₁
    have hmono : Real.log n / Real.log z ≤ Real.log (n + 1) / Real.log z :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hn) (by linarith))
        (Real.log_pos (by exact_mod_cast hz)).le
    have h₀' := h₀.trans hmono
    rw [abs_le]
    dsimp [d]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z n),
      Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z (n+1))]
  have hd : |s * d| ≤ E := by rw [abs_mul, abs_of_nonneg hpos]; exact mul_le_mul_of_nonneg_left ht hpos
  rw [hfull, ← hF, ← hF]
  exact (hshift band (s * d) (hd.trans hE)).trans (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Continuous Gaussian kernel in the lattice local limit formula. -/
theorem llt_gaussian_integral (y : ℝ) :
    (∫ x : ℝ, Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * x ^ 2 -
      2 * Real.pi * I * y * x)) =
      ↑(1 / (2 * Real.sqrt Real.pi)) * Complex.exp (-(y : ℂ) ^ 2 / 4) := by
  let b : ℝ := 4 * Real.pi ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hroot : Real.sqrt (Real.pi / b) = 1 / (2 * Real.sqrt Real.pi) := by
    have hb' : Real.pi / b = (4 * Real.pi)⁻¹ := by
      dsimp [b]
      field_simp [Real.pi_ne_zero]
    rw [hb', Real.sqrt_inv, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [one_div]
  have hcoef : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
      ↑(1 / (2 * Real.sqrt Real.pi)) := by
    rw [← hroot, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_div]
    norm_num
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by exact hb) (-2 * Real.pi * y)
  rw [hcoef] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.exp_add]
    congr 1
    dsimp [b]
    push_cast
    ring
  · congr 2
    dsimp [b]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring

end AllScalesEPSElliott
