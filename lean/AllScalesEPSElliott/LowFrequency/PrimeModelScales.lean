import AllScalesEPSElliott.LowFrequency.PrimeModelLocalLimit
import AllScalesEPSElliott.HighFrequency.PrimeMassScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Real Set

private theorem exp_linear_le (x : ℝ) : x * exp (-x) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact (by linarith [Real.add_one_le_exp x])

/-- Uniform in the displacement, changing the square of the scale changes
the normalized Gaussian kernel by O(|a²-b²|/b³) when a ≥ b/2. -/
theorem llt_gaussian_scale_error {a b : ℝ} (hb : 0 < b) (hab : b/2 ≤ a) (m : ℤ) :
    |(1/(a*(2*sqrt π))*exp (-((m : ℝ)/a)^2/4)) -
      (1/(b*(2*sqrt π))*exp (-((m : ℝ)/b)^2/4))| ≤ 12*|a^2-b^2|/b^3 := by
  have ha : 0 < a := by linarith
  let q := (m : ℝ)^2 / 4
  let f (x : ℝ) := exp (-(q/x^2)) / x
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((2*(q/x^2)-1) * exp (-(q/x^2)) / x^2) x := by
    have hh := (hasDerivAt_const x q).div ((hasDerivAt_id x).pow 2) (by simpa using pow_ne_zero 2 hx.ne')
    have H := (hh.neg.exp).div (hasDerivAt_id x) hx.ne'
    convert H using 1
    · rfl
    · dsimp; field_simp; ring
  have hB (x : ℝ) (hx : x ∈ Ici (b/2)) : ‖deriv f x‖ ≤ 12 / b^2 := by
    have hx' : 0 < x := lt_of_lt_of_le (by positivity : 0 < b/2) hx
    let v := q / x^2
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have h₁ : |2*v-1| ≤ 2*v+1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₂ : exp (-v) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h₃ : (2*v+1)*exp (-v) ≤ 3 := by linarith only [h₂, exp_linear_le v]
    rw [(hd x hx').deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
      abs_of_nonneg (sq_nonneg x)]
    calc
      _ ≤ 3 / x^2 := by gcongr; exact (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans h₃
      _ ≤ _ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hx') (sq_pos_of_pos hb)]
        nlinarith only [mul_self_le_mul_self (show 0 ≤ b/2 by positivity) hx]
  have hl := (convex_Ici (b/2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hd x (lt_of_lt_of_le (by positivity : 0 < b/2) hx)).differentiableAt) hB
    (show b ∈ Ici (b/2) by change b/2 ≤ b; linarith) hab
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl
  have hdif : |a-b| ≤ |a^2-b^2|/b := by
    rw [le_div_iff₀ hb, show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul, abs_of_pos (show 0 < a+b by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have he (x : ℝ) : 1/(x*(2*sqrt π))*exp (-((m : ℝ)/x)^2/4) =
      (1/(2*sqrt π))*f x := by
    dsimp [q,f]
    have hh : -((m : ℝ)/x)^2/4 = -((m:ℝ)^2/4/x^2) := by ring
    rw [hh]; ring
  rw [he a, he b, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hπ : 1 ≤ 2*sqrt π := by nlinarith [Real.sq_sqrt pi_nonneg, Real.sqrt_nonneg π, pi_gt_three]
  calc
    _ ≤ |f a-f b| := mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr hπ)
    _ ≤ _ := hl
    _ ≤ 12 / b^2 * (|a^2-b^2|/b) := mul_le_mul_of_nonneg_left hdif (by positivity)
    _ = _ := by ring

/-- Primes strictly above the first cutoff and at most the second cutoff. -/
noncomputable def modelPrimeBand (w z : ℝ) : Finset ℕ := primesTo z \ primesTo w

/-- Upper prime cutoff in the low-frequency sieve. -/
noncomputable def lowPrimeCutoff (x U : ℝ) : ℝ := x ^ (U ^ (-(1/8) : ℝ))

private theorem mass_eventual (h : MertensInput) :
    ∃ M : ℝ, ∀ᶠ x : ℝ in atTop, |primeMass (primesTo x) - log (log x) - M| ≤ 1 := by
  obtain ⟨M, B, _, hB⟩ := h.estimate
  refine ⟨M, ?_⟩
  filter_upwards [hB, tendsto_log_atTop.eventually_ge_atTop (max B 1)] with x hx hy
  exact hx.trans ((div_le_one (by linarith [le_max_right B 1])).mpr ((le_max_left B 1).trans hy))

private theorem mass_lower_cutoff (w z : ℝ) (hwz : max w 3 ≤ z) :
    primeMass (goodModelPrimes (modelPrimeBand w z)) =
      primeMass (primesTo z) - primeMass (primesTo (max w 3)) := by
  have hset : goodModelPrimes (modelPrimeBand w z) = primesTo z \ primesTo (max w 3) := by
    ext p
    simp only [goodModelPrimes, modelPrimeBand, Finset.mem_filter, Finset.mem_sdiff, mem_primesTo]
    have hcast : 3 < p ↔ (3 : ℝ) < p := by exact_mod_cast Iff.rfl
    rw [hcast]
    simp only [le_max_iff]
    grind
  have hsub : primesTo (max w 3) ⊆ primesTo z := fun p hp ↦
    mem_primesTo.mpr ⟨(mem_primesTo.mp hp).1, (mem_primesTo.mp hp).2.trans hwz⟩
  rw [hset, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

/-- Uniform Mertens estimate for the prime mass that supplies the Gaussian
variance. The lower cutoff may stay bounded or grow as large as U. -/
theorem model_prime_mass_scale (hM : MertensInput) :
    ∀ᶠ U : ℝ in atTop, ∀ x : ℝ, 1 < x → |log (log x)-U| ≤ 2 →
      ∀ w : ℝ, w ≤ U →
        |primeMass (goodModelPrimes (modelPrimeBand w (lowPrimeCutoff x U)))-U| ≤ 8*sqrt U := by
  obtain ⟨M, hm⟩ := mass_eventual hM
  obtain ⟨N, hN⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop (max 64 N : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (|M|+4)] with U hU hMsize
  intro x hx hdist w hw
  have h64 : 64 ≤ U := (le_max_left _ _).trans hU
  have hN' : N ≤ U := (le_max_right _ _).trans hU
  have hU1 : 1 < U := by linarith
  have hs8 : 8 ≤ sqrt U := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact h64
  have hs := sq_sqrt (by linarith : 0 ≤ U)
  have hlog : log U ≤ 2*sqrt U := by
    have H := log_le_rpow_div (by linarith : 0 ≤ U) (by norm_num : (0 : ℝ) < 1/2)
    rw [← sqrt_eq_rpow] at H
    linarith
  let z := lowPrimeCutoff x U
  have hx' : 0 < x := by linarith
  have hpos : 0 < U ^ (-(1/8) : ℝ) := rpow_pos_of_pos (by linarith) _
  have hz1 : 1 < z := Real.one_lt_rpow hx hpos
  have hlogz : log (log z) = log (log x) - log U / 8 := by
    dsimp [z,lowPrimeCutoff]
    rw [log_rpow hx', log_mul hpos.ne' (log_pos hx).ne', log_rpow (by linarith : 0<U)]
    ring
  have hloglogU : log (log U) ≤ 2*sqrt U := (log_le_self (log_pos hU1).le).trans hlog
  have hUz : U ≤ z := by
    apply (log_le_log_iff (by linarith) (by linarith)).mp
    apply (log_le_log_iff (log_pos hU1) (log_pos hz1)).mp
    rw [hlogz]
    nlinarith only [hloglogU, hlog, (abs_le.mp hdist).1, hs,
      mul_nonneg (sub_nonneg.mpr hs8) (sqrt_nonneg U), hs8]
  have hwz : max w 3 ≤ z := (max_le hw (by linarith)).trans hUz
  have hl : primeMass (primesTo (max w 3)) ≤ primeMass (primesTo U) := by
    apply primeMass_mono
    intro p hp
    exact mem_primesTo.mpr ⟨(mem_primesTo.mp hp).1,
      (mem_primesTo.mp hp).2.trans (max_le hw (by linarith))⟩
  have hlo : 0 ≤ primeMass (primesTo (max w 3)) := Finset.sum_nonneg (by intros; positivity)
  have hz := hN z (hN'.trans hUz)
  have hmu := hN U hN'
  rw [hlogz] at hz
  change |_ - U| ≤ 8*sqrt U
  rw [mass_lower_cutoff w z hwz, abs_le]
  constructor <;> linarith only [(abs_le.mp hz).1, (abs_le.mp hz).2,
    (abs_le.mp hdist).1, (abs_le.mp hdist).2, (abs_le.mp hmu).2,
    hl, hlo, hloglogU, hlog, (log_pos hU1).le, hs8, hMsize, le_abs_self M]

private theorem dyadic_loglog : ∀ᶠ X : ℝ in atTop, ∀ x : ℝ,
    sqrt X / 2 ≤ x → x ≤ X → 1 < x ∧ |log (log x) - log (log X)| ≤ 2 := by
  filter_upwards [eventually_ge_atTop (256 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (8 : ℝ)] with X hX hlogX
  intro x hlow hhi
  have hs : 16 ≤ sqrt X := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hX
  have hx : 1 < x := by linarith
  have hX1 : 1 < X := by linarith
  have hl : log X / 4 ≤ log x := by
    have H := log_le_log (by positivity : 0 < sqrt X / 2) hlow
    rw [log_div (by positivity) (by norm_num), log_sqrt (by linarith)] at H
    linarith only [H, log_le_self (by norm_num : (0 : ℝ) ≤ 2), hlogX]
  have hl' := log_le_log (by linarith : 0 < log X / 4) hl
  rw [log_div (by linarith) (by norm_num)] at hl'
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  exact ⟨hx, abs_le.mpr ⟨by linarith only [hl',h4],
    by linarith only [log_le_log (log_pos hx) (log_le_log (by linarith) hhi)]⟩⟩

/-- Quantitative uniform LLT for the actual independent model of the
sieve, including p=2,3 whenever the lower cutoff permits them. -/
theorem independent_band_local_limit (hM : MertensInput) :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, sqrt X/2 ≤ x → x ≤ X →
      let U := log (log X)
      ∀ w : ℝ, w ≤ U → ∀ (mode : PrimeCountMode) (m : ℤ),
      let S := modelPrimeBand w (lowPrimeCutoff x U)
      |(primeModelSum mode (fun p : S ↦ (p : ℕ))).real {m} -
        exp (-((m : ℝ)^2)/(4*U)) / (2*sqrt (π*U))| ≤ C / U := by
  obtain ⟨K, hK, hmodel⟩ := prime_model_llt_all_primes
  refine ⟨8*K+96, by linarith, ?_⟩
  have hu := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [dyadic_loglog, hu.eventually (model_prime_mass_scale hM),
    (tendsto_sqrt_atTop.comp hu).eventually_ge_atTop 16] with X hdy hmass hlarge
  intro x hx hx' U w hw mode m S
  have hbp : ∀ p ∈ S, p.Prime := fun _ hp ↦ (mem_primesTo.mp (Finset.mem_sdiff.mp hp).1).1
  let V := primeMass (goodModelPrimes S)
  let b := sqrt U
  let a := sqrt V
  change 16 ≤ b at hlarge
  have hb : 0 < b := by linarith
  have hU : 0 < U := sqrt_pos.mp hb
  have hV0 : 0 ≤ V := Finset.sum_nonneg (by intros; positivity)
  have hb2 : b^2 = U := sq_sqrt hU.le
  have ha2 : a^2 = V := sq_sqrt hV0
  have Hdist := hdy x hx hx'
  have hdiff : |V-U| ≤ 8*b := hmass x Hdist.1 Hdist.2 w hw
  have hba : b/2 ≤ a := by
    change b/2 ≤ sqrt V
    apply (Real.le_sqrt (by positivity) hV0).mpr
    nlinarith only [(abs_le.mp hdiff).1, hb2, mul_nonneg hb.le (sub_nonneg.mpr hlarge)]
  have ha : 0 < a := lt_of_lt_of_le (by positivity : 0 < b/2) hba
  have hlocal := hmodel mode S hbp ha (show (∑ p ∈ goodModelPrimes S, (p : ℝ)⁻¹) = a^2 from ha2.symm) m
  have hpert := llt_gaussian_scale_error hb hba m
  rw [ha2, hb2] at hpert
  have hform : exp (-((m : ℝ)^2)/(4*U)) / (2*sqrt (π*U)) =
      1/(b*(2*sqrt π))*exp (-((m : ℝ)/b)^2/4) := by
    rw [sqrt_mul pi_nonneg, ← hb2]
    rw [sqrt_sq hb.le, show -((m : ℝ)^2)/(4*b^2) = -((m : ℝ)/b)^2/4 by ring]
    ring
  rw [hform]
  apply (abs_sub_le _ _ _).trans (add_le_add hlocal hpert) |>.trans
  have hka : K/a^3 ≤ 8*K/b^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow := pow_le_pow_left₀ (show 0 ≤ b/2 by positivity) hba 3
    nlinarith only [mul_le_mul_of_nonneg_left hpow hK]
  apply (add_le_add hka (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num))
    (by positivity))).trans
  rw [← hb2]
  field_simp [hb.ne']
  nlinarith only [mul_nonneg hK (show 0 ≤ b-1 by linarith)]

end AllScalesEPSElliott
