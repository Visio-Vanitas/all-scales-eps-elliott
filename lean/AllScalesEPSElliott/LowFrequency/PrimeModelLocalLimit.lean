import AllScalesEPSElliott.LowFrequency.LocalLimitTheorem
import AllScalesEPSElliott.LowFrequency.JumpEstimates
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Real Set

/-- Law on the integer lattice of the sum of the independent prime jumps. -/
noncomputable def primeModelSum {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) : Measure ℤ :=
  (independentJumpLaw mode p).map (fun ω : ι → ℤ ↦ ∑ i, ω i)

private theorem sum_probability {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) : IsProbabilityMeasure (primeModelSum mode p) := by
  let probs (i : ι) : IsProbabilityMeasure (jumpLaw mode (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [one_div]; exact inv_anti₀ (by norm_num) h)
  unfold primeModelSum independentJumpLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem sum_char {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (t : ℝ) :
    charFun ((primeModelSum mode p).map ((↑) : ℤ → ℝ)) t =
      ((∏ i, jumpFactor mode (p i : ℝ)⁻¹ t : ℝ) : ℂ) := by
  rw [primeModelSum, Measure.map_map (measurable_of_countable _) (by fun_prop)]
  simp only [Function.comp_def, Int.cast_sum, prime_jump_char_product mode p hp, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply jump_char_eq_factor mode (by positivity)
  have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  rw [one_div]; exact inv_anti₀ (by norm_num) h

private noncomputable def momentEnvelope (x : ℝ) : ℝ :=
  exp (-8*x^2) * (20 * (2*π*x)^2 + 6 * (2*π*x)^4)

private theorem envelope_integrable : Integrable momentEnvelope := by
  have H (k : ℕ) : Integrable (fun x : ℝ ↦ x^k * exp (-8*x^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (b := 8) (by norm_num) (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  convert ((H 2).const_mul (20*(2*π)^2)).add ((H 4).const_mul (6*(2*π)^4)) using 1
  ext a
  dsimp [momentEnvelope]
  ring

private theorem window_error {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (h4 : ∀ i, 4 ≤ p i)
    {s : ℝ} (hs : 0 < s) (hV : ∑ i, (p i : ℝ)⁻¹ = s^2) (a : ℝ) :
    ‖latticeWindow (primeModelSum mode p) a - lltGaussian s a‖ ≤
      ((1 + ∑ i, ((p i : ℝ)⁻¹)^2) / s^2) * momentEnvelope (s*a) := by
  let t := 2*π*a
  let V := s^2
  let W := ∑ i, ((p i : ℝ)⁻¹)^2
  let c := 2/π^2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; nlinarith [pi_gt_three]
  have hd (i : ι) : (p i : ℝ)⁻¹ ≤ 1/4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h4 i)
  have hG : lltGaussian s a = ((exp (-t^2*V) : ℝ) : ℂ) := by
    dsimp [lltGaussian,t,V]; congr 2; ring
  have hdom : exp (-t^2*V) ≤ exp (-c*t^2*V) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (sq_nonneg t) (sq_nonneg s))]
  have hbound : ‖latticeWindow (primeModelSum mode p) a - lltGaussian s a‖ ≤
      exp (-c*t^2*V) * ((18*W+2)*t^2 + 6*t^4*V) := by
    rw [hG]
    by_cases hmem : a ∈ Ioc (-(1/2) : ℝ) (1/2)
    · rw [latticeWindow, indicator_of_mem hmem, sum_char mode p hp, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      change |(∏ i, jumpFactor mode (p i : ℝ)⁻¹ t) - exp (-t^2*V)| ≤ _
      by_cases ht : |t| ≤ 1
      · have H := jump_product_gaussian_error Finset.univ mode (fun i ↦ (p i : ℝ)⁻¹)
          (fun _ _ ↦ by positivity) (fun i _ ↦ hd i) ht
        rw [hV] at H
        apply H.trans
        dsimp only [W,c,V]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        nlinarith only [sq_nonneg t]
      · have htπ : |t| ≤ π := by
          apply abs_le.mpr
          dsimp [t]; constructor <;> nlinarith [mul_lt_mul_of_pos_left hmem.1 pi_pos,
            mul_le_mul_of_nonneg_left hmem.2 pi_nonneg]
        have H := jump_product_decay Finset.univ mode (fun i ↦ (p i : ℝ)⁻¹)
          (fun _ _ ↦ by positivity) (fun i _ ↦ hd i) htπ
        rw [hV] at H
        have htw : 1 ≤ t^2 := by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge ht) 2
        apply (abs_sub _ _).trans
        rw [abs_of_pos (exp_pos _)]
        apply (add_le_add H hdom).trans
        have hpol : 2 ≤ (18*W+2)*t^2+6*t^4*V := by
          nlinarith only [htw, mul_nonneg hW (sq_nonneg t), mul_nonneg (show 0 ≤ t^4 by positivity) (sq_nonneg s)]
        nlinarith only [mul_le_mul_of_nonneg_left hpol (exp_pos (-c*t^2*V)).le]
    · rw [latticeWindow, indicator_of_notMem hmem, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have htπ : 1 ≤ |t| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
        rcases hmem with ha | ha
        · exact (le_abs.mpr (Or.inr (by dsimp [t]; nlinarith [pi_gt_three, mul_le_mul_of_nonneg_left ha pi_nonneg])))
        · exact (le_abs.mpr (Or.inl (by dsimp [t]; nlinarith [pi_gt_three, mul_lt_mul_of_pos_left ha pi_pos])))
      have htw : 1 ≤ t^2 := by simpa using pow_le_pow_left₀ zero_le_one htπ 2
      apply hdom.trans
      apply le_mul_of_one_le_right (exp_pos _).le
      nlinarith only [htw, mul_nonneg hW (sq_nonneg t), mul_nonneg (show 0 ≤ t^4 by positivity) (sq_nonneg s)]
  apply hbound.trans
  have he : -c*t^2*V = -8*(s*a)^2 := by dsimp [c,t,V]; field_simp [pi_ne_zero]; ring
  rw [he, momentEnvelope]
  dsimp only [V]
  change exp _ * _ ≤ ((1+W)/s^2) * _
  rw [mul_left_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hterm : (1+W)/s^2 * (20*(2*π*(s*a))^2 + 6*(2*π*(s*a))^4) =
      (1+W)*(20*t^2+6*t^4*s^2) := by
    dsimp [t]; field_simp [hs.ne']
  rw [hterm]
  nlinarith only [mul_nonneg hW (sq_nonneg t), sq_nonneg t,
    mul_nonneg hW (mul_nonneg (show 0 ≤ t^4 by positivity) (sq_nonneg s))]

/-- Quantitative independent-prime LLT. For distinct primes the sum of squared
reciprocals stays bounded. The absolute error is then O(V^(-3/2)), uniformly
in the lattice point, where V is their total reciprocal mass. -/
theorem prime_model_uniform_llt : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] (mode : PrimeCountMode) (p : ι → ℕ),
    (∀ i, (p i).Prime) → (∀ i, 4 ≤ p i) → ∀ {s : ℝ}, 0 < s →
    (∑ i, (p i : ℝ)⁻¹) = s^2 → ∀ m : ℤ,
      |(primeModelSum mode p).real {m} -
        1/(s*(2*sqrt π))*exp (-((m : ℝ)/s)^2/4)| ≤ K*(1+∑ i, ((p i : ℝ)⁻¹)^2)/s^3 := by
  let K := ∫ u, momentEnvelope u
  refine ⟨K, integral_nonneg (fun u ↦ by dsimp [momentEnvelope]; positivity), ?_⟩
  intro ι _ mode p hp h4 s hs hV m
  have := sum_probability mode p hp
  apply (lattice_uniform_gaussian_error (primeModelSum mode p) hs m).trans
  let b := (1 + ∑ i, ((p i : ℝ)⁻¹)^2) / s^2
  have H := envelope_integrable.comp_mul_left' hs.ne'
  calc
    _ ≤ ∫ a : ℝ, b * momentEnvelope (s*a) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (H.const_mul b) (Filter.Eventually.of_forall (window_error mode p hp h4 hs hV))
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
      dsimp [b,K]; ring

/-- Absolute bound for the sum of squared reciprocal primes in any finite set. -/
noncomputable def primeSquareConstant : ℝ := ∑' n : ℕ, ((n : ℝ)⁻¹)^2

private theorem square_sum_le (S : Finset ℕ) :
    ∑ p ∈ S, ((p : ℝ)⁻¹)^2 ≤ primeSquareConstant := by
  have H : Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹)^2) := by
    simpa only [inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  exact H.sum_le_tsum _ (by intros; positivity)

def goodModelPrimes (S : Finset ℕ) : Finset ℕ := S.filter (3 < ·)

private theorem omitted_mass_le (S : Finset ℕ) : ∑ p ∈ S.filter (¬ 3 < ·), (p : ℝ)⁻¹ ≤ 4 := by
  have hsub : S.filter (¬ 3 < ·) ⊆ Finset.range 4 := by
    intro p hp; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hp).2; omega
  calc
    _ ≤ ∑ p ∈ Finset.range 4, (p : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ 4 := by norm_num [Finset.sum_range_succ]

private theorem window_small_primes (mode : PrimeCountMode) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) {s : ℝ} (hs : 0 < s)
    (hV : ∑ p ∈ goodModelPrimes S, (p : ℝ)⁻¹ = s^2) (a : ℝ) :
    ‖latticeWindow (primeModelSum mode (fun p : S ↦ (p : ℕ))) a -
       latticeWindow (primeModelSum mode (fun p : goodModelPrimes S ↦ (p : ℕ))) a‖ ≤
      (2/s^2)*momentEnvelope (s*a) := by
  let t := 2*π*a
  let G := goodModelPrimes S
  let B := S.filter (¬ 3 < ·)
  have hgp (p : G) := hp p (Finset.mem_filter.mp p.property).1
  have hρ (p : ℕ) (hp' : p.Prime) : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp'.two_le)
  by_cases ha : a ∈ Ioc (-(1/2) : ℝ) (1/2)
  · rw [latticeWindow, latticeWindow, indicator_of_mem ha, indicator_of_mem ha,
      sum_char mode (fun p : S ↦ (p : ℕ)) (fun p ↦ hp p p.property), sum_char mode (fun p : G ↦ (p : ℕ)) hgp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Finset.prod_coe_sort S (fun p : ℕ ↦ jumpFactor mode (p : ℝ)⁻¹ t),
      Finset.prod_coe_sort G (fun p : ℕ ↦ jumpFactor mode (p : ℝ)⁻¹ t)]
    let f := fun p : ℕ ↦ jumpFactor mode (p : ℝ)⁻¹ t
    change |(∏ p ∈ S, f p) - ∏ p ∈ G, f p| ≤ _
    have hprod : (∏ p ∈ S, f p) = (∏ p ∈ G, f p) * ∏ p ∈ B, f p :=
      (Finset.prod_filter_mul_prod_filter_not S (3 < ·) f).symm
    rw [hprod, ← mul_sub_one, abs_mul]
    have hb := jump_product_near_one B mode (fun p ↦ (p : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      (fun p hpb ↦ hρ p (hp p (Finset.mem_filter.mp hpb).1)) t
    have htπ : |t| ≤ π := by
      apply abs_le.mpr
      dsimp [t]; constructor <;> nlinarith [mul_lt_mul_of_pos_left ha.1 pi_pos,
        mul_le_mul_of_nonneg_left ha.2 pi_nonneg]
    have hg := jump_product_decay G mode (fun p ↦ (p : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      (fun p hpg ↦ by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Finset.mem_filter.mp hpg).2)) htπ
    change ∑ p ∈ G, (p : ℝ)⁻¹ = s^2 at hV
    rw [hV] at hg
    have he : -(2/π^2)*t^2*s^2 = -8*(s*a)^2 := by dsimp [t]; field_simp [pi_ne_zero]; ring
    rw [he] at hg
    apply (mul_le_mul hg (hb.trans (mul_le_mul_of_nonneg_left (omitted_mass_le S) (by positivity)))
      (abs_nonneg _) (exp_pos _).le).trans
    conv_rhs => rw [momentEnvelope, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hscale : 2/s^2 * (20*(2*π*(s*a))^2 + 6*(2*π*(s*a))^4) = 40*t^2 + 12*t^4*s^2 := by
      dsimp [t]; field_simp [hs.ne']; ring
    rw [hscale]
    nlinarith only [sq_nonneg t, mul_nonneg (show 0 ≤ t^4 by positivity) (sq_nonneg s)]
  · simp only [latticeWindow, indicator_of_notMem ha, sub_self, norm_zero]
    dsimp [momentEnvelope]; positivity

/-- The independent model includes primes 2 and 3 with their exact laws.
Its Gaussian scale uses the reciprocal mass of primes at least five. -/
theorem prime_model_llt_all_primes : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (mode : PrimeCountMode) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
    ∀ {s : ℝ}, 0 < s → (∑ p ∈ goodModelPrimes S, (p : ℝ)⁻¹) = s^2 → ∀ m : ℤ,
      |(primeModelSum mode (fun p : S ↦ (p : ℕ))).real {m} -
        1/(s*(2*sqrt π))*exp (-((m : ℝ)/s)^2/4)| ≤ K/s^3 := by
  let K := ∫ u, momentEnvelope u
  have hK : 0 ≤ K := integral_nonneg fun u ↦ by dsimp [momentEnvelope]; positivity
  have hW : 0 ≤ primeSquareConstant := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨(3+primeSquareConstant)*K, by positivity, ?_⟩
  intro mode S hp s hs hV m
  let G := goodModelPrimes S
  let W := ∑ p ∈ G, ((p : ℝ)⁻¹)^2
  have hgp (p : G) := hp p (Finset.mem_filter.mp p.property).1
  have hG (p : G) : 4 ≤ (p : ℕ) := (Finset.mem_filter.mp p.property).2
  have hV' : ∑ p : G, ((p : ℕ) : ℝ)⁻¹ = s^2 := by rw [Finset.sum_coe_sort G (fun p : ℕ ↦ (p : ℝ)⁻¹)]; exact hV
  have := sum_probability mode (fun p : S ↦ (p : ℕ)) (fun p ↦ hp p p.property)
  apply (lattice_uniform_gaussian_error _ hs m).trans
  let b := (3+W)/s^2
  have hb (a : ℝ) : ‖latticeWindow (primeModelSum mode (fun p : S ↦ (p : ℕ))) a -
      lltGaussian s a‖ ≤ b*momentEnvelope (s*a) := by
    have ha := window_small_primes mode S hp hs hV a
    have hc := window_error mode (fun p : G ↦ (p : ℕ)) hgp hG hs hV' a
    rw [Finset.sum_coe_sort G (fun p : ℕ ↦ ((p : ℝ)⁻¹)^2)] at hc
    apply (norm_sub_le_norm_sub_add_norm_sub _ (latticeWindow (primeModelSum mode (fun p : G ↦ (p : ℕ))) a) _).trans
    apply (add_le_add ha hc).trans_eq
    dsimp [b,W]
    ring
  calc
    _ ≤ ∫ a : ℝ, b * momentEnvelope (s*a) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((envelope_integrable.comp_mul_left' hs.ne').const_mul b) (Filter.Eventually.of_forall hb)
    _ = (3+W)*K/s^3 := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
      dsimp [b,K]; ring
    _ ≤ _ := by gcongr; exact square_sum_le G

end AllScalesEPSElliott
