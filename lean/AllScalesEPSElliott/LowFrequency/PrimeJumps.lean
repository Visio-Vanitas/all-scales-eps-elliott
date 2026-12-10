import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Nat.Prime.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

inductive PrimeCountMode where
  | total
  | distinct

/-- Probability of one signed jump of magnitude j, for j positive and r=1/p. -/
private noncomputable def jumpTail (mode : PrimeCountMode) (r : ℝ) (j : ℕ) : ℝ :=
  match mode with
  | .total => (1 - r) * r ^ j
  | .distinct => if j = 1 then r else 0

/-- Mass of a signed prime-factor difference at the given reciprocal prime. -/
noncomputable def jumpMass (mode : PrimeCountMode) (r : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then 1 - 2 * r else jumpTail mode r m.natAbs

private theorem tail_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (mode : PrimeCountMode) (n : ℕ) : 0 ≤ jumpTail mode r n := by
  cases mode <;> simp only [jumpTail]
  · exact mul_nonneg (by linarith) (pow_nonneg hr _)
  · split <;> positivity

private theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (mode : PrimeCountMode) (m : ℤ) : 0 ≤ jumpMass mode r m := by
  unfold jumpMass
  split
  · linarith
  · exact tail_nonneg hr h _ _

private theorem mass_succ (mode : PrimeCountMode) (r : ℝ) (n : ℕ) :
    jumpMass mode r ((n : ℤ) + 1) = jumpTail mode r (n+1) := by
  have h : (n : ℤ) + 1 ≠ 0 := by omega
  rw [jumpMass, ite_eq_right h, ← Nat.cast_succ, Int.natAbs_natCast]

theorem jumpMass_neg (mode : PrimeCountMode) (r : ℝ) (m : ℤ) :
    jumpMass mode r (-m) = jumpMass mode r m := by simp [jumpMass]

private theorem tail_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (fun n : ℕ ↦ jumpTail mode r (n+1)) r := by
  have h1 : r < 1 := by linarith
  cases mode
  · have H := (hasSum_geometric_of_lt_one hr h1).mul_left ((1-r) * r)
    convert H using 1
    · ext n; simp only [jumpTail, pow_succ]; ring
    · field_simp [(sub_pos.mpr h1).ne']
  · simpa [jumpTail] using (hasSum_ite_eq (0 : ℕ) r)

theorem jumpMass_hasSum_one (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (jumpMass mode r) 1 := by
  have hpos : HasSum (fun n : ℕ ↦ jumpMass mode r (n+1)) r := by
    simpa only [mass_succ] using tail_sum mode hr h
  have hneg : HasSum (fun n : ℕ ↦ jumpMass mode r (-(n+1))) r := by
    simpa only [jumpMass_neg] using hpos
  convert hpos.of_add_one_of_neg_add_one hneg using 1
  simp [jumpMass]; ring

/-- Discrete law on the integer lattice, with its canonical coordinate as the jump. -/
noncomputable def jumpLaw (mode : PrimeCountMode) (r : ℝ) : Measure ℤ :=
  Measure.sum fun j : ℤ ↦ ENNReal.ofReal (jumpMass mode r j) • Measure.dirac j

theorem jumpLaw_isProbability (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    IsProbabilityMeasure (jumpLaw mode r) :=
  (jumpMass_hasSum_one mode hr h).isProbabilityMeasure_sum_dirac (mass_nonneg hr h mode)

theorem jumpLaw_singleton (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (j : ℤ) : (jumpLaw mode r).real {j} = jumpMass mode r j := by
  rw [measureReal_def, jumpLaw, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (mass_nonneg hr h mode j)]

private theorem jump_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (f : ℤ → E) : (∫ j, f j ∂jumpLaw mode r) = ∑' j, jumpMass mode r j • f j := by
  rw [jumpLaw, integral_sum_dirac (by simp)]
  simp only [ENNReal.toReal_ofReal (mass_nonneg hr h ..)]

theorem jump_mean (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    (∫ j : ℤ, (j : ℝ) ∂jumpLaw mode r) = 0 := by
  rw [jump_integral mode hr h]
  let f (j : ℤ) := jumpMass mode r j * j
  change ∑' j, f j = 0
  have H := (Equiv.neg ℤ).tsum_eq f
  have heven (j : ℤ) : f (-j) = -f j := by simp [f, jumpMass_neg]
  simp only [Equiv.neg_apply, heven, tsum_neg] at H
  linarith

private noncomputable def halfVariance (mode : PrimeCountMode) (r : ℝ) : ℝ :=
  match mode with
  | .total => r * (1 + r) / (1-r)^2
  | .distinct => r

private theorem variance_tail_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (fun n : ℕ ↦ jumpMass mode r n * (n : ℝ)^2) (halfVariance mode r) := by
  cases mode
  · have h1 : r < 1 := by linarith
    have H := (hasSum_sq_mul_geometric_of_norm_lt_one (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using h1)).mul_left (1-r)
    convert H using 1
    · ext n
      cases n with
      | zero => simp
      | succ n => rw [Nat.cast_succ, mass_succ]; dsimp [jumpTail]; push_cast; ring
    · dsimp [halfVariance]
      field_simp [(sub_pos.mpr h1).ne']
  · convert hasSum_ite_eq (1 : ℕ) r using 1
    · ext n
      by_cases hn : n = 0
      · simp [hn]
      · by_cases h1 : n = 1 <;> simp [jumpMass, jumpTail, hn, h1]
    · rfl

theorem jump_variance (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    variance (fun j : ℤ ↦ (j : ℝ)) (jumpLaw mode r) =
      match mode with
      | .total => 2 * (r * (1+r) / (1-r)^2)
      | .distinct => 2 * r := by
  rw [variance_eq_integral (by fun_prop), jump_mean mode hr h]
  simp only [sub_zero]
  rw [jump_integral mode hr h]
  simp only [smul_eq_mul]
  have ht := variance_tail_sum mode hr h
  have hm : HasSum (fun n : ℕ ↦ jumpMass mode r (-(n : ℤ)) * ((-(n : ℤ) : ℤ) : ℝ)^2)
      (halfVariance mode r) := by simpa [jumpMass_neg] using ht
  have res := ht.of_nat_of_neg (f := fun j : ℤ ↦ jumpMass mode r j * (j : ℝ)^2) hm
  rw [res.tsum_eq]
  cases mode <;> simp [halfVariance] <;> ring

/-- The variance differs from 2/p by at most 24/p² for every prime p. -/
theorem jump_variance_error (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    |variance (fun j : ℤ ↦ (j : ℝ)) (jumpLaw mode r) - 2*r| ≤ 24*r^2 := by
  rw [jump_variance mode hr h]
  cases mode
  · have h1 : 0 < 1-r := by linarith
    have heq : 2 * (r * (1+r) / (1-r)^2) - 2*r = 2*r^2*(3-r)/(1-r)^2 := by
      field_simp [h1.ne']; ring
    have h3 : 0 ≤ 3-r := by linarith
    rw [heq, abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos h1)]
    have hx : (1/2 : ℝ)^2 ≤ (1-r)^2 := by gcongr; linarith
    have h' : 2*(3-r) ≤ 24*(1-r)^2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg r)]
  · simp; positivity

theorem prime_jump_cardinality_law (mode : PrimeCountMode) (p : ℕ) (hp : p.Prime) (m : ℤ) :
    (jumpLaw mode (p : ℝ)⁻¹).real {m} =
      if m = 0 then 1 - 2 / (p : ℝ)
      else match mode with
      | .total => (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ m.natAbs
      | .distinct => if m.natAbs = 1 then (p : ℝ)⁻¹ else 0 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [jumpLaw_singleton mode (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) h)]
  simp [jumpMass, jumpTail, div_eq_mul_inv]

/-- Product law on the integer-valued prime coordinates. -/
noncomputable def independentJumpLaw {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) : Measure (ι → ℤ) :=
  Measure.pi fun i ↦ jumpLaw mode (p i : ℝ)⁻¹

theorem prime_jumps_independent {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    iIndepFun (fun i (ω : ι → ℤ) ↦ ω i) (independentJumpLaw mode p) := by
  let probs (i : ι) : IsProbabilityMeasure (jumpLaw mode (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [one_div]; exact inv_anti₀ (by norm_num) h)
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

theorem prime_jump_char_product {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (t : ℝ) :
    charFun ((independentJumpLaw mode p).map (fun ω ↦ ∑ i, (ω i : ℝ))) t =
      ∏ i, charFun ((jumpLaw mode (p i : ℝ)⁻¹).map ((↑) : ℤ → ℝ)) t := by
  let probs (i : ι) : IsProbabilityMeasure (jumpLaw mode (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [one_div]; exact inv_anti₀ (by norm_num) h)
  have H := iIndepFun_pi (μ := fun i ↦ jumpLaw mode (p i : ℝ)⁻¹)
    (X := fun _ (j : ℤ) ↦ (j : ℝ)) (fun _ ↦ (measurable_of_countable _).aemeasurable)
  unfold independentJumpLaw
  have hm : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have hc := congrFun (H.charFun_map_fun_sum_eq_prod
    (fun i ↦ (hm.comp (measurable_pi_apply i)).aemeasurable)) t
  simp only [Finset.prod_apply] at hc
  apply hc.trans
  apply Finset.prod_congr rfl
  intro i _
  have he := (measurePreserving_eval (fun i ↦ jumpLaw mode (p i : ℝ)⁻¹) i).map_eq
  rw [← he, Measure.map_map hm (show Measurable (Function.eval i : (ι → ℤ) → ℤ) from measurable_pi_apply i)]

/-- Real characteristic function of one prime jump at angular frequency t. -/
noncomputable def jumpFactor (mode : PrimeCountMode) (r t : ℝ) : ℝ :=
  match mode with
  | .distinct => 1 - 2*r*(1 - Real.cos t)
  | .total => 1 - 2*r*(1+r)*(1 - Real.cos t) / ((1-r)^2 + 2*r*(1-Real.cos t))

private noncomputable def oneSide (mode : PrimeCountMode) (r : ℝ) (z : ℂ) : ℂ :=
  match mode with
  | .distinct => r*z
  | .total => (1-r) * (r*z) / (1-r*z)

private theorem oneSide_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ ↦ (jumpTail mode r (n+1) : ℂ) * z^(n+1)) (oneSide mode r z) := by
  cases mode
  · have hn : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      linarith
    convert (hasSum_geometric_of_norm_lt_one hn).mul_left ((1-r) * (r*z)) using 1
    · ext n
      simp only [jumpTail, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow, pow_succ, mul_pow]
      ring
    · rfl
  · convert hasSum_ite_eq (0 : ℕ) ((r : ℂ)*z) using 1
    · ext n
      by_cases hn : n = 0 <;> simp [jumpTail, hn]
    · rfl

theorem jump_char_eq_factor (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (t : ℝ) : charFun ((jumpLaw mode r).map ((↑) : ℤ → ℝ)) t = (jumpFactor mode r t : ℂ) := by
  let z := Complex.exp (t * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzi : ‖z⁻¹‖ = 1 := by simp [hz]
  let f (j : ℤ) := (jumpMass mode r j : ℂ) * z^j
  have hp : HasSum (fun n : ℕ ↦ f (n+1)) (oneSide mode r z) := by
    convert oneSide_sum mode hr h hz using 1
    ext n
    simp only [f, ← Nat.cast_succ, zpow_natCast]
    rw [Nat.cast_succ, mass_succ]
  have hn : HasSum (fun n : ℕ ↦ f (-(n+1))) (oneSide mode r z⁻¹) := by
    convert oneSide_sum mode hr h hzi using 1
    ext n
    simp only [f, jumpMass_neg, ← Nat.cast_succ, zpow_neg, zpow_natCast, inv_pow]
    rw [Nat.cast_succ, mass_succ]
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    jump_integral mode hr h]
  have he (j : ℤ) : (jumpMass mode r j) • Complex.exp (t * ((j : ℝ) : ℂ) * Complex.I) = f j := by
    dsimp [f, z]
    rw [← Complex.exp_int_mul]
    congr 2
    ring
  simp_rw [he]
  rw [(hp.of_add_one_of_neg_add_one hn).tsum_eq]
  have h0 : f 0 = 1 - 2*(r : ℂ) := by simp [f, jumpMass]
  rw [h0]
  have hzcos : z + z⁻¹ = 2*(Real.cos t : ℂ) := by
    dsimp [z]
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp
    ring
  have hzprod : z*z⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  push_cast at hzcos
  cases mode
  · have nz (v : ℂ) (hv : ‖v‖ = 1) : 1 - r*v ≠ 0 := by
      intro hq
      have hvr := congrArg norm (sub_eq_zero.mp hq)
      rw [norm_one, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hvr
      linarith
    have hden : (1-(r : ℂ)*z)*(1-r*z⁻¹) = (1-r)^2 + 2*r*(1-(Real.cos t : ℂ)) := by
      push_cast
      linear_combination (r : ℂ)^2 * hzprod - (r : ℂ) * hzcos
    dsimp [oneSide, jumpFactor]
    push_cast
    push_cast at hden
    rw [← hden]
    generalize hv : z⁻¹ = v at *
    field_simp [nz z hz, nz v hzi]
    linear_combination (r : ℂ)*(1+r) * hzcos - (2*(r : ℂ)^2) * hzprod
  · dsimp [oneSide, jumpFactor]; push_cast
    linear_combination (r : ℂ) * hzcos

end AllScalesEPSElliott
