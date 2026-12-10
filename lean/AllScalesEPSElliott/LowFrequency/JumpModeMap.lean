import AllScalesEPSElliott.LowFrequency.PrimeModelLocalLimit
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open MeasureTheory Finset Real

def modeJump (mode : PrimeCountMode) (j : ℤ) : ℤ :=
  match mode with
  | .total => j
  | .distinct => j.sign

private theorem jump_half_mass (p : ℕ) (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (jumpLaw .total (p:ℝ)⁻¹).real {((n:ℤ)+1)}) (p:ℝ)⁻¹ := by
  let r := (p:ℝ)⁻¹
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h1 : r < 1 := by dsimp [r]; rw [inv_lt_one₀ (by linarith)]; linarith
  have H := (hasSum_geometric_of_lt_one hr h1).mul_left ((1-r)*r)
  convert H using 1
  · ext n
    have hn : ((n:ℤ)+1) ≠ 0 := by omega
    rw [prime_jump_cardinality_law .total p hp, ite_eq_right hn, ← Nat.cast_succ, Int.natAbs_natCast,
      pow_succ]
    dsimp [r]; ring
  · change r = _
    field_simp [(sub_pos.mpr h1).ne']

/-- Taking the sign of each total valuation jump gives the distinct-prime law. -/
theorem jumpLaw_mode_map (mode : PrimeCountMode) (p : ℕ) (hp : p.Prime) :
    (jumpLaw .total (p:ℝ)⁻¹).map (modeJump mode) = jumpLaw mode (p:ℝ)⁻¹ := by
  cases mode with
  | total => exact Measure.map_id
  | distinct =>
    let r := (p:ℝ)⁻¹
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr2 : r ≤ 1/2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
    have := jumpLaw_isProbability .total hr hr2
    have := jumpLaw_isProbability .distinct hr hr2
    apply ext_iff_measureReal_singleton.mpr
    intro m
    let f (j : ℤ) : ℝ := if j.sign=m then 1 else 0
    have hm : ((jumpLaw .total r).map (modeJump .distinct)).real {m} = ∫ j, f j ∂jumpLaw .total r := by
      rw [← integral_indicator_one (measurableSet_singleton m), integral_map
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with j
      by_cases hj : j.sign=m <;> simp [modeJump,Set.indicator,f,hj]
    change ((jumpLaw .total r).map _).real {m} = _
    rw [hm, integral_countable (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall (fun j ↦ show ‖f j‖ ≤ 1 by dsimp [f]; split <;> norm_num)))]
    let g (j : ℤ) := (jumpLaw .total r).real {j} * f j
    change ∑' j, g j = _
    have splus (n : ℕ) : ((n:ℤ)+1).sign=1 := Int.sign_eq_one_of_pos (by omega)
    have sminus (n : ℕ) : (-((n:ℤ)+1)).sign= -1 := Int.sign_eq_neg_one_of_neg (by omega)
    have he (j : ℤ) : (jumpLaw .total r).real {-j} = (jumpLaw .total r).real {j} := by
      rw [jumpLaw_singleton _ hr hr2, jumpLaw_singleton _ hr hr2, jumpMass_neg]
    have hp' : HasSum (fun n : ℕ ↦ g (n+1)) (if (1:ℤ)=m then r else 0) := by
      simp only [g,f,splus]
      split
      · simpa only [mul_one] using jump_half_mass p hp
      · simp
    have hn' : HasSum (fun n : ℕ ↦ g (-(n+1))) (if (-1:ℤ)=m then r else 0) := by
      simp only [g,f,sminus,he]
      split
      · simpa only [mul_one] using jump_half_mass p hp
      · simp
    have h00 : (jumpLaw .total r).real {0} = 1-2/(p:ℝ) := by
      simpa only [ite_true] using prime_jump_cardinality_law .total p hp 0
    rw [(hp'.of_add_one_of_neg_add_one hn').tsum_eq, prime_jump_cardinality_law .distinct p hp]
    have hab : m.natAbs=1 ↔ m=1 ∨ m= -1 := by omega
    simp only [g,f,Int.sign_zero,h00]
    by_cases hm0 : m=0 <;> by_cases hm1 : m=1 <;> by_cases hm2 : m= -1 <;>
      simp_all [r,eq_comm]

/-- Projection to any finite band of prime coordinates followed by conversion
to the requested valuation mode. -/
theorem jump_product_band_map (mode : PrimeCountMode) {S T : Finset ℕ} (hst : S ⊆ T)
    (hp : ∀ i ∈ T, i.Prime) :
    (independentJumpLaw .total (fun p : T ↦ (p:ℕ))).map
      (fun ω (p : S) ↦ modeJump mode (ω ⟨p, hst p.property⟩)) =
      independentJumpLaw mode (fun p : S ↦ (p:ℕ)) := by
  let q (i : ℕ) : Measure ℤ := if i.Prime then jumpLaw .total (i:ℝ)⁻¹ else Measure.dirac 0
  let probs (i : ℕ) : IsProbabilityMeasure (q i) := by
    by_cases h : i.Prime
    · simp only [q,h,ite_true]; exact jumpLaw_isProbability _ (by positivity) (by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast h.two_le))
    · simp only [q,h,ite_false]; infer_instance
  have H := (isProjectiveMeasureFamily_pi q T S hst).symm
  have Hmap := congrArg (Measure.map (fun (ω : S → ℤ) i ↦ modeJump mode (ω i))) H
  dsimp only at Hmap
  have hf : Measurable (fun (ω : S → ℤ) i ↦ modeJump mode (ω i)) := measurable_of_countable _
  rw [Measure.map_map hf (measurable_restrict₂ hst)] at Hmap
  have pr (i : S) : IsProbabilityMeasure ((q i).map (modeJump mode)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr (probs i)
  rw [Measure.pi_map_pi (f := fun (_ : S) ↦ modeJump mode) (fun _ ↦ (measurable_of_countable _).aemeasurable)] at Hmap
  simpa only [Function.comp_def, restrict₂, independentJumpLaw, q, hp _ (Subtype.property _),
    hp _ (hst (Subtype.property _)), ite_true, jumpLaw_mode_map mode _ (hp _ (hst (Subtype.property _)))] using Hmap

end AllScalesEPSElliott
