import AllScalesEPSElliott.LowFrequency.TauOddPartTail
import AllScalesEPSElliott.LowFrequency.PrimeJumps
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Set Real Finset

noncomputable section

private def leftVal (p : ℕ) (u : ↑unitInterval) := valuationQuantile p u

private def rightVal (p : ℕ) (u : ↑unitInterval) := leftVal p (unitInterval.symm u)

def quantileJump (p : ℕ) (u : ↑unitInterval) : ℤ := (rightVal p u : ℤ) - leftVal p u

private theorem left_meas (p : ℕ) : Measurable (leftVal p) := by
  unfold leftVal valuationQuantile
  fun_prop

private theorem right_meas (p : ℕ) : Measurable (rightVal p) :=
  (left_meas p).comp unitInterval.measurePreserving_symm.measurable

private theorem jump_meas (p : ℕ) : Measurable (quantileJump p) := by
  unfold quantileJump
  exact ((measurable_of_countable (Int.ofNat)).comp (right_meas p)).sub
    ((measurable_of_countable Int.ofNat).comp (left_meas p))

private theorem disjoint_vals {p : ℕ} (hp : p.Prime) :
    ∀ᵐ u : ↑unitInterval, leftVal p u = 0 ∨ rightVal p u = 0 := by
  let mid : ↑unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  filter_upwards [(volume : Measure ↑unitInterval).ae_ne mid] with u hu
  by_contra! hb
  have bound (x : ↑unitInterval) (hx : leftVal p x ≠ 0) : (x:ℝ) ≤ (p:ℝ)⁻¹ := by
    have he : x ∈ {v : ↑unitInterval | 1 ≤ valuationQuantile p v} := Nat.pos_of_ne_zero hx
    rw [valuationQuantile_tail hp.one_lt (by decide)] at he
    have h' : (x:ℝ) ≤ ((p:ℝ)^1)⁻¹ := he.2
    simpa using h'
  have h1 := bound u hb.1
  have h2 := bound (unitInterval.symm u) hb.2
  change 1-(u:ℝ) ≤ (p:ℝ)⁻¹ at h2
  have hhalf : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  apply hu
  apply Subtype.ext
  change (u:ℝ) = 1/2
  linarith only [h1,h2,hhalf]

private theorem left_tail {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    (volume : Measure ↑unitInterval).real {u | j ≤ leftVal p u} = ((p:ℝ)^j)⁻¹ := by
  rw [measureReal_def]
  change (volume {u : ↑unitInterval | j ≤ valuationQuantile p u}).toReal = _
  rw [valuationQuantile_tail_mass hp.one_lt hj, ENNReal.toReal_ofReal (by positivity)]

private theorem right_tail {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    (volume : Measure ↑unitInterval).real {u | j ≤ rightVal p u} = ((p:ℝ)^j)⁻¹ := by
  change (volume : Measure ↑unitInterval).real
    (unitInterval.symm ⁻¹' {u | j ≤ leftVal p u}) = _
  rw [measureReal_def,unitInterval.measurePreserving_symm.measure_preimage
    (measurableSet_le measurable_const (left_meas p)).nullMeasurableSet]
  exact left_tail hp hj

private theorem jump_fiber {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (volume : Measure ↑unitInterval).real {u | quantileJump p u = m} =
      (jumpLaw .total (p:ℝ)⁻¹).real {m} := by
  let μ : Measure ↑unitInterval := volume
  have atom (f : ↑unitInterval → ℕ) (hf : Measurable f)
      (ht : ∀ j : ℕ, j ≠ 0 → μ.real {u | j ≤ f u} = ((p:ℝ)^j)⁻¹) (k : ℕ) :
      μ.real {u | f u = k+1} = (1-(p:ℝ)⁻¹)*((p:ℝ)⁻¹)^(k+1) := by
    have hs : {u | k+2 ≤ f u} ⊆ {u | k+1 ≤ f u} := fun _ hx => Nat.le_trans (by omega) hx
    have hset : {u | f u = k+1} = {u | k+1 ≤ f u} \ {u | k+2 ≤ f u} := by
      ext u; simp only [Set.mem_ofPred_eq,Set.mem_sdiff]; omega
    rw [hset,measureReal_sdiff hs (measurableSet_le measurable_const hf),ht _ (by omega),ht _ (by omega)]
    simp only [show k+2=k+1+1 by omega,pow_succ,mul_inv_rev,inv_pow]
    ring
  rw [prime_jump_cardinality_law .total p hp]
  by_cases hm : m = 0
  · subst m
    simp only [↓reduceIte]
    let A := {u | 1 ≤ leftVal p u}
    let B := {u | 1 ≤ rightVal p u}
    have hs : {u | quantileJump p u = 0} =ᵐ[μ] (A ∪ B)ᶜ := by
      filter_upwards [disjoint_vals hp] with u hu
      simp only [Set.mem_ofPred_eq, quantileJump,Set.mem_compl_iff,Set.mem_union,A,B]
      rcases hu with h|h <;> omega
    have hd : AEDisjoint μ A B := by
      change μ (A ∩ B) = 0
      have hn : ∀ᵐ u ∂μ, u ∉ A ∩ B := by
        filter_upwards [disjoint_vals hp] with u hu
        change ¬ (1 ≤ leftVal p u ∧ 1 ≤ rightVal p u)
        omega
      simpa using ae_iff.mp hn
    have ha : MeasurableSet A := measurableSet_le measurable_const (left_meas p)
    have hb : MeasurableSet B := measurableSet_le measurable_const (right_meas p)
    rw [measureReal_congr hs,measureReal_compl (ha.union hb),measureReal_union₀ hb.nullMeasurableSet hd,
      left_tail hp (j:=1) (by decide),right_tail hp (j:=1) (by decide)]
    simp
    ring
  · simp only [hm,↓reduceIte]
    rcases m with k|k
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; exact hm rfl)
      have hset : {u | quantileJump p u = ((k+1:ℕ):ℤ)} =ᵐ[μ] {u | rightVal p u = k+1} := by
        filter_upwards [disjoint_vals hp] with u hu
        simp only [quantileJump]; omega
      change μ.real {u | quantileJump p u = ((k+1:ℕ):ℤ)} = _
      rw [measureReal_congr hset]
      exact atom _ (right_meas p) (fun _ => right_tail hp) k
    · have hset : {u | quantileJump p u = Int.negSucc k} =ᵐ[μ] {u | leftVal p u = k+1} := by
        filter_upwards [disjoint_vals hp] with u hu
        simp only [quantileJump]; omega
      rw [measureReal_congr hset]
      exact atom _ (left_meas p) (fun _ => left_tail hp) k

theorem quantileJump_measurePreserving {p : ℕ} (hp : p.Prime) :
    MeasurePreserving (quantileJump p) volume (jumpLaw .total (p:ℝ)⁻¹) := by
  refine ⟨jump_meas _,?_⟩
  let _ := jumpLaw_isProbability .total (by positivity : 0 ≤ (p:ℝ)⁻¹)
    (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le))
  apply Measure.ext_of_measureReal_singleton
  intro m
  rw [measureReal_def,Measure.map_apply (jump_meas _) (measurableSet_singleton m)]
  exact jump_fiber hp m

/-- Odd-part agreement as a measurable event in the signed prime-jump model. -/
def tauOddEvent (w : ℕ) : Set (Nat.primesLE w → ℤ) :=
  {x | (∏ p, oddPart ((-x p).toNat+1)) = ∏ p, oddPart ((x p).toNat+1)}

/-- Exact identification of the cutoff constant from its infinite uniform-product definition. -/
theorem cTauCut_eq_jumpLaw (w : ℕ) :
    cTauCut w = (independentJumpLaw .total (fun p : Nat.primesLE w => (p:ℕ))).real (tauOddEvent w) := by
  let S := Nat.primesLE w
  let f (u : ℕ → ↑unitInterval) (p : S) := quantileJump p (u p)
  let μ := independentJumpLaw .total (fun p : S => (p:ℕ))
  have hp (p : S) : Nat.Prime (p:ℕ) := Nat.prime_of_mem_primesLE p.2
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le))
  have hres : MeasurePreserving S.restrict tauProductLaw (Measure.pi (fun _ : S => (volume : Measure ↑unitInterval))) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict ..⟩
  have hmap : MeasurePreserving f tauProductLaw μ :=
    (measurePreserving_pi (fun _ : S => (volume : Measure ↑unitInterval))
      (fun p : S => jumpLaw .total ((p:ℕ):ℝ)⁻¹) (fun p => quantileJump_measurePreserving (hp p))).comp hres
  have ha : ∀ᵐ u ∂tauProductLaw, ∀ p : S, leftVal p (u p) = 0 ∨ rightVal p (u p) = 0 := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval)) (p:ℕ)).quasiMeasurePreserving.ae
      (disjoint_vals (hp p))
  have he : {u | oddDivisorProduct w u false = oddDivisorProduct w u true} =ᵐ[tauProductLaw] f ⁻¹' tauOddEvent w := by
    filter_upwards [ha] with u hu
    change _ ↔ (∏ p : S, oddPart ((-f u p).toNat+1)) = ∏ p : S, oddPart ((f u p).toNat+1)
    have hl (p : S) : (-f u p).toNat = leftVal p (u p) := by
      dsimp only [f,quantileJump]; rcases hu p with h|h <;> omega
    have hr (p : S) : (f u p).toNat = rightVal p (u p) := by
      dsimp only [f,quantileJump]; rcases hu p with h|h <;> omega
    simp only [hl,hr]
    change (∏ p ∈ S, oddPart (leftVal p (u p)+1)) = (∏ p ∈ S, oddPart (rightVal p (u p)+1)) ↔ _
    rw [Finset.prod_coe_sort S (fun p => oddPart (leftVal p (u p)+1)),
      Finset.prod_coe_sort S (fun p => oddPart (rightVal p (u p)+1))]
  have hm : MeasurableSet (tauOddEvent w) := Set.to_countable _ |>.measurableSet
  exact (measureReal_congr he).trans (congrArg ENNReal.toReal (hmap.measure_preimage hm.nullMeasurableSet))

end
end AllScalesEPSElliott
