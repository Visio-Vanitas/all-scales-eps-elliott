import AllScalesEPSElliott.Defs
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Set Real Finset
noncomputable section

abbrev tauProductLaw : Measure (ℕ → ↑unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval))

def cTauCut (w : ℕ) : ℝ :=
  tauProductLaw.real {u | oddDivisorProduct w u false = oddDivisorProduct w u true}

private def boundary (p j : ℕ) (hp : 1 ≤ p) : ↑unitInterval :=
  ⟨((p:ℝ)^j)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp))⟩

theorem valuationQuantile_tail {p j : ℕ} (hp : 1 < p) (hj : j ≠ 0) :
    {v : ↑unitInterval | j ≤ valuationQuantile p v} = Ioc 0 (boundary p j hp.le) := by
  ext v
  by_cases hz : (v:ℝ) = 0
  · have hv : v = 0 := Subtype.ext hz
    simp [hv, valuationQuantile, hj]
  · have hv : 0 < (v:ℝ) := lt_of_le_of_ne v.property.1 (Ne.symm hz)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hl : 0 < log p := log_pos (by exact_mod_cast hp)
    change (j ≤ ⌊-log (v:ℝ) / log p⌋₊) ↔ 0 < v ∧ v ≤ boundary p j hp.le
    rw [Nat.le_floor_iff' hj, le_div_iff₀ hl, and_iff_right (show 0 < v from hv)]
    change (j:ℝ)*log p ≤ -log (v:ℝ) ↔ (v:ℝ) ≤ ((p:ℝ)^j)⁻¹
    rw [← Real.log_le_log_iff hv (inv_pos.mpr (pow_pos hp' j)), Real.log_inv, Real.log_pow]
    constructor <;> intro h <;> linarith

theorem valuationQuantile_tail_mass {p j : ℕ} (hp : 1 < p) (hj : j ≠ 0) :
    (volume : Measure ↑unitInterval) {v | j ≤ valuationQuantile p v} =
      ENNReal.ofReal ((p:ℝ)^j)⁻¹ := by
  rw [valuationQuantile_tail hp hj, unitInterval.volume_Ioc]
  simp [boundary]

private def extreme (p : ℕ) : Set (ℕ → ↑unitInterval) :=
  {u | 2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))}

private theorem extreme_measure {p : ℕ} (hp : 1 < p) :
    tauProductLaw (extreme p) ≤ ENNReal.ofReal (2 / (p:ℝ)^2) := by
  let s := Ioc (0 : ↑unitInterval) (boundary p 2 hp.le)
  have hs : MeasurableSet s := measurableSet_Ioc
  let ev : (ℕ → ↑unitInterval) → ↑unitInterval := fun u => u p
  have he : MeasurePreserving ev tauProductLaw volume := measurePreserving_eval_infinitePi _ _
  have hse := unitInterval.measurePreserving_symm.comp he
  have hset : extreme p = ev ⁻¹' s ∪ (unitInterval.symm ∘ ev) ⁻¹' s := by
    have hh := valuationQuantile_tail (p:=p) (j:=2) hp (by decide)
    ext u
    change (2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p:ℝ))) ↔ _
    change _ ↔ u p ∈ s ∨ unitInterval.symm (u p) ∈ s
    rw [show s = {v : ↑unitInterval | 2 ≤ valuationQuantile p v} from hh.symm]
    rfl
  rw [hset]
  apply (measure_union_le _ _).trans
  rw [he.measure_preimage hs.nullMeasurableSet, hse.measure_preimage hs.nullMeasurableSet]
  change volume (Ioc (0 : ↑unitInterval) _) + volume (Ioc (0 : ↑unitInterval) _) ≤ _
  rw [unitInterval.volume_Ioc]
  change ENNReal.ofReal (((p:ℝ)^2)⁻¹ - 0) + ENNReal.ofReal (((p:ℝ)^2)⁻¹ - 0) ≤ _
  rw [sub_zero]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

private def badAfter (w : ℕ) : Set (ℕ → ↑unitInterval) := ⋃ k : ℕ, extreme (w+k+1)

private theorem badAfter_measure {w : ℕ} (hw : 0 < w) :
    tauProductLaw (badAfter w) ≤ ENNReal.ofReal (2/(w:ℝ)) := by
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  apply (sum_le_sum fun i _ => extreme_measure (p:=w+i+1) (by omega)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpartial (N : ℕ) :
      (∑ i ∈ range N, 2 / ((w+i+1 : ℕ):ℝ)^2) ≤ 2/(w:ℝ) - 2/((w+N:ℕ):ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      have hwN : 0 < ((w+N:ℕ):ℝ) := by exact_mod_cast (show 0 < w+N by omega)
      push_cast at *
      field_simp
      nlinarith only [sq_nonneg ((w:ℝ)+N), hwN]
  exact (hpartial n).trans (sub_le_self _ (by positivity))

private theorem oddDivisorProduct_stable {w k : ℕ} (hwk : w ≤ k)
    {u : ℕ → ↑unitInterval} (hu : u ∉ badAfter w) (b : Bool) :
    oddDivisorProduct k u b = oddDivisorProduct w u b := by
  symm
  apply prod_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hwk, Nat.prime_of_mem_primesLE hp⟩
  · intro p hp hx
    have hpw : w < p := by
      by_contra! h
      exact hx (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
    obtain ⟨i, hpi⟩ : ∃ i, p = w+i+1 := ⟨p-w-1, by omega⟩
    have hnot : u ∉ extreme p := by
      rw [hpi]
      exact fun he => hu (mem_iUnion.mpr ⟨i, he⟩)
    change ¬(2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1-(u p:ℝ))) at hnot
    have hv : valuationQuantile p (if b then 1 - (u p:ℝ) else (u p:ℝ)) ≤ 1 := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    generalize valuationQuantile p _ = j at hv ⊢
    interval_cases j <;> norm_num [oddPart, Nat.Prime.factorization_self Nat.prime_two]

theorem cTau_truncation_error {w : ℕ} (hw : 0 < w) : |cTau - cTauCut w| ≤ 2/(w:ℝ) := by
  let eventual : Set (ℕ → ↑unitInterval) := {u | ∃ w₀ : ℕ, ∀ k ≥ w₀,
    oddDivisorProduct k u false = oddDivisorProduct k u true}
  let atCut : Set (ℕ → ↑unitInterval) := {u | oddDivisorProduct w u false = oddDivisorProduct w u true}
  have agrees {u : ℕ → ↑unitInterval} (hu : u ∉ badAfter w) : u ∈ eventual ↔ u ∈ atCut := by
    constructor
    · rintro ⟨k, hk⟩
      have h := hk (max k w) (le_max_left ..)
      change oddDivisorProduct w u false = oddDivisorProduct w u true
      simpa only [oddDivisorProduct_stable (le_max_right k w) hu] using h
    · intro h
      change oddDivisorProduct w u false = oddDivisorProduct w u true at h
      exact ⟨w, fun k hk => by simpa only [oddDivisorProduct_stable hk hu] using h⟩
  have hle (a b : Set (ℕ → ↑unitInterval)) (h : a ⊆ b ∪ badAfter w) :
      tauProductLaw.real a ≤ tauProductLaw.real b + 2/(w:ℝ) := by
    apply (measureReal_mono h).trans ((measureReal_union_le ..).trans _)
    apply add_le_add_right
    exact (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr (badAfter_measure hw)
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have h1 := hle eventual atCut (fun u h => by
    by_cases he : u ∈ badAfter w
    · exact Or.inr he
    · exact Or.inl ((agrees he).mp h))
  have h2 := hle atCut eventual (fun u h => by
    by_cases he : u ∈ badAfter w
    · exact Or.inr he
    · exact Or.inl ((agrees he).mpr h))
  change |tauProductLaw.real eventual - tauProductLaw.real atCut| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end AllScalesEPSElliott
