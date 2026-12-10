import AllScalesEPSElliott.LowFrequency.TauSmoothClassSum
import AllScalesEPSElliott.LowFrequency.SmoothPairTestTransfer
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open MeasureTheory Real Finset
open scoped Classical

noncomputable section

/-- The right and left exponents of the signed prime coordinate. -/
def tauModelVal (right : Bool) (k : ℤ) : ℕ := (if right then k else -k).toNat

/-- Reconstruct one integer of the independent smooth pair from the signed coordinates. -/
def tauModelPart (w : ℕ) (right : Bool) (x : Nat.primesLE w → ℤ) : ℕ :=
  ∏ p : Nat.primesLE w, (p:ℕ)^tauModelVal right (x p)

theorem tauModelPart_state {w : ℕ} {j : ℕ × ℕ} (hj : admissibleSmoothPair w j) (right : Bool) :
    tauModelPart w right (smoothState w j) = (if right then j.2 else j.1) := by
  obtain ⟨hd,he,hco,hsd,hse⟩ := hj
  have hval (p : Nat.primesLE w) :
      tauModelVal right (smoothState w j p) =
      (if right then j.2 else j.1).factorization p := by
    have hz : j.1.factorization p = 0 ∨ j.2.factorization p = 0 := by
      by_cases h : (p:ℕ) ∣ j.1
      · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd (fun h' =>
          Nat.not_coprime_of_dvd_of_dvd (Nat.one_lt_of_mem_primesLE p.2) h h' hco))
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)
    dsimp only [tauModelVal,smoothState,pairValuation]
    rcases hz with h|h <;> cases right <;> simp [h]
  let d := if right then j.2 else j.1
  have hsub : d.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨by cases right <;> first | exact hsd _ hp | exact hse _ hp,
      Nat.prime_of_mem_primeFactors hp⟩
  simp only [tauModelPart,hval]
  change ∏ p : Nat.primesLE w, (p:ℕ)^d.factorization p = d
  rw [prod_coe_sort (Nat.primesLE w) (fun p => p^d.factorization p)]
  have hprod := prod_subset hsub (f:=fun p => p^d.factorization p)
    (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp,pow_zero])
  have hd0 : d ≠ 0 := by cases right <;> dsimp [d] <;> assumption
  exact hprod.symm.trans (Nat.prod_primeFactors_pow_factorization hd0).symm

/-- Exact geometric factor for either side of the model, including the atom at zero. -/
theorem tau_model_geometric_moment {p : ℕ} (hp : p.Prime) {b : ℝ} (hb : 0 ≤ b)
    (hpb : (p:ℝ)⁻¹*b < 1) (right : Bool) :
    (∫ k, b ^ tauModelVal right k ∂jumpLaw .total (p:ℝ)⁻¹) =
      (1-(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹*b) := by
  let r := (p:ℝ)⁻¹
  let μ := jumpLaw .total r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr2 : r ≤ 1/2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  let mass (k : ℤ) := μ.real {k}
  let F (k : ℤ) := mass k * b^tauModelVal right k
  have hex : (∫ k, b ^ tauModelVal right k ∂μ) = ∑' k, F k := by
    rw [show μ=Measure.sum (fun k : ℤ => ENNReal.ofReal (jumpMass .total r k) • Measure.dirac k) from rfl,
      integral_sum_dirac (by simp)]
    apply tsum_congr
    intro k
    have hm : mass k = jumpMass .total r k := jumpLaw_singleton _ hr hr2 k
    have hnn : 0 ≤ jumpMass .total r k := hm ▸ measureReal_nonneg
    simp [F,hm,ENNReal.toReal_ofReal hnn]
  have h0 : mass 0 = 1-2*r := by simpa [mass,μ,r,div_eq_mul_inv] using prime_jump_cardinality_law .total p hp 0
  have hpos (n : ℕ) : mass (n+1) = (1-r)*r^(n+1) := by
    change (jumpLaw .total (p:ℝ)⁻¹).real {_} = _
    rw [prime_jump_cardinality_law,ite_eq_right (by omega : (n:ℤ)+1≠0),← Nat.cast_succ,Int.natAbs_natCast]
    exact hp
  have hsym (k : ℤ) : mass (-k) = mass k := by
    simp only [mass,μ,jumpLaw_singleton _ hr hr2,jumpMass_neg]
  let z := r*b
  have H (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
      HasSum (fun n : ℕ => (1-r)*t^(n+1)) ((1-r)*t/(1-t)) := by
    convert (hasSum_geometric_of_lt_one ht ht').mul_left ((1-r)*t) using 1
    · ext n; rw [pow_succ]; ring
    · ring
  have Hg := H r hr hr'
  have Hz := H z (mul_nonneg hr hb) hpb
  have bypos (n : ℕ) : F (n+1) = (1-r)*(if right then z else r)^(n+1) := by
    dsimp only [F]
    rw [hpos]
    cases right <;> simp [tauModelVal,z,mul_pow,mul_assoc,
      show ((-1:ℤ) + -(n:ℤ)).toNat = 0 by omega]
  have byneg (n : ℕ) : F (-(n+1)) = (1-r)*(if right then r else z)^(n+1) := by
    dsimp only [F]
    rw [hsym,hpos]
    cases right <;> simp [tauModelVal,z,mul_pow,mul_assoc,
      show ((-1:ℤ) + -(n:ℤ)).toNat = 0 by omega]
  have hfirst : HasSum (fun n : ℕ => F (n+1))
      ((1-r)*(if right then z else r)/(1-(if right then z else r))) := by
    simp only [bypos]; cases right <;> assumption
  have hsec : HasSum (fun n : ℕ => F (-(n+1)))
      ((1-r)*(if right then r else z)/(1-(if right then r else z))) := by
    simp only [byneg]; cases right <;> assumption
  rw [hex,(hfirst.of_add_one_of_neg_add_one hsec).tsum_eq]
  change _ = (1-r)/(1-z)
  dsimp only [F]
  rw [h0]
  have hR : 1-r ≠ 0 := (sub_pos.mpr hr').ne'
  have hZ : 1-z ≠ 0 := (sub_pos.mpr hpb).ne'
  cases right <;> simp only [tauModelVal,Bool.false_eq_true,ite_false,ite_true,neg_zero,
    Int.toNat_zero,pow_zero,mul_one] <;> field_simp <;> ring

end
end AllScalesEPSElliott
