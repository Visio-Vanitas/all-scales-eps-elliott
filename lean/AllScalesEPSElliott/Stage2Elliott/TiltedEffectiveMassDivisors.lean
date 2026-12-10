import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset
open scoped Pointwise Classical
noncomputable section

theorem divisor_union_mass (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 1 ≤ G.W) :
    (∑ d ∈ G.D.biUnion Nat.divisors, (d : ℝ)⁻¹) ≤
        ∏ i, (1 + ∑ p ∈ G.bands i, (p : ℝ)⁻¹) ∧
      (∏ i, (1 + ∑ p ∈ G.bands i, (p : ℝ)⁻¹)) ≤ 2^G.J * G.V := by
  let B (i : Fin G.J) := insert 1 (G.bands i)
  let labels := Fintype.piFinset B
  let prod (x : Fin G.J → ℕ) := ∏ i, x i
  have hsub : G.D.biUnion Nat.divisors ⊆ labels.image prod := by
    intro d hd
    obtain ⟨n,hn,hd⟩ := mem_biUnion.mp hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    change d ∈ ((∏ i, (x i : ℕ)).divisors : Set ℕ) at hd
    rw [nat_divisors_prod,coe_prod, Set.mem_fintype_prod] at hd
    obtain ⟨y,hy,he⟩ := hd
    apply mem_image.mpr ⟨y,?_,he⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := Nat.mem_divisors.mp (hy i)
    rcases (G.tuple_entry_prime ha x i).eq_one_or_self_of_dvd _ hh.1 with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (h ▸ (x i).2))
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  have hB (i : Fin G.J) : ∑ p ∈ B i, (p:ℝ)⁻¹ = 1 + ∑ p ∈ G.bands i, (p:ℝ)⁻¹ := by
    have hn : 1 ∉ G.bands i := fun h => Nat.not_prime_one (hY i _ h).1
    simp [B,hn]
  constructor
  · calc
      _ ≤ ∑ d ∈ labels.image prod, (d:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ labels, ((prod x : ℕ):ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∏ i, ∑ p ∈ B i, (p:ℝ)⁻¹ := by
        simp [labels,prod,Finset.prod_univ_sum]
      _ = _ := prod_congr rfl (fun i _ => hB i)
  · have hh := ha.2.2.2.2.2.2.2.2.2.2.2.1
    change _ ≤ _ * ∏ i, ∑ p ∈ G.bands i, (p:ℝ)⁻¹
    rw [← show (∏ _i : Fin G.J, (2:ℝ)) = 2^G.J by simp,← prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    have h := (hh i).1
    linarith only [h,hW]

end
end AllScalesEPSElliott.Stage2Graph.Data
