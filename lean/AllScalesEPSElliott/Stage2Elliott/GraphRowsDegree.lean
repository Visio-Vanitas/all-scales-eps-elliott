import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

private theorem atom_bounds (p : ℕ) (hp : p.Prime) (n : ℤ) :
    |incidence p n - (p:ℝ)⁻¹| ≤ 1 ∧
      |incidence p n - (p:ℝ)⁻¹| ≤ incidence p n + (p:ℝ)⁻¹ := by
  have h0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have h1 : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  by_cases h : (p:ℤ) ∣ n
  · simp only [incidence,h,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr h1)]
    constructor <;> linarith only [h0]
  · simp [incidence,h,abs_of_nonneg h0,h1]

theorem abs_centered_le_one (d : ℕ) (n : ℤ) : |centered d n| ≤ 1 := by
  rw [centered,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp =>
    (atom_bounds p (Nat.prime_of_mem_primeFactors hp) n).1)

theorem centered_at_arrival (G : Stage2Graph.Data) (d q n : ℕ) :
    centered d (G.arrival n d q) = centered d n := by
  apply prod_congr rfl
  intro p hp
  have he : p ∣ G.h*q*d := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  have H : (p:ℤ) ∣ (G.arrival n d q:ℕ) ↔ (p:ℤ) ∣ (n:ℕ) := by
    norm_cast
    exact (Nat.dvd_add_iff_left he).symm
  simp only [incidence,H]

private theorem band_degree_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (n : ℤ) :
    ∑ i, degree (G.bands i) n = degree G.P n := by
  let D (i : Fin G.J) := (G.bands i).filter fun p : ℕ => (p : ℤ) ∣ n
  have hd : ((univ : Finset (Fin G.J)):Set (Fin G.J)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (ha.2.2.2.2.2.2.2.2.1 i j hij).mono (filter_subset ..) (filter_subset ..)
  have he : univ.biUnion D = G.P.filter (fun p : ℕ => (p:ℤ) ∣ n) := by
    ext p
    simp [D,P,exists_and_right]
  change ∑ i, (D i).card = _
  rw [← card_biUnion hd,he]
  rfl

private theorem prod_le_mean_pow {J : ℕ} (z : Fin J → ℝ) {c : ℝ} (hc : 0 < c)
    (hz : ∀ i, 0 < z i) (hs : ∑ i, z i ≤ (J:ℝ)*c) : ∏ i, z i ≤ c^J := by
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hz i)) (pow_pos hc _)).mp
  rw [Real.log_prod (fun i _ => (hz i).ne'),Real.log_pow]
  have h := sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (div_pos (hz i) hc))
  simp only [fun i => Real.log_div (hz i).ne' hc.ne',sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_div] at h
  linarith only [h,(div_le_iff₀ hc).mpr hs]

/-- The total centered absolute row degree after the P-degree projection. -/
theorem centered_abs_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, |centered d n| ≤ (8*G.W)^G.J := by
  let a (p : ℕ) := incidence p n + (p:ℝ)⁻¹
  let Z (i : Fin G.J) := (degree (G.bands i) n:ℝ) + ∑ p ∈ G.bands i, (p:ℝ)⁻¹
  have he (i : Fin G.J) : ∑ p ∈ G.bands i, a p = Z i := by
    dsimp only [a,Z]
    rw [sum_add_distrib]
    simp only [degree,incidence,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hmass := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have htot : ∑ i, Z i ≤ G.J*(8*G.W) := by
    dsimp only [Z]
    rw [sum_add_distrib,← Nat.cast_sum,band_degree_sum G ha n]
    have H := sum_le_sum (s:=univ) (fun i _ => (hmass i).2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    linarith only [hn,H]
  have hZ (i : Fin G.J) : 0 < Z i := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (hW.trans_le (hmass i).1)
  calc
    _ = ∑ x : G.Tuple, ∏ i, |incidence (x i) n - ((x i : ℕ):ℝ)⁻¹| := by
      rw [show G.D = univ.image G.tupleProduct from rfl,sum_image (G.tupleProduct_injective ha).injOn]
      apply sum_congr rfl
      intro x _
      rw [centered,G.tuple_primeFactors ha,prod_image (G.tuple_entry_injective ha x).injOn, Finset.abs_prod]
    _ ≤ ∑ x : G.Tuple, ∏ i, a (x i) := by
      apply sum_le_sum
      intro x _
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (atom_bounds _ (G.tuple_entry_prime ha x i) n).2)
    _ = ∏ i, Z i := by
      rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => a p)]
      exact prod_congr rfl fun i _ => (sum_coe_sort (G.bands i) a).trans (he i)
    _ ≤ _ := prod_le_mean_pow Z (by positivity) hZ htot

theorem centered_sq_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, (centered d n)^2 ≤ (8*G.W)^G.J := by
  refine (sum_le_sum (g := fun d => |centered d n|) ?_).trans (centered_abs_degree G ha hW n hn)
  intro d _
  simpa [sq_abs] using (show |centered d n|^2 ≤ |centered d n| by
    rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_centered_le_one _ _))

end
end AllScalesEPSElliott.Stage2Graph.Data
