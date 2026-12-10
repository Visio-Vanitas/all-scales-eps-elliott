import AllScalesEPSElliott.Stage2Elliott.BlockOverlap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

private theorem blockForm_norm (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    {D : ℝ} (hL : 0 ≤ G.L)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D) :
    ‖G.blockForm j t a f g‖ ≤ G.L * (G.M * D) := by
  rw [G.blockForm_edges,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin G.M, D := by
      apply sum_le_sum
      intro i _
      refine (norm_sum_le ..).trans ((sum_le_sum (fun e _ => ?_)).trans (hrow (blockSite t i.val) (Nat.succ_pos _)))
      split <;> simp
    _ = _ := by simp

/-- Average the two-vector estimate over blocks good for both Hermitian parts.
The discarded fraction is measured relative to the same prefix length. -/
theorem averaged_correlation (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    {R : ℕ} {B D T δ : ℝ} (hL : 0 < G.L) (hM : 0 < G.M) (hN : G.M ≤ ⌊G.T j⌋₊)
    (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D)
    (hTf : 0 < G.T j) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hweight : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S)
    (hbad : ∀ s : Bool, let N := ⌊G.T j⌋₊
      (∑ _t ∈ (range N).filter (fun t =>
        G.exceptional j t s (fun e => a e.val.1 e.val.2) T), (N : ℝ)⁻¹) ≤ δ)
    (hok : ∀ t ∈ range ⌊G.T j⌋₊, ∀ s : Bool,
      ¬G.exceptional j t s (fun e => a e.val.1 e.val.2) T →
      ‖G.compressedOp j t s (fun e => a e.val.1 e.val.2)‖ ≤ B) :
    ‖G.binCorrelation j a f g true‖ ≤ 2 * G.S * B/G.L +
      D * (R/G.M + 2*(G.M : ℝ)/⌊G.T j⌋₊ + 1/G.T j + 2*δ) := by
  let N := ⌊G.T j⌋₊
  let A : G.binPairs j → ℂ := fun e => a e.val.1 e.val.2
  let bad (s : Bool) := (range N).filter fun t => G.exceptional j t s A T
  let ex := bad false ∪ bad true
  let good := range N \ ex
  have hn : 0 < (N : ℝ) := by exact_mod_cast hM.trans_le hN
  have hm : 0 < (G.M : ℝ) := by exact_mod_cast hM
  have hsize (s : Bool) : ((bad s).card : ℝ) ≤ δ*N := by
    have h := hbad s
    change (∑ _t ∈ bad s, (N:ℝ)⁻¹) ≤ δ at h
    simpa only [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hn] using h
  have hcard : (ex.card : ℝ) ≤ 2*δ*N := by
    have h := card_union_le (bad false) (bad true)
    have hh : (ex.card : ℝ) ≤ (bad false).card + ((bad true).card : ℝ) := by exact_mod_cast h
    linarith only [hh,hsize false,hsize true]
  have hsub : ex ⊆ range N := union_subset (filter_subset ..) (filter_subset ..)
  have hgc : ∀ t ∈ good, ∀ s : Bool, ‖G.compressedOp j t s A‖ ≤ B := by
    intro t ht s
    obtain ⟨ht',hh⟩ := mem_sdiff.mp ht
    apply hok t ht' s
    intro he
    apply hh
    cases s
    · exact mem_union_left _ (mem_filter.mpr ⟨ht',he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht',he⟩)
  have hweight' (F : ℕ → ℂ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1) :
      ∑ t ∈ good, ‖G.testVector t F‖ ^ 2 ≤ G.M * (2*N*G.S) :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset) (by intros; positivity)).trans
      (G.test_squared_sum j F hF hweight)
  have hs : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hu := hweight' (fun n => star (f n)) (by simpa using hf)
  have hv := hweight' g hg
  have good_bound : ‖∑ t ∈ good, G.blockForm j t a f g‖ ≤ B * (G.M * (2*N*G.S)) := by
    refine (G.good_forward_test j A _ _ good hB hgc).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact (mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt hv) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have bad_bound : ‖∑ t ∈ ex, G.blockForm j t a f g‖ ≤ (2*δ*N)*(G.L*(G.M*D)) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _t ∈ ex, G.L*(G.M*D) := sum_le_sum fun t _ => G.blockForm_norm j t a f g hL.le hrow
      _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (by positivity)
  have total := norm_add_le (∑ t ∈ good, G.blockForm j t a f g) (∑ t ∈ ex, G.blockForm j t a f g)
  rw [sum_sdiff hsub] at total
  have htotal := total.trans (add_le_add good_bound bad_bound)
  have hp := G.block_prefix_error j a f g hL hM hN hR hD hrow hTf
  let Z := (((G.L * G.M * N : ℝ) : ℂ))⁻¹ * (∑ t ∈ range N, G.blockForm j t a f g)
  have hnorm : ‖Z‖ ≤ 2*G.S*B/G.L + D*(2*δ) := by
    dsimp only [Z]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact htotal.trans_eq (by field_simp)
  apply (norm_le_insert' (G.binCorrelation j a f g true) Z).trans
  change ‖Z - G.binCorrelation j a f g true‖ ≤ D * (R/G.M + 2*(G.M : ℝ)/N + 1/G.T j) at hp
  rw [norm_sub_rev] at hp
  rw [mul_add]
  exact (add_le_add hnorm hp).trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data
