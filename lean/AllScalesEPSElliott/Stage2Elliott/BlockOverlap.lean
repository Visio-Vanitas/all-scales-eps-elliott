import AllScalesEPSElliott.Stage2Elliott.BlockCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset DirectedSpectral
open scoped Classical
noncomputable section

private theorem block_sites (t M : ℕ) :
    stridedBlock t M 1 = (univ : Finset (Fin M)).image (fun i => blockSite t i.val) := by
  ext n
  simp only [stridedBlock, mem_image, mem_Icc, mul_one,mem_univ,true_and,blockSite]
  constructor
  · rintro ⟨v,⟨hv,hM⟩,rfl⟩
    exact ⟨⟨v-1,by omega⟩,by dsimp; omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,⟨by omega,by omega⟩,by omega⟩

private theorem block_sum {E : Type*} [AddCommMonoid E] (M N t : ℕ) (ht : t < N)
    (F : ℕ → E) :
    (∑ i : Fin M, F (blockSite t i.val)) =
      ∑ n ∈ Icc 1 (N+M), if n ∈ stridedBlock t M 1 then F n else 0 := by
  rw [← sum_filter]
  have hh : ((Icc 1 (N+M)).filter fun n => n ∈ stridedBlock t M 1) = stridedBlock t M 1 := by
    ext n
    refine mem_filter.trans ⟨And.right,fun hn => ⟨?_,hn⟩⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨_,hk'⟩ := mem_Icc.mp hk
    simp only [mul_one,mem_Icc]
    omega
  rw [hh, block_sites, sum_image]
  intro i _ k _ he
  exact Fin.ext (by dsimp [blockSite] at he; omega)

private theorem sum_positive_range {E : Type*} [AddCommMonoid E] (N : ℕ) (F : ℕ → E) :
    (∑ n ∈ Icc 1 N, F n) = ∑ k ∈ range N, F (k+1) := by
  rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

variable (G : Stage2Graph.Data)

theorem blockForm_sum (j N : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    (∑ t ∈ range N, G.blockForm j t a f g) =
      (G.L : ℂ) * ∑ k ∈ range (N + G.M), ∑ e ∈ G.binPairs j,
        (edgeMultiplicity N G.M 1 (k+1) (G.h*e.2*e.1) : ℝ) • G.retainedTerm j a f g (k+1) e := by
  simp_rw [G.blockForm_edges]
  rw [← mul_sum]
  congr 1
  have h (t : ℕ) (ht : t ∈ range N) :=
    block_sum G.M N t (mem_range.mp ht) (fun n =>
      ∑ e ∈ G.binPairs j, if G.arrival n e.1 e.2 ∈ stridedBlock t G.M 1 then
        G.retainedTerm j a f g n e else 0)
  rw [sum_congr rfl h]
  have heq (t n : ℕ) :
      (if n ∈ stridedBlock t G.M 1 then ∑ e ∈ G.binPairs j,
        if G.arrival n e.1 e.2 ∈ stridedBlock t G.M 1 then G.retainedTerm j a f g n e else 0 else 0) =
      ∑ e ∈ G.binPairs j, if n ∈ stridedBlock t G.M 1 ∧
        n + (G.h*e.2*e.1)*1 ∈ stridedBlock t G.M 1 then G.retainedTerm j a f g n e else 0 := by
    by_cases hn : n ∈ stridedBlock t G.M 1
    · simp only [hn,true_and,↓reduceIte,Nat.mul_one]
      rfl
    · simp [hn]
  simp_rw [heq]
  rw [sum_overlapping_blocks, sum_positive_range]
  simp [Nat.cast_smul_eq_nsmul]

theorem block_prefix_error (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) {R : ℕ} {D : ℝ}
    (hL : 0 < G.L) (hM : 0 < G.M) (hN : G.M ≤ ⌊G.T j⌋₊)
    (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D)
    (hT : 0 < G.T j) :
    let N := ⌊G.T j⌋₊
    ‖(((G.L * G.M * N : ℝ) : ℂ))⁻¹ * (∑ t ∈ range N, G.blockForm j t a f g) -
      G.binCorrelation j a f g true‖ ≤ D * (R/G.M + 2*(G.M : ℝ)/N + 1/G.T j) := by
  intro N
  let c (n : ℕ) (e : ℕ × ℕ) := if n = 0 then (0:ℂ) else G.retainedTerm j a f g n e
  have hc (n : ℕ) : ∑ e ∈ G.binPairs j, ‖c n e‖ ≤ D := by
    by_cases hn : n = 0
    · simpa [hn,c] using hD
    · simpa [hn,c] using hrow n (Nat.pos_of_ne_zero hn)
  have hp := prefix_comparison_norm (G.binPairs j) (fun e => G.h*e.2*e.1) c
    (N := N) (M := G.M) (h := 1) (by decide) hM (hM.trans_le hN)
    (by simpa using hN) hR hD hc (Nat.floor_le hT.le) (Nat.lt_floor_add_one _).le
  simp only [Nat.mul_one,c,Nat.succ_ne_zero, ↓reduceIte] at hp
  rw [G.blockForm_sum]
  have hL' : (G.L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : G.binCorrelation j a f g true = (G.T j)⁻¹ •
      ∑ k ∈ range N, ∑ e ∈ G.binPairs j, G.retainedTerm j a f g (k+1) e := by
    unfold binCorrelation
    rw [sum_positive_range]
    simp only [retainedTerm,true_and,ite_not,Complex.real_smul,Complex.ofReal_inv]
    rfl
  rw [he]
  convert hp using 3
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,← mul_assoc]
  congr 1
  field_simp

end
end AllScalesEPSElliott.Stage2Graph.Data
