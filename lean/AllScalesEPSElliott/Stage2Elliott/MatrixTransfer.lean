import AllScalesEPSElliott.DirectedSpectral.NoncommutingTransfer
import AllScalesEPSElliott.DirectedSpectral.WeightedSchurAndBlocks
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Operator.Banach

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.DirectedSpectral

open Finset WithLp
open scoped NNReal ENNReal
noncomputable section

variable {I D : Type*}

private def flatten (v : D → EuclideanSpace ℂ I) (p : D × I) : ℂ := v p.1 p.2

private theorem flatten_injective : Function.Injective (flatten (I := I) (D := D)) := by
  intro v w h
  funext i
  apply WithLp.ofLp_injective
  funext j
  exact congrFun h (i,j)

variable [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- The direct sum of label-indexed block spaces and the product-indexed trace
matrix give the same nonbacktracking action, coordinate by coordinate. -/
private theorem flatten_nb (H : Matrix (D × I) (D × I) ℂ) (B : D → Matrix I I ℂ)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else B q.1 p.2 q.2)
    (v : D → EuclideanSpace ℂ I) :
    flatten (nonbacktrackingOp (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B i)) v) =
      H.mulVec (flatten v) := by
  funext ⟨i,j⟩
  have h : nonbacktrackingOp (fun d => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d)) v i =
      ∑ d ∈ univ.erase i, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d) (v d) := by
    simp [nonbacktrackingOp, LinearMap.sum_apply]
  change (ofLp (nonbacktrackingOp _ v i)) j = _
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hH, ite_mul, zero_mul,
    flatten, WithLp.ofLp_sum, Finset.sum_apply, Matrix.ofLp_toEuclideanCLM]
  have hh : univ.erase i = univ.filter (fun d : D => i ≠ d) := by ext d; simp [ne_comm]
  rw [hh, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases he : i = d <;> simp [he]

theorem matrix_nb_radius_le (H : Matrix (D × I) (D × I) ℂ) (B : D → Matrix I I ℂ)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else B q.1 p.2 q.2)
    (T : ℝ≥0) (hgood : ∀ z : ℂ, ∀ v : D × I → ℂ, v ≠ 0 →
      H.mulVec v = z • v → ‖z‖ ≤ (T : ℝ)) :
    spectralRadius ℂ (nonbacktrackingOp fun d => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d)) ≤ (T : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, ContinuousLinearMap.spectrum_eq]
  refine iSup₂_le fun z hz => ENNReal.coe_le_coe.mpr ?_
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  apply (show ‖z‖ ≤ (T : ℝ) → ‖z‖₊ ≤ T from fun h => h)
  apply hgood z (flatten v)
  · exact fun h => hv.2 (flatten_injective (h.trans (show (0 : D × I → ℂ) = flatten 0 from rfl)))
  · rw [← flatten_nb H B hH v]
    exact congrArg flatten hv.apply_eq_smul

theorem matrix_schur_opNorm_le (A : Matrix I I ℂ) (w b : I → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, b i ≤ a)
    (hsym : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → b i = b j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * w j ≤ b i * w i) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  have h := weighted_schur_sq univ A w b (ofLp x) (fun i _ => hw i)
    (fun i _ => hb i) (fun i _ j _ => hsym i j) (fun i _ j _ => hlevel i j) (fun i _ => hrow i)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  change (∑ i, ‖A.mulVec (ofLp x) i‖ ^ 2) ≤ _
  exact h.trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hb i) (hc i) 2) (sq_nonneg _)))

/-- The coordinate cutoff used after the trace estimate. -/
def cutoffOp (s : Finset I) : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (Matrix.diagonal fun i => if i ∈ s then 1 else 0)

theorem cutoffOp_apply (s : Finset I) (v : EuclideanSpace ℂ I) (i : I) :
    cutoffOp s v i = if i ∈ s then v i else 0 := by
  change ((Matrix.diagonal _).mulVec (ofLp v)) i = _
  rw [Matrix.mulVec_diagonal]
  split <;> simp_all

theorem cutoffOp_projection (s : Finset I) : IsStarProjection (cutoffOp s) := by
  apply IsStarProjection.map
  constructor
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp_all
  · change (Matrix.diagonal _).conjTranspose = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split <;> simp_all

/-- Convert the arithmetic Schur and degree inequalities and the finite-matrix
eigenvalue test into the compressed Hilbert-space norm in q:noncommuting. -/
theorem matrix_compression_of_rows (A : D → Matrix I I ℂ) (s : Finset I)
    (H : Matrix (D × I) (D × I) ℂ) (m : ℝ≥0)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else A q.1 p.2 q.2)
    (he : ∀ z : ℂ, ∀ v : D × I → ℂ, v ≠ 0 → H.mulVec v = z • v → ‖z‖ ≤ (m : ℝ))
    (hself : ∀ d, (A d).IsHermitian) (w : I → ℝ) (b : D → I → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ d i, 0 ≤ b d i) (hm : ∀ d i, b d i ≤ m)
    (hlevel : ∀ d i j, A d i j ≠ 0 → b d i = b d j)
    (hrow : ∀ d i, ∑ j, ‖A d i j‖ * w j ≤ b d i * w i)
    (hdeg : ∀ i ∈ s, ∑ d, (b d i)^2 ≤ (m : ℝ)^2) :
    ‖cutoffOp s * (∑ d, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (A d)) * cutoffOp s‖ ≤
      3 * (m : ℝ) := by
  have hsym d i j : ‖A d i j‖ = ‖A d j i‖ := by
    conv_lhs => rw [← (hself d).eq]
    simp
  apply noncommuting_transfer_bound _ (fun d => (hself d).isSelfAdjoint.map _) _
    (cutoffOp_projection s) m (fun d => matrix_schur_opNorm_le _ _ _ m.coe_nonneg hw
      (hb d) (hm d) (hsym d) (hlevel d) (hrow d)) _ (matrix_nb_radius_le H A hH m he)
  intro x hx
  have hs := sum_weighted_schur_sq univ univ A w b (ofLp x)
    (fun i _ => hw i) (fun d _ i _ => hb d i)
    (fun d _ i _ j _ => hsym d i j) (fun d _ i _ j _ => hlevel d i j)
    (fun d _ i _ => hrow d i) (B := (m : ℝ)^2) (fun i _ hi => hdeg i (by
      by_contra hn
      apply hi
      calc
        x i = (cutoffOp s x) i := congrArg (fun v : EuclideanSpace ℂ I => v i) hx.symm
        _ = 0 := by rw [cutoffOp_apply, ite_eq_right hn]))
  simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  exact hs

end
end AllScalesEPSElliott.DirectedSpectral
