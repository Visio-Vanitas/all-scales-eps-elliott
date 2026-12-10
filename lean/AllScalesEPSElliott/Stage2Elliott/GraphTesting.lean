import AllScalesEPSElliott.Stage2Elliott.GraphCompression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral WithLp
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def testVector (t : ℕ) (f : ℕ → ℂ) : EuclideanSpace ℂ (Fin G.M) := toLp 2 fun i =>
  let n := blockSite t i.val
  if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400 * log G.L then
    (sqrt (G.siteWeight n) : ℂ) * f n else 0

private theorem test_fixed (t : ℕ) (f : ℕ → ℂ) :
    cutoffOp (G.projectedSites t) (G.testVector t f) = G.testVector t f := by
  apply ofLp_injective
  funext i
  change (cutoffOp _ _ i) = _
  rw [cutoffOp_apply]
  by_cases h : i ∈ G.projectedSites t <;> simp [h,testVector]

theorem test_squared_sum (j : ℕ) (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (hweight : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S) :
    ∑ t ∈ range ⌊G.T j⌋₊, ‖G.testVector t f‖^2 ≤ G.M * (2 * (⌊G.T j⌋₊ : ℝ) * G.S) := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin G.M, 2 * (⌊G.T j⌋₊ : ℝ) * G.S := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (hweight i)
      apply sum_le_sum
      intro t _
      let n := blockSite t i.val
      have hn : 0 < n := Nat.succ_pos _
      have hw : 0 ≤ G.siteWeight n := by unfold siteWeight; positivity
      by_cases hq : (degree G.Q n : ℝ) ≤ 400 * log G.L
      · by_cases hP : i ∈ G.projectedSites t
        · have hf' := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
          simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
            mul_pow,sq_sqrt hw] using mul_le_mul_of_nonneg_left hf' hw
        · simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq] using hw
      · simp [testVector,← show n = blockSite t i.val from rfl,hq]
    _ = _ := by simp

def forwardSum (j t : ℕ) (a : G.binPairs j → ℂ) :=
  ∑ e, a e • G.forwardEdge j t e

def forwardOp (j t : ℕ) (a : G.binPairs j → ℂ) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M) (G.forwardSum j t a)

private theorem label_sum (j t : ℕ) (a : G.binPairs j → ℂ) (minus : Bool) :
    (∑ d, G.labelMatrix j t minus a d) =
      if minus then minusPart (G.forwardSum j t a) else plusPart (G.forwardSum j t a) := by
  unfold labelMatrix
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  cases minus <;> simp [forwardSum, plusPart, minusPart, Matrix.conjTranspose_sum,
    sum_add_distrib]
  rw [← Finset.smul_sum, sum_sub_distrib]

private theorem split_forward (j t : ℕ) (a : G.binPairs j → ℂ) :
    G.forwardOp j t a = (1/2 : ℂ) • ((∑ d, G.labelOp j t false a d) -
      Complex.I • ∑ d, G.labelOp j t true a d) := by
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M)
  have h := congrArg Φ (reconstruct_directed (G.forwardSum j t a))
  simp only [labelOp,← map_sum,G.label_sum, Bool.false_eq_true, ↓reduceIte]
  simp only [map_smul, map_sub] at h
  convert h using 1
  rfl

private theorem test_compress (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ) :
    inner ℂ (G.testVector t f) (G.compressedOp j t minus a (G.testVector t g)) =
    inner ℂ (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g)) := by
  simp only [compressedOp, mul_apply_eq_comp, G.test_fixed]
  have he := (cutoffOp_projection (G.projectedSites t)).isSelfAdjoint.isSymmetric
    (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g))
  exact he.symm.trans (congrArg (fun x => inner ℂ x _) (G.test_fixed t f))

theorem good_forward_test (j : ℕ) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ)
    (s : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hok : ∀ t ∈ s, ∀ minus, ‖G.compressedOp j t minus a‖ ≤ B) :
    ‖∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))‖ ≤
      B * (sqrt (∑ t ∈ s, ‖G.testVector t f‖ ^ 2) * sqrt (∑ t ∈ s, ‖G.testVector t g‖^2)) := by
  let F (minus : Bool) := ∑ t ∈ s, inner ℂ (G.testVector t f)
    (G.compressedOp j t minus a (G.testVector t g))
  have bound minus := two_vector_block_test s (fun t => G.compressedOp j t minus a)
    (fun t => G.testVector t f) (fun t => G.testVector t g) hB (fun t ht => hok t ht minus)
  have heq : (∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))) =
      (1/2 : ℂ) * (F false - Complex.I * F true) := by
    simp only [F, G.test_compress, mul_sub, mul_sum, ← sum_sub_distrib, G.split_forward,
      smul_apply, sub_apply, inner_smul_right, inner_sub_right]
  rw [heq,norm_mul]
  have hs := norm_sub_le (F false) (Complex.I * F true)
  rw [norm_mul,Complex.norm_I,one_mul] at hs
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  linarith only [hs,show ‖F false‖ ≤ _ from bound false,show ‖F true‖ ≤ _ from bound true]

end
end AllScalesEPSElliott.Stage2Graph.Data
