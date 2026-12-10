import AllScalesEPSElliott.Stage2Elliott.DirectedGraphCorrelation
import AllScalesEPSElliott.Stage2Elliott.GraphRows
import AllScalesEPSElliott.Stage2Elliott.MatrixTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical NNReal
noncomputable section

variable (G : Stage2Graph.Data)

def projectedSites (t : ℕ) := (univ : Finset (Fin G.M)).filter fun i =>
  (degree G.P (blockSite t i.val) : ℝ) ≤ 6 * G.W * G.J

def labelOp (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (d : G.D) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M) (G.labelMatrix j t minus a d)

def compressedOp (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) :=
  cutoffOp (G.projectedSites t) * (∑ d, G.labelOp j t minus a d) * cutoffOp (G.projectedSites t)

theorem phasedNB_blocks (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (p q) :
    G.phasedNB j t minus a p q =
      if p.1 = q.1 then 0 else G.labelMatrix j t minus a q.1 p.2 q.2 := by
  rw [phasedNB, oriented_nb_entries]
  split
  · rfl
  · simp only [labelMatrix,Matrix.sum_apply]
    apply sum_congr rfl
    intro e _
    by_cases he : G.label j e = q.1
    · cases minus <;> simp [he]
    · cases minus <;> simp [he,Ne.symm he]

private theorem label_hermitian (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (d : G.D) :
    (G.labelMatrix j t minus a d).IsHermitian := by
  apply isSelfAdjoint_sum
  intro e _
  by_cases he : G.label j e = d
  · cases minus
    · simpa only [he, ↓reduceIte, Bool.false_eq_true] using
        (plusPart_isHermitian (a e • G.forwardEdge j t e)).isSelfAdjoint
    · simpa only [he, ↓reduceIte] using
        (minusPart_isHermitian (a e • G.forwardEdge j t e)).isSelfAdjoint
  · simp [he]

def exceptional (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (T : ℝ) : Prop :=
  ∃ z : ℂ, T ≤ ‖z‖ ∧ ∃ v, v ≠ 0 ∧ (G.phasedNB j t minus a).mulVec v = z • v

theorem compressedOp_le (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (m : ℝ≥0) (hreg : ¬G.exceptional j t minus a m)
    (w : Fin G.M → ℝ) (b : G.D → Fin G.M → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ d i, 0 ≤ b d i) (hm : ∀ d i, b d i ≤ m)
    (hlevel : ∀ d i i', G.labelMatrix j t minus a d i i' ≠ 0 → b d i = b d i')
    (hrow : ∀ d i, ∑ i', ‖G.labelMatrix j t minus a d i i'‖ * w i' ≤ b d i * w i)
    (hdeg : ∀ i ∈ G.projectedSites t, ∑ d, (b d i)^2 ≤ (m : ℝ)^2) :
    ‖G.compressedOp j t minus a‖ ≤ 3 * (m : ℝ) := by
  apply matrix_compression_of_rows _ _ (G.phasedNB j t minus a) m
    (G.phasedNB_blocks j t minus a) _ (G.label_hermitian j t minus a) w b hw hb hm hlevel hrow hdeg
  intro z v hv he
  exact le_of_lt (lt_of_not_ge fun hz => hreg ⟨z,hz,v,hv,he⟩)

theorem exceptional_fraction (j : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (ha : ∀ e, ‖a e‖ ≤ 1) {R : ℝ} (hR : 0 < R) (hm : G.wordMoment j ≤ R^(2*⌊G.L⌋₊)) :
    (∑ _t ∈ (range ⌊G.T j⌋₊).filter (fun t => G.exceptional j t minus a (exp 1 * R)),
      (⌊G.T j⌋₊ : ℝ)⁻¹) ≤ exp (-(2*⌊G.L⌋₊ : ℕ) : ℝ) := by
  have h := G.exceptional_block_mass j minus a ha (T := exp 1 * R) (by positivity) hm
  have he : R/(exp 1 * R) = exp (-1) := by rw [exp_neg]; field_simp
  rw [he, ← exp_nat_mul] at h
  simp only [mul_neg, mul_one] at h
  convert h using 1
  congr 1

end
end AllScalesEPSElliott.Stage2Graph.Data
