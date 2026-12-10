import AllScalesEPSElliott.Stage2Elliott.GraphRowsEdges
import AllScalesEPSElliott.DirectedSpectral.WeightedSchurAndBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset Real
open scoped Classical
noncomputable section

def labelMatrix (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (d : G.D) : Matrix (Fin G.M) (Fin G.M) ℂ :=
  ∑ e, if G.label j e = d then
      (if minus then minusPart (a e • G.forwardEdge j t e) else plusPart (a e • G.forwardEdge j t e))
    else 0

def level (G : Stage2Graph.Data) (t : ℕ) (d : G.D) (i : Fin G.M) : ℝ :=
  2*G.K*|centered d (blockSite t i.val)|

def schurWeight (G : Stage2Graph.Data) (t : ℕ) (i : Fin G.M) : ℝ :=
  sqrt (G.siteWeight (blockSite t i.val))

private theorem split_entry_bound {ι : Type*} (U : Matrix ι ι ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (minus : Bool) (i k : ι) :
    ‖(if minus then minusPart (z • U) else plusPart (z • U)) i k‖ ≤ ‖U i k‖ + ‖U k i‖ := by
  have H : ‖(z • U) i k‖ + ‖(z • U).conjTranspose i k‖ ≤ ‖U i k‖ + ‖U k i‖ := by
    simpa [Matrix.conjTranspose_apply, Matrix.smul_apply,norm_mul] using
      add_le_add (mul_le_of_le_one_left (norm_nonneg _) hz : ‖z‖*‖U i k‖ ≤ _)
        (mul_le_of_le_one_left (norm_nonneg _) hz : ‖z‖*‖U k i‖ ≤ _)
  cases minus
  · exact (norm_add_le _ _).trans H
  · simpa only [↓reduceIte,minusPart,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_I,one_mul,
      Matrix.sub_apply] using (norm_sub_le ((z • U) i k) ((z • U).conjTranspose i k)).trans H

theorem labelMatrix_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (d : G.D) (i : Fin G.M) :
    ∑ k, ‖G.labelMatrix j t minus a d i k‖ * G.schurWeight t k ≤
      G.level t d i * G.schurWeight t i := by
  let B (e : G.binPairs j) := if G.label j e = d then
      (if minus then minusPart (a e • G.forwardEdge j t e) else plusPart (a e • G.forwardEdge j t e))
    else 0
  let n := blockSite t i.val
  have hw (k : Fin G.M) : 0 ≤ G.schurWeight t k := sqrt_nonneg _
  have hW := G.siteWeight_pos n
  have eBound (e : G.binPairs j) : ∑ k, ‖B e i k‖ * G.schurWeight t k ≤
      2*(G.rowPadding j d n e.val * |centered d n| * G.schurWeight t i) := by
    by_cases he : G.label j e = d
    · have hd : e.val.1 = d.val := congrArg Subtype.val he
      simp only [B,he,↓reduceIte]
      calc
        _ ≤ ∑ k, (‖G.forwardEdge j t e i k‖ + ‖G.forwardEdge j t e k i‖) * G.schurWeight t k :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (split_entry_bound _ _ (ha e) minus i k) (hw k)
        _ ≤ _ := by
          simp_rw [add_mul,sum_add_distrib]
          have hf := G.edge_orientation_row hA j t e i false
          have hb := G.edge_orientation_row hA j t e i true
          change (∑ k, ‖G.forwardEdge j t e i k‖*G.schurWeight t k) ≤
            G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * G.schurWeight t i at hf
          change (∑ k, ‖G.forwardEdge j t e k i‖*G.schurWeight t k) ≤
            G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * G.schurWeight t i at hb
          rw [hd] at hf hb
          linarith only [hf,hb]
    · have hd : e.val.1 ≠ d.val := fun hh => he (Subtype.ext hh)
      simp [B,he,rowPadding,hd]
  change (∑ k, ‖(∑ e, B e) i k‖ * G.schurWeight t k) ≤ _
  simp only [Matrix.sum_apply]
  calc
    _ ≤ ∑ k, (∑ e, ‖B e i k‖) * G.schurWeight t k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (norm_sum_le ..) (hw k)
    _ = ∑ e, ∑ k, ‖B e i k‖*G.schurWeight t k := by simp_rw [sum_mul]; rw [sum_comm]
    _ ≤ _ := (sum_le_sum (fun e _ => eBound e)).trans (by
      rw [← mul_sum,← sum_mul,← sum_mul,sum_coe_sort]
      have hp := G.rowPadding_sum hA j d n
      change _ ≤ (2*G.K*|centered d n|) * G.schurWeight t i
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (abs_nonneg (centered d n))) (hw i)])

theorem labelMatrix_level (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (d : G.D) (i k : Fin G.M)
    (h : G.labelMatrix j t minus a d i k ≠ 0) : G.level t d i = G.level t d k := by
  by_contra hh
  apply h
  simp only [labelMatrix,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  by_cases he : G.label j e = d
  · have hd : e.val.1 = d.val := congrArg Subtype.val he
    have heq (i k : Fin G.M) (H : G.forwardEdge j t e i k ≠ 0) : G.level t d i = G.level t d k := by
      have he' := (G.forward_edge_active H).1
      unfold level
      rw [he',← hd,G.centered_at_arrival]
    have hf : G.forwardEdge j t e i k = 0 := by_contra fun hn => hh (heq i k hn)
    have hr : G.forwardEdge j t e k i = 0 := by_contra fun hn => hh (heq k i hn).symm
    cases minus <;> simp [he,minusPart,plusPart,Matrix.conjTranspose_apply,hf,hr]
  · simp [he]

theorem level_le (G : Stage2Graph.Data) (t : ℕ) (d : G.D) (i : Fin G.M) :
    G.level t d i ≤ 2*G.K := mul_le_of_le_one_right (by unfold K; positivity) (abs_centered_le_one ..)

theorem level_sum_sq (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (t : ℕ) (i : Fin G.M) (hi : (degree G.P (blockSite t i.val):ℝ) ≤ 6*G.W*G.J) :
    ∑ d : G.D, (G.level t d i)^2 ≤ (2*G.K)^2*(8*G.W)^G.J := by
  simp only [level,mul_pow,sq_abs,← mul_sum]
  rw [sum_coe_sort G.D (fun d => (centered d (blockSite t i.val))^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_pow] using G.centered_sq_degree ha hW _ hi

end
end AllScalesEPSElliott.Stage2Graph.Data
