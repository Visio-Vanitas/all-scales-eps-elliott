import Conjectures.Erdos.EpsOai007TruncatedSiteWeight

namespace EpsOai007Trace

open Finset
open scoped Classical

section DeterministicSteps

variable {V E S : Type*} [Fintype V] [DecidableEq V]

def wordEnd (next : E → S → S) : List E → S → S
  | [], x => x
  | e :: w, x => wordEnd next w (next e x)

def inBlock (embed : V → S) (next : E → S → S) : List E → S → Prop
  | [], _ => True
  | e :: w, x => next e x ∈ Set.range embed ∧ inBlock embed next w (next e x)

def wordWeight (next : E → S → S) (weight : E → S → ℝ) : List E → S → ℝ
  | [], _ => 1
  | e :: w, x => weight e x * wordWeight next weight w (next e x)

noncomputable def stepMatrix (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (e : E) : Matrix V V ℂ := by
  classical
  exact fun x y => if next e (embed x) = embed y then (weight e (embed x) : ℂ) else 0

omit [Fintype V] [DecidableEq V] in
theorem wordEnd_mem_range (embed : V → S) (next : E → S → S) (w : List E) (x : S)
    (hx : x ∈ Set.range embed) (hw : inBlock embed next w x) :
    wordEnd next w x ∈ Set.range embed := by
  induction w generalizing x with
  | nil => exact hx
  | cons e w ih => exact ih (next e x) hw.1 hw.2

theorem wordMatrix_apply (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (w : List E) (x y : V) :
    (w.map (stepMatrix embed next weight)).prod x y =
      if inBlock embed next w (embed x) ∧ wordEnd next w (embed x) = embed y
      then (wordWeight next weight w (embed x) : ℂ) else 0 := by
  classical
  induction w generalizing x with
  | nil => simp [Matrix.one_apply, wordEnd, wordWeight, inBlock, hinj.eq_iff]
  | cons e w ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hnext : next e (embed x) ∈ Set.range embed
      · obtain ⟨z, hz⟩ := hnext
        have hs (a : V) : next e (embed x) = embed a ↔ z = a := by
          rw [← hz, hinj.eq_iff]
        simp only [stepMatrix, hs, ite_mul, zero_mul]
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte, ih, inBlock, ← hz, Set.mem_range_self, true_and,
            wordEnd, wordWeight, Complex.ofReal_mul, mul_ite, mul_zero]
        · intro a _ ha
          simp [ha.symm]
        · simp
      · have hz (a : V) : next e (embed x) ≠ embed a := fun ha => hnext ⟨a, ha.symm⟩
        simp [stepMatrix, hz, inBlock, hnext]

end DeterministicSteps

section Pairing

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]

noncomputable def closedPairAverage (embed : V → S) (next : E → S → S)
    (weight : ℕ → E → S → ℝ) (N : ℕ) (x : V) (w v : List E) : ℝ := by
  classical
  exact if inBlock embed next w (embed x) ∧ inBlock embed next v (embed x) ∧
        wordEnd next w (embed x) = wordEnd next v (embed x) then
    |∑ t ∈ range N, (N : ℝ)⁻¹ *
      (wordWeight next (weight t) w (embed x) * wordWeight next (weight t) v (embed x))|
  else 0

omit [Fintype E] in
theorem sum_wordMatrix_pair (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : ℕ → E → S → ℝ) (N : ℕ) (x : V) (w v : List E) :
    (∑ y : V, ‖∑ t ∈ range N, ((N : ℝ)⁻¹ : ℂ) *
      ((w.map (stepMatrix embed next (weight t))).prod x y *
        star ((v.map (stepMatrix embed next (weight t))).prod x y))‖) =
      closedPairAverage embed next weight N x w v := by
  classical
  simp only [wordMatrix_apply embed hinj]
  unfold closedPairAverage
  by_cases hp : inBlock embed next w (embed x) ∧ inBlock embed next v (embed x) ∧
      wordEnd next w (embed x) = wordEnd next v (embed x)
  · obtain ⟨z, hz⟩ := wordEnd_mem_range embed next w (embed x) ⟨x, rfl⟩ hp.1
    rw [ite_eq_left hp, Finset.sum_eq_single z]
    · have hw : inBlock embed next w (embed x) ∧ wordEnd next w (embed x) = embed z :=
        ⟨hp.1, hz.symm⟩
      have hv : inBlock embed next v (embed x) ∧ wordEnd next v (embed x) = embed z :=
        ⟨hp.2.1, hp.2.2.symm.trans hz.symm⟩
      simp only [ite_eq_left hw, ite_eq_left hv, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    · intro y _ hy
      have hw : ¬(inBlock embed next w (embed x) ∧ wordEnd next w (embed x) = embed y) :=
        fun h => hy (hinj (h.2.symm.trans hz.symm))
      simp [hw]
    · simp
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hw : inBlock embed next w (embed x) ∧ wordEnd next w (embed x) = embed y
    · have hv : ¬(inBlock embed next v (embed x) ∧ wordEnd next v (embed x) = embed y) :=
        fun h => hp ⟨hw.1, h.1, hw.2.trans h.2.symm⟩
      simp [hv]
    · simp [hw]

theorem wordMoment_eq_closedPairSum (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : ℕ → E → S → ℝ) (N k : ℕ) :
    (∑ x : V, ∑ y : V, ∑ w : Fin k → E, ∑ v : Fin k → E,
      ‖∑ t ∈ range N, ((N : ℝ)⁻¹ : ℂ) *
        (((List.ofFn w).map (stepMatrix embed next (weight t))).prod x y *
          star (((List.ofFn v).map (stepMatrix embed next (weight t))).prod x y))‖) =
      ∑ x : V, ∑ w : Fin k → E, ∑ v : Fin k → E,
        closedPairAverage embed next weight N x (List.ofFn w) (List.ofFn v) := by
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact sum_wordMatrix_pair embed hinj next weight N x (List.ofFn w) (List.ofFn v)

end Pairing

end EpsOai007Trace
