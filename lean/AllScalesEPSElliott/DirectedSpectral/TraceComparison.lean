import AllScalesEPSElliott.DirectedSpectral.HermitianSplit
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! The oriented nonbacktracking power expands into pairs of words. After the
finite residue expectation, deterministic phases have norm at most one. The
resulting bound sums the absolute expectations of the unphased words.

OpenAI 007, §04, Theorem `q:trace`, bounds the scalar moment for the supplies
of §01 with fixed shift and modulus. Its proof takes absolute values per word
after the finite-law comparison and counts the surviving terms in §§05–06.
Stage 1 needs that count uniformly for the truncated supplies and growing
modulus. The four-site calculation below distinguishes the two estimates.

Source: openai/math at 231fff3d84657fd4e36282e32c099d048bbe6b68,
`preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/04-paths-trace.tex`. -/

namespace AllScalesEPSElliott.DirectedSpectral

def forkEdge (label : Fin 2) (phase : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if label = 0 then !![0, 1, 1, 0; 1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  else !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, phase; 0, 1, phase, 0]

def forkNB (phase : ℤ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℤ :=
  fun i j => if i.1 = j.1 then 0 else forkEdge j.1 phase i.2 j.2

def forkMoment (phase : ℤ) : ℤ :=
  ∑ i, ∑ j, ((forkNB phase ^ 2) i j) ^ 2

/-- Two real symmetric, zero-diagonal labels. Changing a unit sign on the second
label's length-one edges preserves every absolute entry, but raises the squared
Hilbert--Schmidt norm of the second nonbacktracking power from zero to eight.
The two intermediate sites of the length-two walk have opposite signs initially. -/
theorem scalar_trace_comparison_counterexample :
    (∀ (l : Fin 2) i j, forkEdge l (-1) i j = forkEdge l (-1) j i ∧
      forkEdge l 1 i j = forkEdge l 1 j i) ∧
    (∀ l : Fin 2, ∀ i j, forkEdge l 1 i j =
      (if l = 1 ∧ i.val.dist j.val = 1 then (-1 : ℤ) else 1) * forkEdge l (-1) i j) ∧
    (∀ l : Fin 2, ∀ i, forkEdge l 1 i i = 0) ∧ forkMoment (-1) = 0 ∧ forkMoment 1 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l i j
    fin_cases l <;> fin_cases i <;> fin_cases j <;> decide +kernel
  · intro l i j
    fin_cases l <;> fin_cases i <;> fin_cases j <;> decide +kernel
  · intro l i
    fin_cases l <;> fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable section
open Finset

/-- A single oriented edge type in the nonbacktracking block matrix. The
copy index on the arrival side specifies the label of the step. -/
def nbStep {Label Site : Type*} [DecidableEq Label] (label : Label)
    (edge : Matrix Site Site ℂ) : Matrix (Label × Site) (Label × Site) ℂ :=
  fun i j => if i.1 ≠ j.1 ∧ j.1 = label then edge i.2 j.2 else 0

/-- Ordered product along a word in edge types, including the empty word. -/
def wordOperator {E I : Type*} [DecidableEq I] [Fintype I]
    (B : E → Matrix I I ℂ) {k : ℕ} (w : Fin k → E) : Matrix I I ℂ :=
  (List.ofFn (fun j => B (w j))).prod

theorem weighted_matrix_power {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (a : E → ℂ) (B : E → Matrix I I ℂ) (k : ℕ) :
    (∑ e, a e • B e)^k = ∑ w : Fin k → E, (∏ j, a (w j)) • wordOperator B w := by
  classical
  induction k with
  | zero => simp [wordOperator]
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (k+1) => E)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      wordOperator, List.ofFn_succ, List.prod_cons, sum_mul, mul_sum, smul_mul_smul_comm]
    rw [sum_comm]

/-- The square of the unnormalized Hilbert–Schmidt norm. -/
def hsSquared {I : Type*} [Fintype I] (H : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, ‖H i j‖^2

private theorem entry_majorant {W S : Type*} [Fintype W] (samples : Finset S)
    (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (a : W → ℂ) (ha : ∀ w, ‖a w‖ ≤ 1) (b : S → W → ℂ) :
    (∑ s ∈ samples, μ s * ‖∑ w, a w * b s w‖^2) ≤
      ∑ w, ∑ v, ‖∑ s ∈ samples, (μ s : ℂ) * (b s w * star (b s v))‖ := by
  let z (s : S) := ∑ w, a w * b s w
  have pos : 0 ≤ ∑ s ∈ samples, μ s * ‖z s‖^2 :=
    sum_nonneg fun s hs => mul_nonneg (hμ s hs) (sq_nonneg _)
  have hid (s : S) : ((μ s * ‖z s‖^2 : ℝ) : ℂ) =
      ∑ w, ∑ v, (a w * star (a v)) * ((μ s : ℂ) * (b s w * star (b s v))) := by
    rw [Complex.sq_norm, Complex.ofReal_mul, ← Complex.mul_conj]
    simp only [z, map_sum]
    simp only [sum_mul, mul_sum, map_mul, Complex.star_def]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro v _
    ring
  have heq : ((∑ s ∈ samples, μ s * ‖z s‖^2 : ℝ) : ℂ) =
      ∑ w, ∑ v, (a w * star (a v)) * (∑ s ∈ samples, (μ s : ℂ) * (b s w * star (b s v))) := by
    rw [Complex.ofReal_sum]
    simp_rw [hid]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_comm]
    simp_rw [mul_sum]
  change (∑ s ∈ samples, μ s * ‖z s‖^2) ≤ _
  rw [← abs_of_nonneg pos, ← Real.norm_eq_abs, ← Complex.norm_real, heq]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro w _
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro v _
  rw [Complex.norm_mul, Complex.norm_mul, Complex.star_def, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (ha w)).trans (ha v))

/-- A finite residue expectation of the actual matrix moment is bounded by
the absolute word expectations. Edge types may include label, padding, and
orientation. The same phase is used in every residue draw. -/
theorem weighted_hs_word_bound {E I S : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (samples : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (a : E → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (B : S → E → Matrix I I ℂ) (k : ℕ) :
    (∑ s ∈ samples, μ s * hsSquared ((∑ e, a e • B s e)^k)) ≤
      ∑ i, ∑ j, ∑ w : Fin k → E, ∑ v : Fin k → E,
        ‖∑ s ∈ samples, (μ s : ℂ) *
          (wordOperator (B s) w i j * star (wordOperator (B s) v i j))‖ := by
  classical
  simp_rw [hsSquared, weighted_matrix_power, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  exact entry_majorant samples μ hμ _ (fun w => norm_word_phase_le_one univ _
    (fun v _ => ha (w v))) (fun s w => wordOperator (B s) w i j)

/-- Splitting each label's directed edges into separately recorded orientations
makes every closed-word coefficient independent of the residue sample. -/
def orientedNB {Label Site E : Type*} [DecidableEq Label]
    (label : E → Label) (U : E → Matrix Site Site ℂ) :
    E ⊕ E → Matrix (Label × Site) (Label × Site) ℂ :=
  Sum.elim (fun e => nbStep (label e) (U e)) (fun e => nbStep (label e) (U e).conjTranspose)

def orientedPhase {E : Type*} (minus : Bool) (a : E → ℂ) : E ⊕ E → ℂ :=
  Sum.elim (fun e => if minus then Complex.I * a e else a e)
    (fun e => if minus then -Complex.I * star (a e) else star (a e))

theorem oriented_nb_entries {Label Site E : Type*} [DecidableEq Label] [Fintype E]
    (label : E → Label) (U : E → Matrix Site Site ℂ) (minus : Bool) (a : E → ℂ)
    (i j : Label × Site) :
    (∑ e, orientedPhase minus a e • orientedNB label U e) i j =
    if i.1 = j.1 then 0 else
      ∑ e, if j.1 = label e then
        (if minus then minusPart (a e • U e) else plusPart (a e • U e)) i.2 j.2 else 0 := by
  classical
  simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, orientedPhase, orientedNB, Sum.elim_inl, Sum.elim_inr, nbStep]
  by_cases heq : i.1 = j.1
  · simp [heq]
  · simp only [heq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hl : j.1 = label e
    · cases minus <;> simp [hl,plusPart,minusPart,Matrix.conjTranspose_apply,
          Matrix.smul_apply, smul_eq_mul, mul_comm]
      ring
    · simp [hl]

theorem nonbacktracking_hs_word_bound {Label Site E S : Type*}
    [Fintype Label] [DecidableEq Label] [Fintype Site] [DecidableEq Site] [Fintype E]
    (samples : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ samples, 0 ≤ μ s)
    (label : E → Label) (U : S → E → Matrix Site Site ℂ)
    (minus : Bool) (a : E → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (k : ℕ) :
    (∑ s ∈ samples, μ s * hsSquared ((∑ e, orientedPhase minus a e • orientedNB label (U s) e)^k)) ≤
      ∑ i, ∑ j, ∑ w : Fin k → E ⊕ E, ∑ v : Fin k → E ⊕ E,
        ‖∑ s ∈ samples, (μ s : ℂ) * (wordOperator (orientedNB label (U s)) w i j *
          star (wordOperator (orientedNB label (U s)) v i j))‖ := by
  apply weighted_hs_word_bound _ _ hμ
  intro e
  cases e with
  | inl e => cases minus <;> simpa [orientedPhase, Complex.norm_mul] using ha e
  | inr e => cases minus <;> simpa [orientedPhase, Complex.star_def, Complex.norm_mul, Complex.norm_conj] using ha e

/-- The centered divisibility factors themselves can have negative word
expectations. Two different prescribed residues for one prime give −1/p². -/
theorem distinct_residue_centered_expectation {p : ℕ} (hp : p.Prime) (a b : Fin p) (hab : a ≠ b) :
    (∑ r : Fin p, ((if r = a then (1:ℝ) else 0) - (p:ℝ)⁻¹) *
      ((if r = b then (1:ℝ) else 0) - (p:ℝ)⁻¹)) / p = -1/(p:ℝ)^2 := by
  classical
  let f (v r : Fin p) : ℝ := if r = v then 1 else 0
  have h (r : Fin p) : (f a r - (p:ℝ)⁻¹) * (f b r - (p:ℝ)⁻¹) =
      (p:ℝ)⁻¹^2 - f a r * (p:ℝ)⁻¹ - f b r * (p:ℝ)⁻¹ := by
    by_cases ha : r = a <;> by_cases hb : r = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals
      simp [f,ha,hb,hab,Ne.symm hab]
      ring
  change (∑ r : Fin p, (f a r - _) * (f b r - _)) / _ = _
  simp only [h, sum_sub_distrib, ← sum_mul, f, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

/-- A large eigenvalue forces a large Hilbert–Schmidt moment, including for
the generally nonnormal nonbacktracking operator. -/
theorem eigenvalue_hs_moment {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (v : I → ℂ) (hv : v ≠ 0) (z : ℂ)
    (he : H.mulVec v = z • v) (k : ℕ) : ‖z‖^(2*k) ≤ hsSquared (H^k) := by
  classical
  have hpow (n : ℕ) : (H^n).mulVec v = z^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he, smul_smul, pow_succ]
  let V := ∑ i, ‖v i‖^2
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hV : 0 < V := sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
  apply (le_of_mul_le_mul_right _ hV)
  rw [hsSquared, sum_mul]
  change _ ≤ ∑ i, (∑ j, ‖(H^k) i j‖^2)*V
  change _ * (∑ i, ‖v i‖^2) ≤ _
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have heq : (H^k).mulVec v i = z^k*v i := congrFun (hpow k) i
  have hnorm : ‖(H^k).mulVec v i‖ ≤ ∑ j, ‖(H^k) i j‖*‖v j‖ := by
    simpa only [Matrix.mulVec, dotProduct, Complex.norm_mul] using
      (norm_sum_le (s:=univ) (f:=fun j => (H^k) i j * v j))
  have hs := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖(H^k) i j‖) (fun j => ‖v j‖))
  rw [heq, Complex.norm_mul, Complex.norm_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2] at hs
  exact hs

open scoped Classical in
/-- Weighted Markov bound for origins whose matrix has any large eigenvalue.
The input is the real Hilbert–Schmidt moment of the actual operator. -/
theorem large_eigenvalue_origins {I S : Type*} [Fintype I] [DecidableEq I]
    (origins : Finset S) (μ : S → ℝ) (hμ : ∀ s ∈ origins, 0 ≤ μ s)
    (H : S → Matrix I I ℂ) (k : ℕ) (T B : ℝ) (hT : 0 < T)
    (hB : ∑ s ∈ origins, μ s * hsSquared ((H s)^k) ≤ B) :
    ∑ s ∈ origins with (∃ z : ℂ, T ≤ ‖z‖ ∧ ∃ v : I → ℂ, v ≠ 0 ∧ (H s).mulVec v = z • v), μ s
      ≤ B / T^(2*k) := by
  classical
  rw [le_div_iff₀ (pow_pos hT _), sum_mul]
  apply le_trans _ hB
  apply le_trans (sum_le_sum (g:=fun s => μ s * hsSquared ((H s)^k)) ?_)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro s hs _
    unfold hsSquared
    exact mul_nonneg (hμ s hs) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · intro s hs
    obtain ⟨hs', z, hz, v, hv, he⟩ := mem_filter.mp hs
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hT.le hz _).trans
      (eigenvalue_hs_moment (H s) v hv z he k)) (hμ s hs')

end

end AllScalesEPSElliott.DirectedSpectral
