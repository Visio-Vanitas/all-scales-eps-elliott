import Conjectures.Erdos.EpsOai007WordwiseTrace.ProductMoments

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksColumnPaddingBridge
namespace TwoPointCorrelations

open Finset
open scoped Classical

def columnTupleAtNat {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : ℕ) : ℕ :=
  if hi : i < R then columnTuple w ⟨i, hi⟩ else 1

def columnForwardAtNat {R : ℕ} (forward : Fin R → Bool) (i : ℕ) : Bool :=
  if hi : i < R then forward ⟨i, hi⟩ else false

def actualColumnNext {J R : ℕ} {P : Fin J → Finset ℕ}
    (h : ℕ) (forward : Fin R → Bool) (w : ColumnPrimeAssignment J R P)
    (i : ℕ) (n : ℤ) (q : ℕ) : ℤ :=
  n + (SignedStep.mk (columnForwardAtNat forward i) (columnTupleAtNat w i) q).displacement h

lemma columnTupleAtNat_val {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) :
    columnTupleAtNat w i.val = columnTuple w i := by
  simp only [columnTupleAtNat, i.isLt, dite_true, Fin.eta]

lemma columnForwardAtNat_val {R : ℕ} (forward : Fin R → Bool) (i : Fin R) :
    columnForwardAtNat forward i.val = forward i := by
  simp only [columnForwardAtNat, i.isLt, dite_true, Fin.eta]

theorem retained_word_le_column {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (w : ColumnPrimeAssignment J (2 * k) P) (forward : Fin (2 * k) → Bool)
    (q : Fin (2 * k) → Q) (n : ℤ) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
      n (columnTupleWord w forward (fun i => (q i).val)) ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) n w q := by
  rw [retainedColumnPaddingWeight_eq_departure_product Q u _ g L K _ _ h n w forward q]
  · unfold columnTupleWord
    rw [scalarWalkProduct_ofFn]
    apply prod_le_prod₀
    · intro i _
      exact retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu _ _
    · intro i _
      simp only [columnTupleAtNat_val]
      exact retainedEdgeDeparture_le_atom Q u _ g L K _ h hL hu _ _
  · intro i z
    simp only [actualColumnNext, columnForwardAtNat_val, columnTupleAtNat_val]

noncomputable def columnCrudeCap {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) : ℝ :=
  ∏ i, L * crudePaddingWeight (a.2 i).val

lemma columnCrudeCap_nonneg {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    0 ≤ columnCrudeCap L a := by
  unfold columnCrudeCap crudePaddingWeight
  positivity

theorem columnCrudeCap_small {J R S T : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) (hST : S ≤ T) :
    columnCrudeCap L a * 2 ^ S ≤ crudeTraceWeight R T (fun i => (a.2 i).val) L 1 := by
  unfold crudeTraceWeight
  rw [one_mul, mul_comm (2 ^ T)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hST) (columnCrudeCap_nonneg L hL a)

theorem columnCrudeCap_exp {J R S : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L Cs : ℝ) (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hR : (R : ℝ) ≤ 2 * L)
    (hS : (S : ℝ) ≤ Cs * L * Real.log L)
    (hq : ∀ i, (((a.2 i).val).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    columnCrudeCap L a * 2 ^ S ≤ Real.exp ((Cs + 402) * L * (Real.log L) ^ 2) := by
  have hb := crudeTraceWeight_exp_bound R S (fun i => (a.2 i).val) L 1 0 Cs
    hL hlog hR hS (by norm_num) (by simp) hq
  simpa only [crudeTraceWeight, columnCrudeCap, one_mul, zero_add, mul_comm] using hb

end TwoPointCorrelations
end MWalksColumnPaddingBridge

section MWalksProhibitedWeightIndependence
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma squarefree_divisor_congr (Qp : Finset ℕ) (q : ℕ) (hq : Squarefree q)
    (hpool : q.primeFactors ⊆ Qp) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    (q : ℤ) ∣ n ↔ (q : ℤ) ∣ m := by
  rw [squarefree_divisor_iff q hq n, squarefree_divisor_iff q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hnm p (hpool hp)]

lemma paddingDensity_eq_of_prime_residues (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) (hg : g n = g m) :
    paddingDensity Q u eligible g n = paddingDensity Q u eligible g m := by
  unfold paddingDensity
  rw [hg]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [squarefree_divisor_congr Qp q (hsq q hq) (hpool q hq) n m hnm]

lemma retainedEdgeDeparture_eq_of_prime_residues (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (t : SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    retainedEdgeDeparture Q u eligible g L K extra h t n =
      retainedEdgeDeparture Q u eligible g L K extra h t m := by
  by_cases hq : t.padding ∈ Q
  · have hdiv := squarefree_divisor_congr Qp t.padding (hsq _ hq) (hpool _ hq) n m hnm
    have hshift : ∀ p ∈ Qp, ((n + t.displacement h : ℤ) : ZMod p) =
        ((m + t.displacement h : ℤ) : ZMod p) := by
      intro p hp
      simp only [Int.cast_add, hnm p hp]
    have hkeep (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
        integerEdgeKeep Q u (eligible t) g L K (extra t) n ↔
          integerEdgeKeep Q u (eligible t) g L K (extra t) m := by
      unfold integerEdgeKeep
      rw [paddingDensity_eq_of_prime_residues Qp Q u (eligible t) g hsq hpool n m hnm
        (hg n m hnm), hextra t n m hnm]
    unfold retainedEdgeDeparture
    simp only [hdiv, hkeep n m hnm, hkeep _ _ hshift, hg n m hnm]
  · simp only [retainedEdgeDeparture, hq, false_and, ite_false]

theorem retained_word_eq_of_prime_residues {R : ℕ}
    (Qp Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (step : Fin R → SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step) =
      scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) m (List.ofFn step) := by
  rw [scalarWalkProduct_ofFn, scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  apply retainedEdgeDeparture_eq_of_prime_residues Qp Q u eligible g L K extra h hsq hpool hg hextra
  intro p hp
  simp only [Int.cast_add, hnm p hp]

theorem lifted_retained_word_independent_tuple {h J M R B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (step : Fin R → SignedStep)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) x =
    data.residueValue (fun n => scalarWalkProduct h
      (retainedEdgeDeparture Q u eligible g L K extra h) n (List.ofFn step)) y := by
  apply data.residueValue_independent_tuple label hlabel _ _ x y hxy
  exact retained_word_eq_of_prime_residues data.Q Q u eligible g L K extra h hsq hpool hg hextra step

end TwoPointCorrelations
end MWalksProhibitedWeightIndependence

section MBoundsActualPaddingWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualPaddingDegree (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card

noncomputable def actualPaddingWeight (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ actualPaddingDegree Q n

noncomputable def actualPaddingVertex (Q : Finset ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (actualPaddingWeight Q n)

noncomputable def actualPaddingCoefficient (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card

lemma actualPaddingCoefficient_nonneg (q : ℕ) : 0 ≤ actualPaddingCoefficient q := by
  unfold actualPaddingCoefficient
  positivity

lemma actualPaddingWeight_one_le (Q : Finset ℕ) (n : ℤ) : 1 ≤ actualPaddingWeight Q n :=
  one_le_pow₀ (by norm_num)

lemma actualPaddingVertex_one_le (Q : Finset ℕ) (n : ℤ) : 1 ≤ actualPaddingVertex Q n := by
  simpa only [actualPaddingVertex, Real.sqrt_one] using
    Real.sqrt_le_sqrt (actualPaddingWeight_one_le Q n)

lemma actualPaddingVertex_pos (Q : Finset ℕ) (n : ℤ) : 0 < actualPaddingVertex Q n :=
  zero_lt_one.trans_le (actualPaddingVertex_one_le Q n)

lemma actualPaddingVertex_ne_zero (Q : Finset ℕ) (n : ℤ) : actualPaddingVertex Q n ≠ 0 :=
  (actualPaddingVertex_pos Q n).ne'

lemma actualPaddingVertex_sq (Q : Finset ℕ) (n : ℤ) :
    actualPaddingVertex Q n ^ 2 = actualPaddingWeight Q n :=
  Real.sq_sqrt (zero_le_one.trans (actualPaddingWeight_one_le Q n))

lemma actualPaddingDegree_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingDegree Q n = actualPaddingDegree Q m := by
  unfold actualPaddingDegree
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]

lemma actualPaddingWeight_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingWeight Q n = actualPaddingWeight Q m := by
  unfold actualPaddingWeight
  rw [actualPaddingDegree_residue_congr Q n m hnm]

lemma actualPaddingVertex_residue_congr (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingVertex Q n = actualPaddingVertex Q m := by
  unfold actualPaddingVertex
  rw [actualPaddingWeight_residue_congr Q n m hnm]

noncomputable def actualPaddingDegreeCut (Q : Finset ℕ) (L : ℝ) (n : ℤ) : Prop :=
  (actualPaddingDegree Q n : ℝ) ≤ 400 * Real.log L

lemma actualPaddingDegreeCut_residue_congr (Q : Finset ℕ) (L : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    actualPaddingDegreeCut Q L n ↔ actualPaddingDegreeCut Q L m := by
  unfold actualPaddingDegreeCut
  rw [actualPaddingDegree_residue_congr Q n m hnm]

end TwoPointCorrelations
end MBoundsActualPaddingWeights

section MBoundsPaddingActiveState
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingActiveState {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (n : ℤ) : Finset (Fin m) :=
  activeState (fun i => decide (((e i).val : ℤ) ∣ n))

lemma paddingActiveState_image {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (paddingActiveState Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : ℕ => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [paddingActiveState, activeState] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [paddingActiveState, activeState, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd

lemma paddingActiveState_card {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (paddingActiveState Q e n).card = actualPaddingDegree Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (paddingActiveState_image Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh

lemma actualPaddingVertex_sq_activeState {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (actualPaddingVertex Q n) ^ 2 = (5 : ℝ) ^ (paddingActiveState Q e n).card := by
  rw [actualPaddingVertex_sq, actualPaddingWeight, paddingActiveState_card]

lemma retainedPadding_dvd_iff_activeState {m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (e : Fin m ≃ Q) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors Q) (n : ℤ) :
    (q : ℤ) ∣ n ↔ q.primeFactors ⊆
      (paddingActiveState Q e n).image (fun i => (e i).val) := by
  rw [paddingActiveState_image, ← paddingAvailablePrimes_integer]
  exact (padding_literal_support_iff_dvd Q hQ n q hq).symm

end TwoPointCorrelations
end MBoundsPaddingActiveState

section MBoundsPaddingStateWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingStateDensity {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (S : Finset (Fin m)) : ℝ :=
  (∑ q ∈ Q, if eligible q ∧ q.primeFactors ⊆ S.image (fun i => (e i).val)
    then actualPaddingCoefficient q else 0) / (5 : ℝ) ^ S.card

noncomputable def paddingStateKeep {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (L K : ℝ) (S : Finset (Fin m)) : Prop :=
  paddingStateDensity Qp Q e eligible S ≤ K / L ∧ (S.card : ℝ) ≤ 400 * Real.log L

noncomputable def paddingStateDeparture {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧
      t.padding.primeFactors ⊆ S.image (fun i => (e i).val) ∧
      paddingStateKeep Qp Q e (eligible t) L K S ∧
      paddingStateKeep Qp Q e (eligible t) L K T
    then L * actualPaddingCoefficient t.padding / (5 : ℝ) ^ S.card else 0

lemma paddingDensity_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (n : ℤ) :
    paddingDensity Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) n =
      paddingStateDensity Qp Q e eligible (paddingActiveState Qp e n) := by
  unfold paddingDensity paddingStateDensity
  rw [actualPaddingVertex_sq_activeState Qp e n]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [retainedPadding_dvd_iff_activeState Qp hQp e q (hQ hq) n]

lemma integerEdgeKeep_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (L K : ℝ) (n : ℤ) :
    integerEdgeKeep Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (actualPaddingDegreeCut Qp L) n ↔
      paddingStateKeep Qp Q e eligible L K (paddingActiveState Qp e n) := by
  simp only [integerEdgeKeep, paddingStateKeep, paddingDensity_eq_state Qp Q hQp hQ e,
    actualPaddingDegreeCut, paddingActiveState_card]

lemma retainedEdgeDeparture_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (t : SignedStep) (n : ℤ) :
    retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (fun _ => actualPaddingDegreeCut Qp L) h t n =
      paddingStateDeparture Qp Q e eligible L K t
        (paddingActiveState Qp e n) (paddingActiveState Qp e (n + t.displacement h)) := by
  unfold retainedEdgeDeparture paddingStateDeparture
  by_cases hq : t.padding ∈ Q
  · simp only [retainedPadding_dvd_iff_activeState Qp hQp e t.padding (hQ hq) n,
      integerEdgeKeep_eq_state Qp Q hQp hQ e,
      actualPaddingVertex_sq_activeState Qp e n]
  · simp only [hq, false_and, ite_false]

lemma paddingStateDeparture_nonneg {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    0 ≤ paddingStateDeparture Qp Q e eligible L K t S T := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (actualPaddingCoefficient_nonneg _)) (by positivity)
  · exact le_rfl

lemma paddingStateDeparture_le {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    paddingStateDeparture Qp Q e eligible L K t S T ≤ L * actualPaddingCoefficient t.padding := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_le_self (mul_nonneg hL (actualPaddingCoefficient_nonneg _))
      (one_le_pow₀ (by norm_num))
  · exact mul_nonneg hL (actualPaddingCoefficient_nonneg _)

end TwoPointCorrelations
end MBoundsPaddingStateWeights

section MBoundsPrimeRowSecondMoment
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma average_add {α : Type*} [Fintype α] (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.average (fun x => f x + g x) = μ.average f + μ.average g := by
  simp only [average, mul_add, sum_add_distrib]

lemma independent_average_coordinate_mul {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (μ : ι → FiniteLaw α) (i j : ι) (hij : i ≠ j) (f g : α → ℝ) :
    (independent μ).average (fun x => f (x i) * g (x j)) =
      (μ i).average f * (μ j).average g := by
  let F : ι → α → ℝ := fun k a =>
    (if k = i then f a else 1) * (if k = j then g a else 1)
  have he (x : ι → α) : (∏ k, F k (x k)) = f (x i) * g (x j) := by
    simp only [F, prod_mul_distrib]
    simp
  have hm (k : ι) : (μ k).average (F k) =
      (if k = i then (μ i).average f else 1) *
        (if k = j then (μ j).average g else 1) := by
    by_cases hki : k = i
    · subst k
      simp [F, hij]
    · by_cases hkj : k = j
      · subst k
        simp [F, hki]
      · simp [F, hki, hkj]
  calc
    _ = (independent μ).average (fun x => ∏ k, F k (x k)) := by simp only [he]
    _ = ∏ k, (μ k).average (F k) := independent_average_product μ F
    _ = _ := by simp only [hm, prod_mul_distrib]; simp

end FiniteLaw

lemma booleanLaw_indicator_average (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (booleanLaw q hq0 hq1).average (fun b => if b then (1 : ℝ) else 0) = q := by
  simp [booleanLaw, FiniteLaw.average]

lemma independent_boolean_count_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      booleanCount = ∑ i, q i := by
  rw [show booleanCount = (fun a : ι → Bool => ∑ i, if a i then (1 : ℝ) else 0) from rfl,
    FiniteLaw.average_sum]
  apply sum_congr rfl
  intro i _
  rw [FiniteLaw.independent_average_coordinate
    (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
    (fun b => if b then (1 : ℝ) else 0), booleanLaw_indicator_average]

lemma independent_boolean_count_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have hp (i j : ι) : μ.average (fun a =>
      (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0)) ≤
        q i * q j + if i = j then q i else 0 := by
    by_cases hij : i = j
    · subst j
      have he (a : ι → Bool) :
          (if a i then (1 : ℝ) else 0) * (if a i then 1 else 0) =
            if a i then 1 else 0 := by cases a i <;> norm_num
      simp only [he, ite_true]
      rw [FiniteLaw.independent_average_coordinate
        (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
        (fun b => if b then (1 : ℝ) else 0), booleanLaw_indicator_average]
      nlinarith [sq_nonneg (q i)]
    · simp only [hij, ite_false, add_zero]
      exact le_of_eq ((FiniteLaw.independent_average_coordinate_mul
        (fun i => booleanLaw (q i) (hq0 i) (hq1 i)) i j hij
        (fun b => if b then (1 : ℝ) else 0) (fun b => if b then (1 : ℝ) else 0)).trans
          (by rw [booleanLaw_indicator_average, booleanLaw_indicator_average]))
  have he (a : ι → Bool) : (booleanCount a) ^ 2 =
      ∑ i, ∑ j, (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0) := by
    simp only [booleanCount, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  change μ.average (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i
  simp_rw [he, μ.average_sum]
  calc
    _ ≤ ∑ i, ∑ j, (q i * q j + if i = j then q i else 0) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hp i j))
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
      ring

end TwoPointCorrelations
end MBoundsPrimeRowSecondMoment

section MCircuitsCircuitRestrictionProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_mul_le_average {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (f : α → ℝ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hE : ∀ x, E x → a ≤ f x) :
    a * μ.probability E ≤ μ.average f := by
  calc
    _ = μ.average (fun x => if E x then a else 0) := by
      unfold FiniteLaw.probability FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : E x <;> simp [hx]
      ring
    _ ≤ _ := μ.average_mono (fun x => by by_cases hx : E x <;> simp [hx, hf x, hE x])

lemma independent_boolean_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun b => (booleanCount b - ∑ i, q i) ^ 2) ≤ ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hm : μ.average booleanCount = V := independent_boolean_count_average q hq0 hq1
  have hs : μ.average (fun b => (booleanCount b) ^ 2) ≤ V ^ 2 + V :=
    independent_boolean_count_square q hq0 hq1
  have he (b : ι → Bool) : (booleanCount b - V) ^ 2 =
      (booleanCount b) ^ 2 + booleanCount b * (-2 * V) + V ^ 2 := by ring
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V
  simp_rw [he]
  rw [μ.average_add, μ.average_add, μ.average_mul_const, μ.average_const, hm]
  nlinarith

theorem independent_boolean_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => booleanCount b ≤ a) ≤ 1 / 2 := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hV : 0 < V := by dsimp [V]; linarith
  have hp : ∀ b : ι → Bool, booleanCount b ≤ a →
      2 * V ≤ (booleanCount b - V) ^ 2 := by
    intro b hb
    have h1 : 0 ≤ V / 2 - booleanCount b := by dsimp [V]; linarith
    have h2 : 0 ≤ 3 * V / 2 - booleanCount b := by dsimp [V]; linarith
    have hh := mul_nonneg h1 h2
    have hv := mul_nonneg hV.le (show 0 ≤ V - 8 by dsimp [V]; linarith)
    nlinarith
  have hm := μ.probability_mul_le_average (fun b => booleanCount b ≤ a)
    (fun b => (booleanCount b - V) ^ 2) (2 * V) (fun _ => sq_nonneg _) hp
  have hv := independent_boolean_variance q hq0 hq1
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V at hv
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * V by positivity)).mp
  calc
    2 * V * μ.probability (fun b => booleanCount b ≤ a) ≤ V := hm.trans hv
    _ = 2 * V * (1 / 2) := by ring

theorem independent_boolean_survival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    1 / 2 ≤ (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => a < booleanCount b) := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have h := independent_boolean_lower_tail q hq0 hq1 a ha hlarge
  have hc : μ.probability (fun b => a < booleanCount b) =
      1 - μ.probability (fun b => booleanCount b ≤ a) := by
    simpa only [not_le] using μ.probability_complement (fun b => booleanCount b ≤ a)
  rw [hc]
  linarith

end TwoPointCorrelations
end MCircuitsCircuitRestrictionProbability

section MCircuitsCircuitRestrictionSurvival
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma booleanCount_restrict {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    booleanCount (fun i : S => x i) = ((S ∩ sampledCoordinates x).card : ℝ) := by
  unfold booleanCount
  rw [sum_coe_sort S (fun i => if x i then (1 : ℝ) else 0)]
  have hset : S ∩ sampledCoordinates x = S.filter (fun i => x i = true) := by
    ext i
    simp [sampledCoordinates]
  rw [hset]
  exact sum_boole (fun i => x i = true) S

theorem bernoulli_support_survival {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (t : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * S.card) (hlarge : 8 ≤ p * S.card) :
    1 / 2 ≤ (bernoulliCubeLaw n p hp hp1).probability
      (fun x => t < (S ∩ sampledCoordinates x).card) := by
  have h := independent_boolean_survival (fun _ : S => p) (fun _ => hp) (fun _ => hp1)
    (t : ℝ) (by simpa [mul_comm] using ht) (by simpa [mul_comm] using hlarge)
  have heq : (bernoulliCubeLaw n p hp hp1).probability
      (fun x => t < (S ∩ sampledCoordinates x).card) =
      (FiniteLaw.independent (fun _ : S => booleanLaw p hp hp1)).probability
        (fun x => (t : ℝ) < booleanCount x) := by
    unfold FiniteLaw.probability
    refine Eq.trans ?_ (FiniteLaw.independent_average_restrict
      (fun _ : Fin n => booleanLaw p hp hp1) S
      (fun x => if (t : ℝ) < booleanCount x then (1 : ℝ) else 0))
    apply congrArg (bernoulliCubeLaw n p hp hp1).average
    funext x
    simp only [booleanCount_restrict, Nat.cast_lt]
    by_cases hx : t < (S ∩ sampledCoordinates x).card <;> simp [hx]
  rw [heq]
  exact h

end TwoPointCorrelations
end MCircuitsCircuitRestrictionSurvival

section MCircuitsCircuitRandomRestriction
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem restriction_fourier_average {n : ℕ} (f : BooleanCube n → ℝ)
    (μ : FiniteLaw (BooleanCube n)) (t : ℕ) :
    μ.average (fun mask => cubeAverage (fun y => cubeAverage (fun x =>
      (f (restrictCube (sampledCoordinates mask) y x) -
        walshTruncation (fun z => f (restrictCube (sampledCoordinates mask) y z)) t x) ^ 2))) =
      ∑ S : Finset (Fin n), (walshCoefficient f S) ^ 2 *
        μ.probability (fun mask => t < (S ∩ sampledCoordinates mask).card) := by
  simp_rw [restricted_fourier_tail_mean, sum_filter]
  rw [μ.average_sum]
  apply sum_congr rfl
  intro S _
  have heq : (fun mask : BooleanCube n =>
      if t < (S ∩ sampledCoordinates mask).card then (walshCoefficient f S) ^ 2 else 0) =
      fun mask => (if t < (S ∩ sampledCoordinates mask).card then (1 : ℝ) else 0) *
        (walshCoefficient f S) ^ 2 := by
    funext mask
    split_ifs <;> simp
  rw [heq, μ.average_mul_const]
  rw [mul_comm]
  congr 1
  unfold FiniteLaw.probability
  apply congrArg μ.average
  funext mask
  by_cases h : t < (S ∩ sampledCoordinates mask).card <;> simp [h]

theorem fourier_tail_le_random_restriction {n : ℕ} (f : BooleanCube n → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (bernoulliCubeLaw n p hp hp1).average (fun mask =>
        cubeAverage (fun y => cubeAverage (fun x =>
          (f (restrictCube (sampledCoordinates mask) y x) -
            walshTruncation (fun z => f (restrictCube (sampledCoordinates mask) y z)) t x) ^ 2))) := by
  rw [walshTruncation_error, restriction_fourier_average, sum_filter, mul_sum]
  apply sum_le_sum
  intro S _
  by_cases hS : d < S.card
  · rw [ite_eq_left hS]
    have hcard : (d : ℝ) + 1 ≤ S.card := by exact_mod_cast hS
    have hmul := mul_le_mul_of_nonneg_left hcard hp
    have hsurv := bernoulli_support_survival p hp hp1 S t (ht.trans hmul) (hd.trans hmul)
    have h := mul_le_mul_of_nonneg_left hsurv (sq_nonneg (walshCoefficient f S))
    nlinarith
  · rw [ite_eq_right hS]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      ((bernoulliCubeLaw n p hp hp1).probability_nonneg _))

lemma walshTruncation_error_le_square {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) ≤
      cubeAverage (fun x => (f x) ^ 2) := by
  rw [walshTruncation_error, walsh_parseval]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun S _ _ => sq_nonneg (walshCoefficient f S))

lemma walshTruncation_error_eq_zero {n t : ℕ} {f : BooleanCube n → ℝ}
    (hf : WalshDegreeLE f t) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) = 0 := by
  rw [walshTruncation_error]
  apply sum_eq_zero
  intro S hS
  rw [hf.high_coefficient_zero S (mem_filter.mp hS).2]
  simp

end TwoPointCorrelations
end MCircuitsCircuitRandomRestriction

section MCircuitsCircuitRestrictionDecay
namespace TwoPointCorrelations

open scoped Classical

lemma restricted_error_le_degree_failure {n t : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (L : Finset (Fin n)) (y : BooleanCube n) :
    cubeAverage (fun x => (f (restrictCube L y x) -
      walshTruncation (fun z => f (restrictCube L y z)) t x) ^ 2) ≤
      if WalshDegreeLE (fun x => f (restrictCube L y x)) t then (0 : ℝ) else 1 := by
  split_ifs with h
  · rw [walshTruncation_error_eq_zero h]
  · apply (walshTruncation_error_le_square _ _).trans
    calc
      cubeAverage (fun x => (f (restrictCube L y x)) ^ 2) ≤
          cubeAverage (fun _ : BooleanCube n => (1 : ℝ)) := by
        apply cubeAverage_mono
        intro x
        rcases hf (restrictCube L y x) with hx | hx <;> simp [hx]
      _ = 1 := cubeAverage_const 1

theorem fourier_tail_le_degree_failure {n : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (bernoulliCubeLaw n p hp hp1).average (fun mask => cubeAverage (fun y =>
        if WalshDegreeLE (fun x => f (restrictCube (sampledCoordinates mask) y x)) t
          then (0 : ℝ) else 1)) := by
  apply (fourier_tail_le_random_restriction f p hp hp1 t d ht hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply FiniteLaw.average_mono
  intro mask
  apply cubeAverage_mono
  intro y
  exact restricted_error_le_degree_failure f hf _ y

end TwoPointCorrelations
end MCircuitsCircuitRestrictionDecay

section MCircuitsCircuitFourierSwitching
namespace TwoPointCorrelations

open scoped Classical

theorem fourier_tail_le_small_tree_failure {n : ℕ} (f : BooleanCube n → Bool)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (r D : ℕ)
    (hr : 2 * (r : ℝ) ≤ p * (D + 1)) (hD : 8 ≤ p * (D + 1)) :
    cubeAverage (fun x => ((if f x then (1 : ℝ) else 0) -
      walshTruncation (fun y => if f y then 1 else 0) D x) ^ 2) ≤
      2 * (restrictionLaw n p hp hp1).probability
        (fun ρ => ¬ HasSmallDecisionTree (fun x => f (ρ.apply x)) r) := by
  have hf (x) : (if f x then (1 : ℝ) else 0) = 0 ∨
      (if f x then (1 : ℝ) else 0) = 1 := by cases f x <;> simp
  apply (fourier_tail_le_degree_failure _ hf p hp hp1 r D hr hD).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [FiniteLaw.probability, restrictionLaw_average]
  apply FiniteLaw.average_mono
  intro mask
  apply cubeAverage_mono
  intro y
  by_cases h : HasSmallDecisionTree
      (fun x => f ((partialAssignmentOfMask mask y).apply x)) r
  · obtain ⟨T, hT, he⟩ := h
    have hd : WalshDegreeLE
        (fun x => if f (restrictCube (sampledCoordinates mask) y x) then (1 : ℝ) else 0) r := by
      have hi : (fun x => if f (restrictCube (sampledCoordinates mask) y x)
          then (1 : ℝ) else 0) = T.indicator := by
        funext x
        simp only [BooleanDecisionTree.indicator, he, partialAssignmentOfMask_apply]
      rw [hi]
      exact T.indicator_degree.mono hT
    simp only [hd, ite_true]
    split_ifs <;> norm_num
  · simp only [h, not_false_eq_true, ite_true]
    split_ifs <;> norm_num

theorem AC0Circuit.fourier_tail_switching {n : ℕ} (c : AC0Circuit n)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (r : ℕ) (hr : 1 ≤ r)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (d D : ℕ) (hc : c.depth ≤ d)
    (hDr : 2 * (r : ℝ) ≤ p ^ d * (D + 1)) (hD : 8 ≤ p ^ d * (D + 1)) :
    cubeAverage (fun x => (c.indicator x - walshTruncation c.indicator D x) ^ 2) ≤
      4 * (c.size : ℝ) *
        (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  have hf := fourier_tail_le_small_tree_failure c.eval (p ^ d) (pow_nonneg hp _)
    (pow_le_one₀ hp hp1.le) r D hDr hD
  apply hf.trans
  have hh := c.restriction_shallow p hp hp1 r hr hq d hc
  have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  convert hmul using 1
  ring

end TwoPointCorrelations
end MCircuitsCircuitFourierSwitching

section MCircuitsCircuitFourierDegree
namespace TwoPointCorrelations

open scoped Classical

def switchingDenominator (r : ℕ) : ℕ := 24 * (2 * r + 3) ^ 2

def switchingDegree (d r : ℕ) : ℕ := 8 * (r + 1) * switchingDenominator r ^ d

lemma switchingDenominator_pos (r : ℕ) : 0 < switchingDenominator r := by
  unfold switchingDenominator
  positivity

theorem AC0Circuit.fourier_tail_polynomial_degree {n : ℕ} (c : AC0Circuit n)
    (d r : ℕ) (hc : c.depth ≤ d) (hr : 1 ≤ r) :
    cubeAverage (fun x => (c.indicator x -
      walshTruncation c.indicator (switchingDegree d r) x) ^ 2) ≤
      4 * (c.size : ℝ) * (1 / 2 : ℝ) ^ (r + 1) := by
  let R : ℝ := switchingDenominator r
  let p : ℝ := 1 / R
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast switchingDenominator_pos r
  have hR2 : 2 ≤ R := by
    dsimp [R, switchingDenominator]
    push_cast
    nlinarith [sq_nonneg (2 * (r : ℝ) + 2), show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hphalf : p ≤ 1 / 2 := by
    dsimp [p]
    exact (div_le_div_iff₀ hR (by norm_num)).mpr (by linarith)
  have hp1 : p < 1 := lt_of_le_of_lt hphalf (by norm_num)
  have hRp : R * p = 1 := by dsimp [p]; field_simp
  have hA : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * 8 = R := by
    dsimp [R, switchingDenominator]
    push_cast
    ring
  have hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 - p by linarith)).mpr
    rw [← hA] at hRp
    nlinarith [hRp]
  have hmain : p ^ d * (switchingDegree d r : ℝ) = 8 * (r + 1 : ℝ) := by
    dsimp [switchingDegree, p, R]
    push_cast
    field_simp [ne_of_gt (show (0 : ℝ) < switchingDenominator r from hR)]
    rw [← mul_pow]
    simp [ne_of_gt (show (0 : ℝ) < switchingDenominator r from hR)]
  have hprod : 8 * (r + 1 : ℝ) ≤ p ^ d * ((switchingDegree d r : ℝ) + 1) := by
    calc
      _ = p ^ d * (switchingDegree d r : ℝ) := hmain.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp _)
  have hh := c.fourier_tail_switching p hp hp1 r hr hq d (switchingDegree d r) hc
    (by nlinarith [show (0 : ℝ) ≤ r by positivity]) (by linarith)
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _)
    (by positivity)

end TwoPointCorrelations
end MCircuitsCircuitFourierDegree

section MCircuitsCircuitDyadicBudgets
namespace TwoPointCorrelations

open scoped Classical

def bravermanSamples (j : ℕ) : ℕ := 40 * (j + 1)
def bravermanBase (j : ℕ) : ℕ := bravermanSamples j * (j + 3)
def bravermanNormExponent (j : ℕ) : ℕ :=
  (2 * j + 3) * (2 * bravermanBase j + 2) ^ 22
def bravermanErrorExponent (j : ℕ) : ℕ := 20 * (j + 3)
def bravermanSwitches (j : ℕ) : ℕ :=
  2 * bravermanNormExponent j + bravermanErrorExponent j + j + 10
def bravermanDegree (j : ℕ) : ℕ :=
  2 * (bravermanBase j ^ 22 + switchingDegree 89 (bravermanSwitches j))

lemma bravermanSamples_pos (j : ℕ) : 1 ≤ bravermanSamples j := by
  unfold bravermanSamples
  omega

lemma bravermanBase_pos (j : ℕ) : 1 ≤ bravermanBase j := by
  unfold bravermanBase
  have := bravermanSamples_pos j
  nlinarith

lemma bravermanSwitches_pos (j : ℕ) : 1 ≤ bravermanSwitches j := by
  unfold bravermanSwitches
  omega

lemma nat_log_le_of_dyadic {m j : ℕ} (hm : m ≤ 2 ^ j) : Nat.log 2 m ≤ j := by
  simpa only [Nat.log_pow (by norm_num : 1 < 2)] using Nat.log_mono_right (b := 2) hm

lemma braverman_error_size_budget {m j : ℕ} (hm : m ≤ 2 ^ j) :
    AC0Circuit.exceptionPolynomialBound m (bravermanSamples j) * m ≤
      2 ^ bravermanErrorExponent j := by
  have hj : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt j.lt_two_pow_self
  have hs : bravermanSamples j ≤ 2 ^ (j + 6) := by
    unfold bravermanSamples
    calc
      40 * (j + 1) ≤ 64 * 2 ^ j := Nat.mul_le_mul (by norm_num) hj
      _ = 2 ^ (j + 6) := by rw [pow_add]; ring
  have hl : Nat.log 2 m + 3 ≤ 2 ^ (j + 2) := by
    have hh := nat_log_le_of_dyadic hm
    rw [pow_add]
    norm_num
    omega
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have hbracket : 1 + m * (1 + m) ≤ 2 ^ (2 * j + 2) := by
    calc
      1 + m * (1 + m) ≤ 4 * (2 ^ j) ^ 2 := by nlinarith [hm]
      _ = 2 ^ (2 * j + 2) := by
        rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
        ring
  have hadd : 5 + m ≤ 2 ^ (4 * j + 10) := by
    calc
      5 + m ≤ 8 * 2 ^ j := by omega
      _ = 2 ^ (j + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : bravermanSamples j * (Nat.log 2 m + 3) * (1 + m * (1 + m)) ≤
      2 ^ (4 * j + 10) := by
    calc
      _ ≤ 2 ^ (j + 6) * 2 ^ (j + 2) * 2 ^ (2 * j + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hs hl) hbracket
      _ = _ := by simp only [← pow_add]; congr 1; omega
  calc
    _ ≤ (2 ^ (4 * j + 10) + 2 ^ (4 * j + 10)) * 2 ^ j :=
      Nat.mul_le_mul (Nat.add_le_add hadd hprod) hm
    _ = 2 ^ (5 * j + 11) := by simp only [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold bravermanErrorExponent; omega)

end TwoPointCorrelations
end MCircuitsCircuitDyadicBudgets

section MCircuitsCircuitDyadicApproximation
namespace TwoPointCorrelations

open scoped Classical

lemma braverman_approx_degree_bound {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (bravermanSamples j * (Nat.log 2 m + 3)) ^ d ≤ bravermanBase j ^ 22 := by
  have hbase : bravermanSamples j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (nat_log_le_of_dyadic hm) 3)
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (bravermanBase_pos j) hd)

lemma braverman_norm_power_bound {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (2 * (bravermanSamples j * (Nat.log 2 m + 3)) + 2) ^ d ≤
      (2 * bravermanBase j + 2) ^ 22 := by
  have hbase : bravermanSamples j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (nat_log_le_of_dyadic hm) 3)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbase) 2) _).trans
    (Nat.pow_le_pow_right (by omega) hd)

lemma braverman_norm_base_bound {m j : ℕ} (hm : m ≤ 2 ^ j) :
    2 * ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * j + 3) := by
  have hmreal : (m : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have htwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hsum : (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j := by linarith only [hmreal, htwo]
  calc
    _ ≤ 2 * (2 * (2 : ℝ) ^ j) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg m) zero_le_one) hsum 2) (by norm_num)
    _ = _ := by
      rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
      ring

theorem AC0Circuit.dyadic_approximation {n j : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) :
    ∃ (P : BooleanCube n → ℝ) (E : AC0Circuit n),
      WalshDegreeLE P (bravermanBase j ^ 22) ∧
      E.depth ≤ 89 ∧ E.size ≤ 2 ^ bravermanErrorExponent j ∧
      ν.probability (fun x => E.eval x = true) ≤
        (2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j ∧
      (∀ x, E.eval x ≠ true → P x = c.indicator x) ∧
      ∀ x, |P x| ≤ (2 : ℝ) ^ bravermanNormExponent j := by
  obtain ⟨P, E, hP, hd, hsize, hprob, he, hnorm⟩ :=
    c.polynomial_error_approximation ν (bravermanSamples j) (bravermanSamples_pos j)
  have hmreal : (c.size : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have h89 : E.depth ≤ 89 := hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hc) 1)
  refine ⟨P, E, hP.mono (braverman_approx_degree_bound hm hc), h89,
    hsize.trans (braverman_error_size_budget hm), ?_, he, ?_⟩
  · exact hprob.trans (mul_le_mul_of_nonneg_right hmreal (by positivity))
  · intro x
    calc
      |P x| ≤ _ := hnorm x
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^
          ((2 * (bravermanSamples j * (Nat.log 2 c.size + 3)) + 2) ^ c.depth) :=
        pow_le_pow_left₀ (by positivity) (braverman_norm_base_bound hm) _
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^ ((2 * bravermanBase j + 2) ^ 22) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (braverman_norm_power_bound hm hc)
      _ = _ := by rw [← pow_mul]; rfl

end TwoPointCorrelations
end MCircuitsCircuitDyadicApproximation

section MCircuitsCircuitDyadicErrors
namespace TwoPointCorrelations

lemma dyadic_cancel (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add]
  calc
    _ = (2 * (1 / 2) : ℝ) ^ a * (1 / 2 : ℝ) ^ b := by rw [mul_pow]; ring
    _ = _ := by norm_num

lemma braverman_exception_loss (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  have hsmall : (7 / 8 : ℝ) ^ bravermanSamples j ≤ (1 / 2 : ℝ) ^ (2 * j + 4) := by
    calc
      _ = ((7 / 8 : ℝ) ^ 40) ^ (j + 1) := by rw [← pow_mul]; rfl
      _ ≤ ((1 / 2 : ℝ) ^ 5) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (1 / 2 : ℝ) ^ (5 * (j + 1)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 8 * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 4)) := by gcongr
    _ = (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ ((j + 3) + (j + 1)) := by
      have hcoef : 8 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 3) := by rw [pow_add]; ring
      rw [← mul_assoc, hcoef]
      congr 2
      omega
    _ = _ := dyadic_cancel _ _

lemma braverman_spectral_loss (j : ℕ) :
    2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
      (4 * (2 : ℝ) ^ bravermanErrorExponent j *
        (1 / 2 : ℝ) ^ (bravermanSwitches j + 1)) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  let a := 2 * bravermanNormExponent j + bravermanErrorExponent j + 3
  have he : bravermanSwitches j + 1 = a + (j + 8) := by
    dsimp [bravermanSwitches, a]
    omega
  have hcoef : 2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
      (4 * (2 : ℝ) ^ bravermanErrorExponent j) = (2 : ℝ) ^ a := by
    dsimp [a]
    rw [pow_add, pow_add, show 2 * bravermanNormExponent j =
      bravermanNormExponent j * 2 by omega, pow_mul]
    ring
  calc
    _ = (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + (j + 8)) := by
      rw [he]
      rw [← mul_assoc, hcoef]
    _ = (1 / 2 : ℝ) ^ (j + 8) := dyadic_cancel _ _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma braverman_total_loss (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ bravermanSamples j) +
      2 * ((2 : ℝ) ^ bravermanNormExponent j) ^ 2 *
        (4 * (2 : ℝ) ^ bravermanErrorExponent j *
          (1 / 2 : ℝ) ^ (bravermanSwitches j + 1)) ≤ (1 / 2 : ℝ) ^ j := by
  have h₁ := braverman_exception_loss j
  have h₂ := braverman_spectral_loss j
  have he : (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (j + 1) =
      (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring
  exact (add_le_add h₁ h₂).trans_eq he

end TwoPointCorrelations
end MCircuitsCircuitDyadicErrors

section MCircuitsCircuitDyadicComparison
namespace TwoPointCorrelations

open scoped Classical

theorem AC0Circuit.dyadic_comparison_lower {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : TWiseUniformDensity g t) :
    cubeAverage c.indicator - (1 / 2 : ℝ) ^ j ≤
      cubeAverage (fun x => g x * c.indicator x) := by
  obtain ⟨P, E, hP, hdepth, hsize, hprob, hexact, hnorm⟩ :=
    c.dyadic_approximation (mixedCubeLaw g hg hmean) hc hm
  let D := switchingDegree 89 (bravermanSwitches j)
  have herror : cubeAverage (fun x => (E.indicator x - walshTruncation E.indicator D x) ^ 2) ≤
      4 * (2 : ℝ) ^ bravermanErrorExponent j *
        (1 / 2 : ℝ) ^ (bravermanSwitches j + 1) := by
    apply (E.fourier_tail_polynomial_degree 89 (bravermanSwitches j) hdepth
      (bravermanSwitches_pos j)).trans
    have hreal : (E.size : ℝ) ≤ (2 : ℝ) ^ bravermanErrorExponent j := by
      exact_mod_cast hsize
    gcongr
  have hF (x) : c.indicator x = 0 ∨ c.indicator x = 1 := by
    cases he : c.eval x <;> simp [AC0Circuit.indicator, he]
  have hbound : 1 ≤ (2 : ℝ) ^ bravermanNormExponent j := one_le_pow₀ (by norm_num)
  have hdegree : (bravermanBase j ^ 22 + D) + (bravermanBase j ^ 22 + D) ≤ t := by
    dsimp [bravermanDegree] at ht
    dsimp [D]
    omega
  have hh := hwise.approximation_lower hg hmean hF hP
    (walshTruncation_degree E.indicator D) hdegree
    (fun x hx => hexact x (by simp [hx])) hbound hnorm hprob herror
  have hloss := braverman_total_loss j
  linarith

theorem AC0Circuit.dyadic_comparison {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : TWiseUniformDensity g t) :
    |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤
      (1 / 2 : ℝ) ^ j := by
  have hlo := c.dyadic_comparison_lower hc hm ht g hg hmean hwise
  have hhi := c.negate.dyadic_comparison_lower (by simpa [AC0Circuit.negate_depth] using hc)
    (by simpa [AC0Circuit.negate_size] using hm) ht g hg hmean hwise
  have hu : cubeAverage c.negate.indicator = 1 - cubeAverage c.indicator := by
    change cubeAverage (fun x => c.negate.indicator x) = _
    simp_rw [AC0Circuit.negate_indicator]
    rw [cubeAverage_sub, cubeAverage_const]
  have hgneg : cubeAverage (fun x => g x * c.negate.indicator x) =
      1 - cubeAverage (fun x => g x * c.indicator x) := by
    simp_rw [AC0Circuit.negate_indicator, mul_sub, mul_one]
    rw [cubeAverage_sub, hmean]
  rw [hu, hgneg] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TwoPointCorrelations
end MCircuitsCircuitDyadicComparison

section MCircuitsCircuitPolynomialGrowth
namespace TwoPointCorrelations

def NatPolynomialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ K C : ℕ, ∀ j, f j ≤ K * (j + 1) ^ C

namespace NatPolynomialGrowth

theorem const (a : ℕ) : NatPolynomialGrowth (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

theorem id : NatPolynomialGrowth (fun j => j) :=
  ⟨1, 1, fun _ => by simp⟩

theorem add {f g : ℕ → ℕ} (hf : NatPolynomialGrowth f) (hg : NatPolynomialGrowth g) :
    NatPolynomialGrowth (fun j => f j + g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K + L, C + D, fun j => ?_⟩
  calc
    _ ≤ K * (j + 1) ^ C + L * (j + 1) ^ D := Nat.add_le_add (hK j) (hL j)
    _ ≤ K * (j + 1) ^ (C + D) + L * (j + 1) ^ (C + D) := by
      gcongr <;> omega
    _ = _ := by ring

theorem mul {f g : ℕ → ℕ} (hf : NatPolynomialGrowth f) (hg : NatPolynomialGrowth g) :
    NatPolynomialGrowth (fun j => f j * g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K * L, C + D, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) * (L * (j + 1) ^ D) := Nat.mul_le_mul (hK j) (hL j)
    _ = _ := by rw [pow_add]; ring

theorem pow {f : ℕ → ℕ} (hf : NatPolynomialGrowth f) (k : ℕ) :
    NatPolynomialGrowth (fun j => f j ^ k) := by
  obtain ⟨K, C, hK⟩ := hf
  refine ⟨K ^ k, C * k, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) ^ k := Nat.pow_le_pow_left (hK j) k
    _ = _ := by rw [mul_pow, pow_mul]

end NatPolynomialGrowth

theorem bravermanDegree_polynomial : NatPolynomialGrowth bravermanDegree := by
  have hid := NatPolynomialGrowth.id
  have hbase : NatPolynomialGrowth bravermanBase :=
    ((NatPolynomialGrowth.const 40).mul (hid.add (NatPolynomialGrowth.const 1))).mul
      (hid.add (NatPolynomialGrowth.const 3))
  have hnorm : NatPolynomialGrowth bravermanNormExponent :=
    ((NatPolynomialGrowth.const 2).mul hid |>.add (NatPolynomialGrowth.const 3)).mul
      (((NatPolynomialGrowth.const 2).mul hbase |>.add (NatPolynomialGrowth.const 2)).pow 22)
  have herror : NatPolynomialGrowth bravermanErrorExponent :=
    (NatPolynomialGrowth.const 20).mul (hid.add (NatPolynomialGrowth.const 3))
  have hr : NatPolynomialGrowth bravermanSwitches :=
    ((((NatPolynomialGrowth.const 2).mul hnorm).add herror).add hid).add
      (NatPolynomialGrowth.const 10)
  have hden : NatPolynomialGrowth (fun j => switchingDenominator (bravermanSwitches j)) :=
    (NatPolynomialGrowth.const 24).mul
      ((((NatPolynomialGrowth.const 2).mul hr).add (NatPolynomialGrowth.const 3)).pow 2)
  have hD : NatPolynomialGrowth (fun j => switchingDegree 89 (bravermanSwitches j)) :=
    (((NatPolynomialGrowth.const 8).mul (hr.add (NatPolynomialGrowth.const 1))).mul
      (hden.pow 89))
  exact (NatPolynomialGrowth.const 2).mul ((hbase.pow 22).add hD)

theorem bravermanDegree_polynomial_positive :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ j, bravermanDegree j ≤ K * (j + 1) ^ C := by
  obtain ⟨K, C, h⟩ := bravermanDegree_polynomial
  refine ⟨K + 1, C + 1, by omega, by omega, fun j => (h j).trans ?_⟩
  exact Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))

end TwoPointCorrelations
end MCircuitsCircuitPolynomialGrowth

section MCircuitsCircuitLogarithmicBudget
namespace TwoPointCorrelations

lemma dyadic_index_of_ratio (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧
      (j : ℝ) + 1 ≤ 6 * Real.log ((m : ℝ) / ε) := by
  let L := Real.log ((m : ℝ) / ε)
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio : (2 : ℝ) ≤ (m : ℝ) / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hL : 1 / 2 ≤ L := hlogtwo.trans (Real.log_le_log (by norm_num) hratio)
  let j := ⌈2 * L⌉₊
  have hjlo : 2 * L ≤ (j : ℝ) := Nat.le_ceil _
  have hjhi : (j : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogbound : L ≤ (j : ℝ) * Real.log 2 := by
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hx : (m : ℝ) / ε ≤ (2 : ℝ) ^ j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow] using hlogbound
  have hmul : (m : ℝ) ≤ (2 : ℝ) ^ j * ε := (div_le_iff₀ hε).mp hx
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ j := by nlinarith [show (0 : ℝ) < 2 ^ j by positivity]
  have heps : (1 / 2 : ℝ) ^ j ≤ ε := by
    have hh : (1 : ℝ) / (2 : ℝ) ^ j ≤ ε :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    simpa only [div_pow, one_pow] using hh
  exact ⟨j, by exact_mod_cast hmle, heps, by linarith⟩

theorem bravermanDegree_logarithmic_budget :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧ bravermanDegree j ≤ t := by
  obtain ⟨K, C, hK, hC, hbound⟩ := bravermanDegree_polynomial_positive
  refine ⟨K * 6 ^ C, C, by positivity, hC, ?_⟩
  intro m hm ε hε hεhalf t ht
  obtain ⟨j, hmj, hjε, hjlog⟩ := dyadic_index_of_ratio m hm ε hε hεhalf
  refine ⟨j, hmj, hjε, ?_⟩
  have hj : (bravermanDegree j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ C := by
    exact_mod_cast hbound j
  have hdeg : (bravermanDegree j : ℝ) ≤ (t : ℝ) := by
    calc
      _ ≤ _ := hj
      _ ≤ (K : ℝ) * (6 * Real.log ((m : ℝ) / ε)) ^ C := by gcongr
      _ = ((K * 6 ^ C : ℕ) : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ _ := ht
  exact_mod_cast hdeg

end TwoPointCorrelations
end MCircuitsCircuitLogarithmicBudget

section MCircuitsBravermanDepth22Theorem
namespace TwoPointCorrelations

theorem bravermanDepth22Input : BravermanDepth22Input := by
  obtain ⟨K, C, hK, hC, hbudget⟩ := bravermanDegree_logarithmic_budget
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hc ε hε hεhalf t ht g hg hmean hwise
  obtain ⟨j, hmj, hεj, htj⟩ := hbudget c.size c.size_pos ε hε hεhalf t ht
  exact (c.dyadic_comparison hc hmj htj g hg hmean hwise).trans hεj

end TwoPointCorrelations
end MCircuitsBravermanDepth22Theorem

section MBoundsActualClosedPairCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype D] [Fintype V]

def closedPairNumericalTest (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) {k : ℕ} (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : Prop :=
  shiftWordEnd (integerShiftNext Q tuple h) x p.1 =
      shiftWordEnd (integerShiftNext Q tuple h) x p.2 ∧
    integerPathMask embed Q tuple h gate x p.1 ≠ 0 ∧
    integerPathMask embed Q tuple h gate x p.2 ≠ 0

noncomputable def actualClosedPairCatalog (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ))
    (k : ℕ) (x : D × ℤ) :
    Finset ((Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) :=
  univ.filter (fun p => closedPairNumericalTest embed Q tuple h gate x p ∧
    ∀ t ∈ integerClosedWordCode Q tuple p, (t.tuple, t.padding) ∈ pairs)

theorem actualClosedPairCatalog_chains {h k : ℕ}
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (hinj : Function.Injective tuple)
    (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ)) (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x) :
    ((integerClosedWordCode Q tuple p).take k).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
      ((integerClosedWordCode Q tuple p).drop k).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have ht := (mem_filter.mp hp).2.1
  have ha := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.1 ht.2.1
  have hb := integerPathMask_tuple_chain embed Q tuple hinj h gate x p.2 ht.2.2
  have hlen : (integerStepWord Q tuple p.1).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake : (integerStepWord Q tuple p.1).take k = integerStepWord Q tuple p.1 := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple p.1))
  have hdrop : (integerStepWord Q tuple p.1).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple p.1))
  simp only [integerClosedWordCode, List.take_append, List.drop_append, hlen, Nat.sub_self,
    List.take_zero, List.drop_zero, List.append_nil, List.nil_append, htake, hdrop]
  exact ⟨ha, reverseWord_chain hb⟩

end TwoPointCorrelations
end MBoundsActualClosedPairCatalog

section MWalksColumnMatrixTrace
namespace TwoPointCorrelations

open Finset
open scoped Classical

def actualColumnLabel {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ↥(data.P ∪ data.Q) :=
  ⟨(w t.2 t.1).val, mem_union_left _ (hP t.2 (w t.2 t.1).property)⟩

end TwoPointCorrelations
end MWalksColumnMatrixTrace

section MBoundsActualColumnWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualColumnWeight {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  data.residueValue (fun n => scalarWalkProduct h
    (retainedEdgeDeparture Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
    n (columnTupleWord a.1 forward (fun i => (a.2 i).val))) x

lemma actualColumnWeight_nonneg {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    0 ≤ actualColumnWeight data u eligible g L K extra forward a x :=
  scalarWalkProduct_nonneg h _
    (retainedEdgeDeparture_nonneg Q u _ g L K _ h hL hu) _ _

lemma actualColumnWeight_le_cap {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ crudePaddingWeight q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤ columnCrudeCap L a :=
  retained_word_le_crude Q u _ g L K _ h hL hu hub hg
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) _

lemma actualColumnWeight_padding {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : actualColumnWeight data u eligible g L K extra forward a x ≠ 0) :
    MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x :=
  lifted_retained_word_padding_tests data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) x hx

lemma actualColumnWeight_independent {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (hP : ∀ j, P j ⊆ data.P)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (a : ColumnPrimeAssignment J R P × (Fin R → Q))
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image (actualColumnLabel data hP a.1) → x p = y p) :
    actualColumnWeight data u eligible g L K extra forward a x =
      actualColumnWeight data u eligible g L K extra forward a y := by
  apply lifted_retained_word_independent_tuple data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
    hsq hpool hg (fun t => hextra t.tuple) (actualColumnLabel data hP a.1) _ x y hxy
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hP i.2 (a.1 i.2 i.1).property

lemma actualColumnWeight_le_retained {h J M B k : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin (2 * k) → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    actualColumnWeight data u eligible g L K extra forward a x ≤
      retainedColumnPaddingWeight Q u (fun w i => eligible (columnTupleAtNat w i)) g L K
        (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward)
        (data.residueOrigin x) a.1 a.2 :=
  retained_word_le_column Q u eligible g L K extra h hL hu a.1 forward a.2 _

end TwoPointCorrelations
end MBoundsActualColumnWeights

section MBoundsActualColumnCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma singletonLabels_card_le_slots {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) :
    (singletonLabels label).card ≤ Fintype.card τ := by
  rw [← singleton_slot_count label]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_univ)

variable {h J M k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V]

omit [Fintype V] in
lemma actualColumnCatalog_pairs (data : ProhibitedPrimeFamily h J M)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward)
    (i : Fin (2 * k)) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  have hs := (mem_filter.mp hp).2.2
  apply hs (SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
  rw [← hw]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

lemma actualColumnCatalog_chains (data : ProhibitedPrimeFamily h J M)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take k).IsChain
        (fun a b => a.tuple ≠ b.tuple) ∧
      ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop k).IsChain
        (fun a b => a.tuple ≠ b.tuple) := by
  obtain ⟨p, hp, hw⟩ := closedTraceFiber_word Q _ forward a ha
  rw [hw]
  exact actualClosedPairCatalog_chains embed Q _ (primeTuple_injective hprime hdisjoint)
    gate data.pairs x p hp

omit [Fintype V] in
lemma actualColumnCatalog_crude_cost (data : ProhibitedPrimeFamily h J M)
    (hP : ∀ j, P j ⊆ data.P) (L C : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hk : (k : ℝ) ≤ L)
    (hJ : (J : ℝ) ≤ C * Real.log L) (hM : (M : ℝ) ≤ 100 * Real.log L)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q
      (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    columnCrudeCap L a * 2 ^ (2 * k * J + (singletonLabels (actualColumnLabel data hP a.1)).card) ≤
      Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2) := by
  have hs : (singletonLabels (actualColumnLabel data hP a.1)).card ≤ 2 * k * J := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      singletonLabels_card_le_slots (actualColumnLabel data hP a.1)
  apply columnCrudeCap_exp L (4 * C) a hL hlog (by push_cast; linarith)
  · have hs' : ((singletonLabels (actualColumnLabel data hP a.1)).card : ℝ) ≤ 2 * k * J := by
      exact_mod_cast hs
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (show (0 : ℝ) ≤ J by positivity) (show 0 ≤ 2 * L by positivity)
    push_cast
    nlinarith
  · intro i
    exact (show (((a.2 i).val).primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _
        (actualColumnCatalog_pairs data embed Q gate x forward a ha i)).trans hM

end TwoPointCorrelations
end MBoundsActualColumnCatalog

section MBoundsActualColumnTrace
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_actual_column_trace (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ)
        (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
        (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * ⌊L⌋₊) → Bool),
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let D := 2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s
      Real.exp (108 * L) * (∑ a ∈ closedTraceFiber Q
        (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs ⌊L⌋₊ x) forward,
        |prohibitedCenteredAverage data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_prohibited_column_trace_total h C 0 (2 * C + 1) (4 * C + 402) W
      hC (by norm_num) (by positivity) (by positivity) hW,
    eventually_trace_slot_budgets C hC, eventually_trace_witness_budgets C hC,
    eventually_trace_absorption, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    L htrace hslots hwitness habs hL hlog
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed gate x forward
  dsimp only
  let k := ⌊L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let n := ⌊L ^ (1 / 12 : ℝ)⌋₊
  let D := 2 * k + n * s
  let F := closedTraceFiber Q
    (actualClosedPairCatalog embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward
  let label (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    actualColumnLabel data hP a.1
  let base (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨0, (data.prime p).pos.trans_le (hB p.val p.property)⟩
  have hklo : L / 2 ≤ (k : ℝ) := hwitness.1
  have hkhi : (k : ℝ) ≤ L := hwitness.2.1
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hR : 0 < 2 * k := by omega
  have hJC : (J : ℝ) ≤ C * Real.log L :=
    (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hs := hslots k J M hkhi hJM
  obtain ⟨_, _, hspos, hslo, hnpos, hnhi, hKn, hKlo, hKhi, hDL, hcover⟩ := hwitness
  have hpairs (a) (ha : a ∈ F) (i) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs :=
    actualColumnCatalog_pairs data embed Q gate x forward a ha i
  have hchains (a) (ha : a ∈ F) :=
    actualColumnCatalog_chains data hprime hdisjoint embed Q gate x forward a ha
  have hb := htrace J M B s D k n (n / 8) H Y Qmax Dmax data hB P Q F hR forward label base
    (actualColumnWeight data u eligible g L K extra forward) (columnCrudeCap L)
    (Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2)) 1 ⟨k, by omega⟩
    u (fun w i => eligible (columnTupleAtNat w i)) g K
    (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) data.residueOrigin
    hJ hklo hkhi hJM hs.1 hs.2.1 hs.2.2 hP hVm hVM hVpoly hmass hPmass hQmass hM
    hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hpairs
    (fun a ha i => hqmax _ (hpairs a ha i))
    (fun a _ i j => hdmax (fun l => a.1 l i) j) (fun _ _ _ _ => rfl)
    (Real.exp_pos _).le le_rfl (by norm_num) (by simp)
    (fun a _ => columnCrudeCap_nonneg L (by linarith) a)
    (fun a _ z => actualColumnWeight_nonneg data u eligible g L K extra forward
      (by linarith) hu a z)
    (fun a _ z => actualColumnWeight_le_cap data u eligible g L K extra forward
      (by linarith) hu hub hg a z)
    (fun a ha => actualColumnCatalog_crude_cost data hP L C (by linarith) hlog hkhi hJC hM
      embed Q gate x forward a ha)
    (fun a _ ha => columnCrudeCap_small L (by linarith) a ha)
    (fun a _ z t ht => actualColumnWeight_independent data hP u eligible g L K extra forward
      hsq hpool hgdep hextra a z t ht)
    (fun a _ z hz => actualColumnWeight_padding data u eligible g L K extra forward a z hz)
    le_rfl (fun a _ ha => hcover J _ hJC ha) hDL hnpos hnhi hKn hKlo hKhi hh hspos hslo
    (fun a ha => (hchains a ha).1) (fun a ha => (hchains a ha).2) (by linarith) hu
    (fun a _ z => actualColumnWeight_le_retained data u eligible g L K extra forward
      (by linarith) hu a z)
  exact habs J k K W _ hJ (by omega) hK hW hb

end TwoPointCorrelations
end MBoundsActualColumnTrace

section MWalksWeightedWordCoefficient
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def centeredWordBits {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (bits : BooleanCube (R * J)) : ℝ :=
  ∏ i : Fin R, ∏ j : Fin J,
    ((if bits (finProdFinEquiv (i, j)) then 1 else 0) - (p i j : ℝ)⁻¹)

lemma centeredWordBits_abs_le {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (bits : BooleanCube (R * J)) :
    |centeredWordBits p bits| ≤ 1 := by
  unfold centeredWordBits
  simp only [abs_prod]
  apply prod_le_one₀
  · intro i _
    positivity
  · intro i _
    apply prod_le_one₀
    · intro j _
      exact abs_nonneg _
    · intro j _
      have hpos : (0 : ℝ) < p i j := by exact_mod_cast (hp i j).pos
      have hone : (1 : ℝ) ≤ p i j := by exact_mod_cast (hp i j).one_lt.le
      have hinv : (p i j : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hone
      cases bits (finProdFinEquiv (i, j)) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · simpa only [zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hpos.le)] using hinv
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (p i j : ℝ)⁻¹)]
        linarith [inv_nonneg.mpr hpos.le]

noncomputable def actualWordCoefficient {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) : ℝ :=
  (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
    (S i.castSucc) (S i.succ)) * centeredWordBits p bits

lemma actualWordCoefficient_abs_le {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 0 ≤ L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤
      ∏ i : Fin R, L * actualPaddingCoefficient (step i).padding := by
  rw [actualWordCoefficient, abs_mul, abs_prod]
  calc
    _ ≤ (∏ i : Fin R, L * actualPaddingCoefficient (step i).padding) * 1 := by
      apply mul_le_mul _ (centeredWordBits_abs_le p hp bits) (abs_nonneg _)
        (prod_nonneg (fun i _ => mul_nonneg hL (actualPaddingCoefficient_nonneg _)))
      apply prod_le_prod₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        rw [abs_of_nonneg (paddingStateDeparture_nonneg Qp Q e eligible L K _ _ _ hL)]
        exact paddingStateDeparture_le Qp Q e eligible L K _ _ _ hL
    _ = _ := mul_one _

lemma actualWordCoefficient_budget {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 4800 ≤ L) (hR : (R : ℝ) ≤ 4 * L)
    (hdeg : ∀ i, ((step i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hu (i : Fin R) : L * actualPaddingCoefficient (step i).padding ≤ Real.exp (401 * L) := by
    have hd : actualPaddingCoefficient (step i).padding ≤ Real.exp (400 * L) := by
      unfold actualPaddingCoefficient
      calc
        _ ≤ (Real.exp 4) ^ (step i).padding.primeFactors.card :=
          pow_le_pow_left₀ (by norm_num) hfour _
        _ = Real.exp ((step i).padding.primeFactors.card * 4) := by rw [Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hdeg i])
    calc
      _ ≤ Real.exp L * Real.exp (400 * L) :=
        mul_le_mul hLexp hd (actualPaddingCoefficient_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (actualWordCoefficient_abs_le Qp Q e eligible L K step p hp hLp S bits).trans
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (401 * L) :=
      prod_le_prod₀ (fun i _ => mul_nonneg hLp (actualPaddingCoefficient_nonneg _)) (fun i _ => hu i)
    _ = Real.exp ((R : ℝ) * (401 * L)) := by simp only [prod_const, card_univ,
      Fintype.card_fin, Real.exp_nat_mul]
    _ ≤ Real.exp (1604 * L ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 401 * L by positivity)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : 1604 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 1604 by linarith) (sq_nonneg L)]

end TwoPointCorrelations
end MWalksWeightedWordCoefficient

section MBoundsActualWordStateIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

def wordVertexSite {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin (R + 1)) : ℤ :=
  n + wordDisplacement h ((List.ofFn step).take i.val)

lemma wordVertexSite_step {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) :
    wordVertexSite h step n i.succ =
      wordVertexSite h step n i.castSucc + (step i).displacement h := by
  unfold wordVertexSite
  rw [wordDisplacement_take, wordDisplacement_take]
  simp only [Fin.val_succ, Fin.val_castSucc, sum_range_succ]
  have he : wordStepDisplacement h (List.ofFn step) i.val = (step i).displacement h := by
    simp [wordStepDisplacement]
  rw [he]
  ring

lemma retainedWord_eq_state_product {R m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) =
      ∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
        (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
        (paddingActiveState Qp e (wordVertexSite h step n i.succ)) := by
  rw [scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  rw [retainedEdgeDeparture_eq_state Qp Q hQp hQ e]
  change paddingStateDeparture Qp Q e eligible L K (step i)
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc + (step i).displacement h)) = _
  rw [← wordVertexSite_step]

noncomputable def wordCenteredBits {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    BooleanCube (R * J) := fun k =>
  let ij := finProdFinEquiv.symm k
  decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc)

lemma wordCenteredBits_apply {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) (j : Fin J) :
    wordCenteredBits w h step n (finProdFinEquiv (i, j)) =
      decide (((w j i).val : ℤ) ∣ wordVertexSite h step n i.castSucc) :=
  congrArg (fun ij : Fin R × Fin J =>
    decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc))
    ((finProdFinEquiv : Fin R × Fin J ≃ Fin (R * J)).symm_apply_apply (i, j))

lemma centeredWord_eq_state_bits {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) =
      centeredWordBits (fun i j => (w j i).val) (wordCenteredBits w h step n) := by
  dsimp only
  rw [scalarWalkProduct_ofFn]
  unfold centeredWordBits
  apply prod_congr rfl
  intro i _
  rw [centeredTuple_column w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  simp only [wordCenteredBits_apply, decide_eq_true_eq]
  rfl

lemma actualWordCoefficient_integer_identity {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordCoefficient Qp Q e eligible L K step (fun i j => (w j i).val)
      (fun i => paddingActiveState Qp e (wordVertexSite h step n i))
      (wordCenteredBits w h step n) =
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) *
      scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) := by
  dsimp only
  rw [actualWordCoefficient, retainedWord_eq_state_product Qp Q hQp hQ e,
    centeredWord_eq_state_bits w forward padding hprime hdisjoint]

end TwoPointCorrelations
end MBoundsActualWordStateIdentity

section MBoundsActualWordInputs
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev ActualWordInput {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) :=
  (Fin (R + 1) × Fin m) ⊕
    ((Fin R × Fin J) ⊕ (Fin (R + 1) × Fin (Fintype.card (ProhibitedInputs data.pairs h s))))

noncomputable def actualWordInputEquiv {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) : ActualWordInput data s R m ≃ Fin (Fintype.card (ActualWordInput data s R m)) :=
  Fintype.equivFin _

noncomputable def actualWordLiterals {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) :
    Fin (Fintype.card (ActualWordInput data s R m)) → ↥(data.P ∪ data.Q) × ℤ := fun i =>
  match (actualWordInputEquiv data s R m).symm i with
  | .inl (r, j) => (⟨(e j).val, mem_union_right _ (e j).property⟩, wordVertexSite h step 0 r)
  | .inr (.inl (r, j)) => (label (r, j), wordVertexSite h step 0 r.castSucc)
  | .inr (.inr (r, j)) =>
      ((data.prohibitedLiteral s j).1, wordVertexSite h step 0 r + (data.prohibitedLiteral s j).2)

noncomputable def actualWordQIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin m) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inl (r, j))

noncomputable def actualWordPIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (k : Fin (R * J)) : Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inl (finProdFinEquiv.symm k)))

noncomputable def actualWordBadIndex {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  actualWordInputEquiv data s R m (.inr (.inr (r, j)))

noncomputable def actualWordIntegerBits {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) :
    BooleanCube (Fintype.card (ActualWordInput data s R m)) :=
  residueCircuitInputs (primeResidueModuli (data.P ∪ data.Q))
    (primeLiteralCoordinate (data.P ∪ data.Q) (actualWordLiterals data s e step label))
    (primeLiteralTest (data.P ∪ data.Q) (actualWordLiterals data s e step label))
    (fun j => (n : ZMod (primeResidueModuli (data.P ∪ data.Q) j)))

lemma actualWordQIndex_eval {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1)) (j : Fin m) :
    actualWordIntegerBits data s e step label n (actualWordQIndex data s R m r j) =
      decide (((e j).val : ℤ) ∣ wordVertexSite h step n r) := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordQIndex, Equiv.symm_apply_apply, wordVertexSite,
    zero_add]
  rfl

lemma actualWordBadIndex_eval {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1))
    (j : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    actualWordIntegerBits data s e step label n (actualWordBadIndex data s R m r j) =
      prohibitedInputAt data.pairs h s (wordVertexSite h step n r) j := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordBadIndex, Equiv.symm_apply_apply,
    ProhibitedPrimeFamily.prohibitedLiteral, prohibitedInputAt, wordVertexSite, zero_add, add_assoc]

lemma actualWordPIndex_eval {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) (n : ℤ) (k : Fin (R * J)) :
    actualWordIntegerBits data s e step label n (actualWordPIndex data s R m k) =
      wordCenteredBits w h step n k := by
  rw [actualWordIntegerBits, primeLiteral_integer_input]
  simp only [actualWordLiterals, actualWordPIndex, Equiv.symm_apply_apply]
  simp only [hlabel, wordCenteredBits, wordVertexSite, zero_add]
  rfl

end TwoPointCorrelations
end MBoundsActualWordInputs

end DyadicChowlaOai007
