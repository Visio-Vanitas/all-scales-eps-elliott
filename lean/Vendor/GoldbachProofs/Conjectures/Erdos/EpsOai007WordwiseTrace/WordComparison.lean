import Conjectures.Erdos.EpsOai007WordwiseTrace.FiniteLaw

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksClosedWordStateMask
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma wordVertexSite_closed {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) :
    wordVertexSite h step n (Fin.last R) = wordVertexSite h step n 0 := by
  simp [wordVertexSite, List.take_of_length_le (by simp : (List.ofFn step).length ≤ R), hclosed]

lemma closed_word_vertex_iff {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    (∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)) ↔
      ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) := by
  constructor
  · intro hi i
    by_cases hb : i.val < R
    · have he : (⟨i.val, hb⟩ : Fin R).castSucc = i := Fin.ext rfl
      simpa only [he] using hi ⟨i.val, hb⟩
    · have he : i = Fin.last R := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he, wordVertexSite_closed h step n hclosed]
      exact hi ⟨0, hR⟩
  · intro hi i
    exact hi i.castSucc

lemma closed_word_mask {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : wordDisplacement h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    scalarWalkProduct h (fun _ z => vertexIndicator keep z) n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then 1 else 0 := by
  rw [scalarWalkProduct_ofFn]
  change (∏ i : Fin R, vertexIndicator keep (wordVertexSite h step n i.castSucc)) = _
  by_cases hv : ∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)
  · have hv' := (closed_word_vertex_iff hR h step n hclosed keep).mp hv
    simp [vertexIndicator, hv, hv']
  · have hv' : ¬∀ i : Fin (R + 1), keep (wordVertexSite h step n i) :=
      fun hh => hv ((closed_word_vertex_iff hR h step n hclosed keep).mpr hh)
    rw [ite_eq_right hv']
    obtain ⟨i, hi⟩ := not_forall.mp hv
    exact prod_eq_zero (mem_univ i) (by simp [vertexIndicator, hi])

lemma closed_actual_word_state {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0)
    (keep : ℤ → Prop) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep)
      n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then
        actualWordCoefficient Qp Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val)
          (fun i => paddingActiveState Qp e (wordVertexSite h step n i)) (wordCenteredBits w h step n)
      else 0 := by
  dsimp only
  rw [show maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut Qp L) h keep =
      fun t z => vertexIndicator keep z *
        signedIntegerWeight Q actualPaddingCoefficient (eligible t.tuple) (actualPaddingVertex Qp)
          (centeredTuple t.tuple.primeFactors) L K (actualPaddingDegreeCut Qp L) h t z *
        vertexIndicator keep (z + t.displacement h) from rfl]
  rw [closed_masked_scalar_word hR h _ n hclosed _ _
    (fun z => by unfold vertexIndicator; split_ifs <;> simp)]
  rw [closed_signed_word_factorization Q actualPaddingCoefficient (fun t => eligible t.tuple)
    (actualPaddingVertex Qp) (fun t => centeredTuple t.tuple.primeFactors) L K
    (fun _ => actualPaddingDegreeCut Qp L) h n
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))
    (actualPaddingVertex_ne_zero Qp)
    (fun t q _ z => centeredTuple_padding_periodic t.tuple.primeFactors h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q z) hclosed]
  rw [← actualWordCoefficient_integer_identity w forward padding hprime hdisjoint Qp Q hQp hQ e]
  rw [closed_word_mask hR h _ n hclosed keep]
  split_ifs <;> simp

end TwoPointCorrelations
end MWalksClosedWordStateMask

section MWalksWordDegreeSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma paddingStateDeparture_degree_of_ne_zero {m : ℕ} (Qp Q : Finset ℕ)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hn : paddingStateDeparture Qp Q e eligible L K t S T ≠ 0) :
    (S.card : ℝ) ≤ 400 * Real.log L ∧ (T.card : ℝ) ≤ 400 * Real.log L := by
  unfold paddingStateDeparture at hn
  split_ifs at hn with hh
  · exact ⟨hh.2.2.2.1.2, hh.2.2.2.2.2⟩
  · contradiction

lemma all_vertices_of_endpoint_pairs {R : ℕ} (hR : 0 < R)
    (P : Fin (R + 1) → Prop) (hP : ∀ i : Fin R, P i.castSucc ∧ P i.succ) :
    ∀ i, P i := by
  cases R with
  | zero => omega
  | succ R =>
    intro i
    by_cases hi : i.val < R + 1
    · have he : (⟨i.val, hi⟩ : Fin (R + 1)).castSucc = i := Fin.ext rfl
      simpa only [he] using (hP ⟨i.val, hi⟩).1
    · have he : (Fin.last R).succ = i := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      simpa only [he] using (hP (Fin.last R)).2

lemma actualWordCoefficient_degree_of_ne_zero {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hn : actualWordCoefficient Qp Q e eligible L K step p S bits ≠ 0) :
    ∀ i, ((S i).card : ℝ) ≤ 400 * Real.log L := by
  have hprod : (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
      (S i.castSucc) (S i.succ)) ≠ 0 := (mul_ne_zero_iff.mp hn).1
  apply all_vertices_of_endpoint_pairs hR
  intro i
  apply paddingStateDeparture_degree_of_ne_zero Qp Q e eligible L K (step i)
  exact (prod_ne_zero_iff.mp hprod) i (mem_univ i)

lemma actualWordCoefficient_truncation {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hL : 1 ≤ L) :
    (if ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊
      then actualWordCoefficient Qp Q e eligible L K step p S bits else 0) =
      actualWordCoefficient Qp Q e eligible L K step p S bits := by
  by_cases hn : actualWordCoefficient Qp Q e eligible L K step p S bits = 0
  · simp [hn]
  · have hcard := actualWordCoefficient_degree_of_ne_zero Qp Q e eligible L K step p S bits hR hn
    have hm : ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊ := fun i =>
      (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))).mpr (hcard i)
    exact ite_eq_left hm

end TwoPointCorrelations
end MWalksWordDegreeSupport

section MBoundsActualWordBoolean
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def actualWordBoolean {h J M R m : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (Q : Finset ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → ℕ) (eligible : ℕ → ℕ → Prop) (L K : ℝ)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) : ℝ :=
  let S := fun r => activeState (fun i => x (actualWordQIndex data s R m r i))
  if (∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊) ∧
      (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m)).eval x = true
    then actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step p S
      (fun k => x (actualWordPIndex data s R m k))
    else 0

lemma actualWordBoolean_integer {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ retainedPrimeDivisors data.Q) (e : Fin m ≃ data.Q)
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (eligible : ℕ → ℕ → Prop) (L K : ℝ) (hL : 1 ≤ L) (n : ℤ)
    (hR : 0 < R) (hclosed : wordDisplacement h (columnTupleWord w forward padding) = 0) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K
      (actualWordIntegerBits data s e step label n) =
    scalarWalkProduct h
      (maskedSignedIntegerWeight Q actualPaddingCoefficient eligible (actualPaddingVertex data.Q)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => actualPaddingDegreeCut data.Q L)
        h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z))
      n (List.ofFn step) := by
  dsimp only
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let x := actualWordIntegerBits data s e step label n
  have hS (r : Fin (R + 1)) :
      activeState (fun i => x (actualWordQIndex data s R m r i)) =
        paddingActiveState data.Q e (wordVertexSite h step n r) := by
    unfold paddingActiveState
    congr 1
    funext i
    exact actualWordQIndex_eval data s e step label n r i
  have hbits : (fun k => x (actualWordPIndex data s R m k)) = wordCenteredBits w h step n :=
    funext (actualWordPIndex_eval data s e w step label hlabel n)
  have hmask : (prohibitedWordKeepCircuit data.pairs h s
      (actualWordBadIndex data s R m)).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (wordVertexSite h step n r) :=
    prohibitedWordKeepCircuit_eval data.pairs h s data.whole_squarefree _ _ x
      (actualWordBadIndex_eval data s e step label n)
  rw [closed_actual_word_state w forward padding hprime hdisjoint data.Q Q
    data.primeQ hQ e eligible L K h n hR hclosed]
  change actualWordBoolean data s Q e step (fun i j => (w j i).val) eligible L K x = _
  simp only [actualWordBoolean, hS, hbits, hmask]
  let S := fun r => paddingActiveState data.Q e (wordVertexSite h step n r)
  let coeff := actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step
    (fun i j => (w j i).val) S (wordCenteredBits w h step n)
  have ht : (if ∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊ then coeff else 0) = coeff :=
    actualWordCoefficient_truncation data.Q Q e (fun t => eligible t.tuple) L K step
      (fun i j => (w j i).val) S _ hR hL
  dsimp only [S, coeff, step] at ht ⊢
  by_cases hm : ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (wordVertexSite h (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)) n r)
  · simpa [hm] using ht
  · simp [hm]

end TwoPointCorrelations
end MBoundsActualWordBoolean

section MBoundsActualWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma ProhibitedPrimeFamily.pair_primeFactors_card {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (dq : ℕ × ℕ) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hdq).ne_zero
    (data.tuple_squarefree _ hdq).ne_zero]
  have hh := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card _ hdq] at hh
  have hq := data.padding_card _ hdq
  omega

end TwoPointCorrelations
end MBoundsActualWordComparison

section MBoundsActualAffineWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_actual_affine_word_comparison (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M R s B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → ((J + M : ℕ) : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      0 < R → ((R + 1 : ℕ) : ℝ) ≤ 4 * L → ((R * J : ℕ) : ℝ) ≤ L ^ 2 →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (P : Fin J → Finset ℕ)
        (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ i, ((padding i).primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (label : Fin R × Fin J → ↥(data.P ∪ data.Q)),
      (∀ i j, (label (i, j)).val = (w j i).val) →
      wordDisplacement h (columnTupleWord w forward padding) = 0 →
      ∀ (eligible : ℕ → ℕ → Prop) (K : ℝ) (a l N : ℕ),
      (∀ p ∈ data.P ∪ data.Q, l.Coprime p) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
        (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
        (fun _ => actualPaddingDegreeCut data.Q L) h
        (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
          (columnTupleWord w forward padding)) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward padding))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcomp⟩ := hBr.eventually_affine_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro h J M R s B data hB hpool hBL hs hJM hpairs hR hRL hRJ Q hQ P w forward padding
    hprime hdisjoint hdeg label hlabel hclosed eligible K a l N hl hN
  let m := Fintype.card ↥data.Q
  let e : Fin m ≃ data.Q := (Fintype.equivFin ↥data.Q).symm
  let primes := data.P ∪ data.Q
  let modulus := primeResidueModuli primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(primeResidueModuli_prime primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let literal := actualWordLiterals data s e step label
  let F := fun z : ∀ i, ZMod (modulus i) => actualWordBoolean data s Q e step
    (fun i j => (w j i).val) eligible L K
    (residueCircuitInputs modulus (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal) z)
  have hp : ∀ p ∈ primes, p.Prime := fun p hp => data.prime ⟨p, hp⟩
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hb := primePool_card_bound primes hp B hB
    have hb' : (primes.card : ℝ) ≤ B := by exact_mod_cast hb
    simpa only [Fintype.card_coe] using hb'.trans hBL
  have hm : (m : ℝ) ≤ Real.exp L := by
    have he : m = data.Q.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    rw [he]
    have hq : (data.Q.card : ℝ) ≤ primes.card := by
      exact_mod_cast card_le_card (subset_union_right : data.Q ⊆ primes)
    exact hq.trans (by simpa only [Fintype.card_coe] using hcard)
  have hpzero : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L := by
    intro i
    exact primeResidueModuli_bound primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hR' : (R : ℝ) ≤ 4 * L := by push_cast at hRL; linarith
  have hsize := prohibitedWordKeepCircuit_size_budget data.pairs h s (J + M)
    (actualWordBadIndex data s R m) L (by linarith) hRL hs hJM hpairs
    (data.pair_primeFactors_card)
  have hc := hcomp (Fintype.card primes) modulus hpzero (by linarith)
    (primeResidueModuli_coprime primes hp) hmod (R + 1) m (R * J) _ ⌊400 * Real.log L⌋₊
    hm (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hRL hRJ
    (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal)
    (actualWordQIndex data s R m) (actualWordPIndex data s R m)
    (actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val))
    (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m))
    (fun b => actualWordCoefficient_budget data.Q Q e (fun t => eligible t.tuple) L K step _
      (fun i j => hprime j _ (w j i).property) hL hR' hdeg _ _)
    ((prohibitedWordKeepCircuit_depth data.pairs h s _).trans (by norm_num)) hsize a l N (fun i => hl _ ((Fintype.equivFin primes).symm i).property) hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hc
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
    (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
    (fun _ => actualPaddingDegreeCut data.Q L) h
    (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) =
      scalarWalkProduct h weight n (columnTupleWord w forward padding) :=
    actualWordBoolean_integer data s Q hQ e w forward padding hprime hdisjoint label hlabel
      eligible L K (by linarith) n hR hclosed
  have hmodel : (data.residueLaw B hB).average (fun r =>
      scalarWalkProduct h weight (data.residueOrigin r) (columnTupleWord w forward padding)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext r
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
      (columnTupleWord w forward padding)) =
      (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using
      (hF (a + l * x.val)).symm
  rw [hsample]
  exact hc

end TwoPointCorrelations
end MBoundsActualAffineWordComparison

end DyadicChowlaOai007
