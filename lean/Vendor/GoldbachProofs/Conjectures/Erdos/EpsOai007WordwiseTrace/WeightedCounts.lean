import Conjectures.Erdos.EpsOai007WordwiseTrace.WitnessCatalogs

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MBoundsPrimeWordEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev PrimeWordEncoding (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)

namespace PrimeWordEncoding

variable {R T : ℕ} {P Q : Finset ℕ}

def decode (e : PrimeWordEncoding R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))

noncomputable def weight (e : PrimeWordEncoding R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹

lemma weight_nonneg (e : PrimeWordEncoding R T P Q) : 0 ≤ e.weight := by
  unfold weight
  exact prod_nonneg (fun _ _ => by positivity)

theorem covers (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    ∃ e : PrimeWordEncoding R T P Q, e.decode = List.ofFn w ∧
      e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
      Function.Injective (fun z => (e.2.2.1 z).val) ∧
      e.weight = ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := actual_code_pool_assignments w P Q hP hQ
  let c := (actualPrimeSlotData w).code
  let e : PrimeWordEncoding R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, actualPrimeSlotData_code_kindConsistent w hd,
    actualPrimeSlotData_code_rowInjective w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.numericalWord_encode]
    exact actualPrimeSlotData_word w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (actualPrimeSlotData w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [joinCoordinates_mem] using hz
    intro u v huv
    apply Subtype.ext
    apply (actualPrimeSlotData w).code_value_injective
    change (actualPrimeSlotData w).prime u.val.val = (actualPrimeSlotData w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, ((joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
    rw [hab]
    exact actual_code_reciprocal_weight w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)

end PrimeWordEncoding

theorem finite_decoding_weight_bound {W C : Type*} [DecidableEq W] [Fintype C]
    (F : Finset W) (decode : C → W) (weight : W → ℝ) (cost : C → ℝ)
    (hcost : ∀ c, 0 ≤ cost c)
    (hcover : ∀ w ∈ F, ∃ c, decode c = w ∧ weight w ≤ cost c) :
    (∑ w ∈ F, weight w) ≤ ∑ c, cost c := by
  let choose (w : F) : C := Classical.choose (hcover w.val w.property)
  have hchoose (w : F) : decode (choose w) = w.val ∧ weight w.val ≤ cost (choose w) :=
    Classical.choose_spec (hcover w.val w.property)
  have hinj : Function.Injective choose := by
    intro u v h
    apply Subtype.ext
    exact (hchoose u).1.symm.trans ((congrArg decode h).trans (hchoose v).1)
  calc
    _ = ∑ w : F, weight w.val := (Finset.sum_coe_sort F weight).symm
    _ ≤ ∑ c, cost c := sum_le_sum_of_injOn choose
      (fun u _ v _ h => hinj h) (subset_univ _)
      (fun w _ => (hchoose w).2) (fun c _ _ => hcost c)

end TwoPointCorrelations
end MBoundsPrimeWordEncoding

section MBoundsEncodedPrimeSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem PrimeWordEncoding.divisor_support_subset {R T : ℕ} {P Q : Finset ℕ}
    (e : PrimeWordEncoding R T P Q)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    wordDivisorPrimeSupport e.decode ⊆ P ∪ Q := by
  let c := e.2.1
  let value := joinCoordinates c.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val)
  have hv (z : c.usedClasses) : value z ∈ P ∪ Q := by
    by_cases hz : z ∈ c.tupleClasses
    · exact mem_union_left _ (by simpa only [value, joinCoordinates, hz, dite_true]
        using (e.2.2.1 ⟨z, hz⟩).property)
    · exact mem_union_right _ (by simpa only [value, joinCoordinates, hz, dite_false]
        using (e.2.2.2 ⟨z, hz⟩).property)
  have hpv (z : c.usedClasses) : (value z).Prime := by
    rcases mem_union.mp (hv z) with hz | hz
    · exact hP _ hz
    · exact hQ _ hz
  intro q hq
  have hm : ∃ i : Fin R, q ∈
      ((c.primeData value).factor i true * (c.primeData value).factor i false).primeFactors := by
    change q ∈ wordDivisorPrimeSupport (c.primeData value).word at hq
    simpa only [wordDivisorPrimeSupport, PrimeSlotData.word, mem_biUnion,
      List.mem_toFinset, List.mem_ofFn, exists_exists_eq_and] using hq
  obtain ⟨i, hi⟩ := hm
  have hprime := (Nat.mem_primeFactors.mp hi).1
  have hdvd := (Nat.mem_primeFactors.mp hi).2.1
  have hf (b : Bool) (hd : q ∣ (c.primeData value).factor i b) : q ∈ P ∪ Q := by
    obtain ⟨j, _, hj⟩ := (hprime.prime.dvd_finsetProd_iff
      (c.primeData value).prime).mp hd
    have he : q = value (c.classAt j) :=
      (Nat.prime_dvd_prime_iff_eq hprime (hpv (c.classAt j))).mp hj
    rw [he]
    exact hv _
  rcases hprime.dvd_mul.mp hdvd with hd | hd
  · exact hf true hd
  · exact hf false hd

end TwoPointCorrelations
end MBoundsEncodedPrimeSupport

section MBoundsResampledWitnesses
namespace TwoPointCorrelations

open Finset
open scoped Classical

def ResampledWitnessEvent {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ) (value : ι → ℕ) : Prop :=
  Function.Injective value ∧
  (∀ j, (value j).Prime) ∧
  (∀ i, MinimalWord (ForwardProhibited h s supply) ((word i).resample value).word) ∧
  (∀ i t, t ∈ ((word i).resample value).word → Squarefree t.tuple) ∧
  (∀ i t, t ∈ ((word i).resample value).word → t.tuple.primeFactors.card = J) ∧
  (∀ i p j, TuplePrimeAt ((word i).resample value).word p j →
    ¬p ∣ h ∧ ∀ t ∈ ((word i).resample value).word, ¬p ∣ t.padding) ∧
  (∀ i, value (mark i) ∈ wordPrimeSupport ((word i).resample value).word) ∧
  (∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport ((word j).resample value).word) ∧
  (∀ i v, TuplePrimeAt (main.resample value).word (value (mark i)) v → v = position i) ∧
  ∃ x : ℤ, ∀ i, PositiveWord h
    (x + wordDisplacement h ((main.resample value).word.take (attachment i)))
    ((word i).resample value).word

lemma resampled_witness_metadata {n K h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n) (horder : Monotone attachment)
    (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (value : ι → ℕ) (hevent : ResampledWitnessEvent main word h s J supply mark attachment position value) :
    ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  rcases hevent with ⟨hinj, hprime, hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, x, hpositive⟩
  obtain ⟨d, hd, ht, hh⟩ := witness_system_metadata
    (main.resample value) (fun i => (word i).resample value) value hinj hprime
    (main.resample_realizes value) (fun i => (word i).resample_realizes value)
    mark attachment position hsize hminimal hsq hcard hsupport hmark hprivate horder
    (by simpa only [LabeledPrimeWord.resample_length] using hbound) hmain
    (by simpa only [LabeledPrimeWord.resample_length] using hmainLength)
    (by simpa only [LabeledPrimeWord.resample_length] using hwordLength) x hpositive
  exact ⟨d, hd,
    (d.triangular_pattern (main.resamplePattern value) (fun i => (word i).resamplePattern value) h).mp ht,
    (d.holds_pattern (main.resamplePattern value) (fun i => (word i).resamplePattern value) h _).mp hh⟩

end TwoPointCorrelations
end MBoundsResampledWitnesses

section MBoundsExistentialWitnesses
namespace TwoPointCorrelations

open Finset
open scoped Classical

def HasResampledWitnesses {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) (value : ι → ℕ) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.word.length) ∧
      ResampledWitnessEvent main word h s J supply mark attachment position value

theorem has_resampled_witnesses_reciprocal_bound {n K h s J N : ℕ}
    {supply : ℕ → ℕ → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (hsize : 8 * K ≤ n) (hmainLength : main.word.length ≤ N)
    (hwordLength : ∀ i, (word i).word.length ≤ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ a : ι → P, if HasResampledWitnesses main word h s J supply
      (fun z => (a z).val) then ∏ z, ((a z).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  apply le_trans _ (witness_metadata_reciprocal_bound n N K h main word P hP hV
    H B hH hB hlo hhi hdelta)
  apply sum_le_sum
  intro a _
  by_cases he : HasResampledWitnesses main word h s J supply (fun z => (a z).val)
  · obtain ⟨mark, attachment, position, horder, hbound, hevent⟩ := he
    have hd := resampled_witness_metadata main word mark attachment position hsize horder
      hbound hmainLength hwordLength (fun z => (a z).val) hevent
    have hd' : ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧
        d.Triangular main word h ∧ d.Holds main word h (integerPrimeAssignment Subtype.val a) := hd
    simp only [ite_eq_left (show HasResampledWitnesses main word h s J supply
      (fun z => (a z).val) from ⟨mark, attachment, position, horder, hbound, hevent⟩),
      ite_eq_left hd']
    exact le_rfl
  · simp only [he, ite_false]
    split_ifs <;> positivity

end TwoPointCorrelations
end MBoundsExistentialWitnesses

section MBoundsNumericalWitnessEvent
namespace TwoPointCorrelations

def NumericalWitnessEvent {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, MinimalWord (ForwardProhibited h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ wordPrimeSupport (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, PositiveWord h
      (x + wordDisplacement h (main.take (attachment i))) (word i)

lemma has_resampled_witnesses_iff {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) (value : ι → ℕ) :
    HasResampledWitnesses main word h s J supply value ↔
      NumericalWitnessEvent (main.resample value).word
        (fun i => ((word i).resample value).word) value h s J supply := by
  simp only [HasResampledWitnesses, NumericalWitnessEvent, ResampledWitnessEvent,
    LabeledPrimeWord.resample_length]

lemma CrudeWordCode.segment_resample_word {R N : ℕ} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective)
    (a : c.tupleClasses → ℕ) (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ)
    (start len : ℕ) :
    (((c.labeledWord b).segment start len).resample a).word =
      ((c.numericalWord (joinCoordinates c.tupleClasses a b)).drop start).take len := by
  rw [LabeledPrimeWord.segment_resample_word, c.labeledWord_resample hc hi]

end TwoPointCorrelations
end MBoundsNumericalWitnessEvent

section MBoundsResidueWitnessHybrid
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem selected_residue_witnesses_and_hybrid {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J T : ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hnonzero : selectedMixedDifference S a
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0)
    (hT : T * (s * J) < S.card) :
    ∃ index : Fin T → W, Function.Injective index ∧
      NumericalWitnessEvent main (fun i => word (index i)) p h s J supply ∧
      ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
        ∀ i, AttachedResiduePositiveWord p h (word (index i))
          (wordDisplacement h (main.take (attachment (index i)))) B y := by
  let I : W → (S → Fin B) → Bool := fun w z => decide
    (AttachedResiduePositiveWord p h (word w)
      (wordDisplacement h (main.take (attachment w))) B
      (joinCoordinates S z (fun i => x i)))
  have hdepends (w) : DependsOn (wordCoordinateSupport (fun i : S => p i) (word w)) (I w) :=
    attached_residue_test_depends S p h B (word w) _ (hsq w)
      (fun i _ => hprime i) (fun i hi => hpad i hi w) _
  have hn : mixedDifference (fun i : S => a i) (witnessAvoidance I) (fun i : S => x i) ≠ 0 :=
    hnonzero
  obtain ⟨index, hindex, horder, H, hI, mark, _hmark, hprivate⟩ :=
    ordered_numerical_witness_cover (fun i : S => p i) (hinj.comp Subtype.val_injective)
      word attachment I (fun i : S => a i) (fun i : S => x i) hdepends hn s J T hlen hsq
      (fun w t ht => (hcard w t ht).le) (by simpa only [Fintype.card_coe] using hT)
  let hybrid := joinCoordinates S (forceCoordinates H (fun i : S => a i) (fun i : S => x i))
    (fun i => x i)
  have htests (i : Fin T) : AttachedResiduePositiveWord p h (word (index i))
      (wordDisplacement h (main.take (attachment (index i)))) B hybrid := by
    have hi := hI i
    exact of_decide_eq_true hi
  obtain ⟨origin, horigin⟩ := attached_residue_words_common_origin T B h p hprime hinj hybrid
    (fun i => word (index i)) (fun i => wordDisplacement h (main.take (attachment (index i))))
    (fun i => hdivsq (index i)) (fun i => hcover (index i)) htests
  refine ⟨index, hindex, ?_, hybrid, ?_, htests⟩
  · refine ⟨(fun i => (mark i).val), (fun i => attachment (index i)),
      (fun i => position (mark i)), horder, (fun i => hatt (index i)), hinj, hprime,
      (fun i => hminimal (index i)), (fun i => hsq (index i)), (fun i => hcard (index i)),
      (fun i => hsupport (index i)), ?_, ?_, ?_, origin, horigin⟩
    · intro i
      exact (mem_wordPrimeSupport_iff _ _ (hsq (index i))).mpr (hprivate i).1
    · intro i j hji hmem
      exact (hprivate i).2 j hji ((mem_wordPrimeSupport_iff _ _ (hsq (index j))).mp hmem)
    · intro i v hv
      exact hmain (mark i) v hv
  · intro i hi
    simp only [hybrid, joinCoordinates, hi, dite_false]

end TwoPointCorrelations
end MBoundsResidueWitnessHybrid

section MBoundsSplitBadWordSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sum_reciprocal_assignments {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = primeHarmonicMass P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, primeHarmonicMass] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm

lemma reciprocal_product_join {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → ℕ) (b : {i // i ∉ S} → ℕ) :
    (∏ i, ((joinCoordinates S a b i : ℕ) : ℝ)⁻¹) =
      (∏ i : S, (a i : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (b i : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinCoordinates_mem, joinCoordinates_notMem]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]

end TwoPointCorrelations
end MBoundsSplitBadWordSum

section MBoundsBadCatalogCost
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace CrudeWordCode

variable {R N : ℕ}

lemma tuple_padding_class_count (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} =
        Fintype.card c.usedClasses := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (fun z => z ∈ c.tupleClasses))

lemma class_count_le_slots (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ N := by
  rw [c.tuple_padding_class_count]
  simpa only [Fintype.card_fin] using
    (Fintype.card_subtype_le (fun z : Fin N => z ∈ c.usedClasses))

lemma class_mass_le (c : CrudeWordCode R N R) {VP VQ A : ℝ}
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) (hPA : VP ≤ A) (hQA : VQ ≤ A)
    (hA : 1 ≤ A) :
    VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ A ^ N := by
  calc
    _ ≤ A ^ Fintype.card c.tupleClasses *
        A ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} :=
      mul_le_mul (pow_le_pow_left₀ hP hPA _) (pow_le_pow_left₀ hQ hQA _)
        (pow_nonneg hQ _) (pow_nonneg (zero_le_one.trans hA) _)
    _ = A ^ (Fintype.card c.tupleClasses +
        Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := (pow_add _ _ _).symm
    _ ≤ A ^ N := pow_le_pow_right₀ hA c.class_count_le_slots

end CrudeWordCode

lemma short_log_le_square (s : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log L) : Real.log L ≤ s * (Real.log L) ^ 2 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sq_nonneg (Real.log L))]

lemma short_polynomial_exp_bound (s k : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    L ^ k ≤ Real.exp ((k : ℝ) * s * (Real.log L) ^ 2) := by
  calc
    _ = Real.exp ((k : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (short_log_le_square s L hs hlog)
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith

lemma short_crudeWordCode_bound (R N s : ℕ) (L C : ℝ)
    (hlog : 1 ≤ Real.log L) (hR : R ≤ s)
    (hslots : (N : ℝ) ≤ C * s * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeWordCode R N R) : ℝ) ≤
      Real.exp ((1 + 5 * C) * s * (Real.log L) ^ 2) := by
  have hlog2 : Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have hr : (R : ℝ) ≤ s := by exact_mod_cast hR
    linarith
  have hlogR : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hRpoly
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h1 : (R : ℝ) * Real.log 2 ≤ s * Real.log L :=
    mul_le_mul (by exact_mod_cast hR) hlog2
      (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h4 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h5 := mul_le_mul_of_nonneg_right hslots (show 0 ≤ Real.log L by linarith)
  have h6 : (s : ℝ) * Real.log L ≤ s * (Real.log L) ^ 2 := by
    have hh : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  apply (card_crudeWordCode_exp R N R).trans
  apply Real.exp_le_exp.mpr
  nlinarith

open Filter

end TwoPointCorrelations
end MBoundsBadCatalogCost

section MBoundsCrudeNumericalWordSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma split_assignment_reciprocal_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (P Q : Finset ℕ) :
    (∑ a : S → P, ∑ b : {i // i ∉ S} → Q,
      ∏ i, ((joinCoordinates S (fun z => (a z).val) (fun z => (b z).val) i : ℕ) : ℝ)⁻¹) =
      primeHarmonicMass P ^ Fintype.card S *
        primeHarmonicMass Q ^ Fintype.card {i // i ∉ S} := by
  simp only [reciprocal_product_join]
  calc
    _ = (∑ a : S → P, ∏ i, ((a i).val : ℝ)⁻¹) *
        (∑ b : {i // i ∉ S} → Q, ∏ i, ((b i).val : ℝ)⁻¹) := by
      exact (sum_mul_sum _ _ _ _).symm
    _ = _ := by rw [sum_reciprocal_assignments, sum_reciprocal_assignments]

lemma primeWordEncoding_weight_sum (R T : ℕ) (P Q : Finset ℕ) :
    (∑ e : PrimeWordEncoding R T P Q, e.weight) =
      ∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        primeHarmonicMass P ^ Fintype.card c.tupleClasses *
          primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro n _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  change (∑ a : c.tupleClasses → P, ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
    ∏ z : c.usedClasses,
      ((joinCoordinates c.tupleClasses (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
  exact split_assignment_reciprocal_sum c.tupleClasses P Q

theorem primeWordEncoding_weight_le (R T : ℕ) (P Q : Finset ℕ) (U : ℝ)
    (hU : 1 ≤ U) (hP : primeHarmonicMass P ≤ U) (hQ : primeHarmonicMass Q ≤ U) :
    (∑ e : PrimeWordEncoding R T P Q, e.weight) ≤
      (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  rw [primeWordEncoding_weight_sum, sum_mul]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ ∑ _c : CrudeWordCode R n.val R, U ^ T := by
      apply sum_le_sum
      intro c _
      exact (c.class_mass_le (by unfold primeHarmonicMass; positivity)
        (by unfold primeHarmonicMass; positivity) hP hQ hU).trans
        (pow_le_pow_right₀ hU (by omega))
    _ = _ := by simp

theorem numerical_word_reciprocal_sum_le (R T : ℕ) (P Q : Finset ℕ)
    (F : Finset (Fin R → SignedStep)) (weight : List SignedStep → ℝ) (W U : ℝ)
    (hW : 0 ≤ W) (hU : 1 ≤ U)
    (hP : primeHarmonicMass P ≤ U) (hQ : primeHarmonicMass Q ≤ U)
    (hweight : ∀ w ∈ F, weight (List.ofFn w) ≤ W)
    (hT : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Squarefree (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Squarefree (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (∑ w ∈ F, weight (List.ofFn w) *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹) ≤
      W * (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  let mass (w : List SignedStep) := ∏ p ∈ wordDivisorPrimeSupport w, (p : ℝ)⁻¹
  have hcover : ∀ w ∈ F.image List.ofFn, ∃ e : PrimeWordEncoding R T P Q,
      e.decode = w ∧ weight w * mass w ≤ W * e.weight := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨e, he, _, _, _, hmass⟩ := PrimeWordEncoding.covers w (hT w hw)
      (ht w hw) (hq w hw) (htP w hw) (hqQ w hw) (hd w hw)
    refine ⟨e, he, ?_⟩
    rw [hmass]
    exact mul_le_mul_of_nonneg_right (hweight w hw) (by dsimp [mass]; positivity)
  calc
    _ = ∑ w ∈ F.image List.ofFn, weight w * mass w := by
      rw [sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
    _ ≤ ∑ e : PrimeWordEncoding R T P Q, W * e.weight :=
      finite_decoding_weight_bound (F.image List.ofFn) PrimeWordEncoding.decode
        (fun w => weight w * mass w) (fun e => W * e.weight)
        (fun e => mul_nonneg hW e.weight_nonneg) hcover
    _ = W * ∑ e : PrimeWordEncoding R T P Q, e.weight := (mul_sum _ _ _).symm
    _ ≤ W * ((∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T) :=
      mul_le_mul_of_nonneg_left (primeWordEncoding_weight_le R T P Q U hU hP hQ) hW
    _ = _ := by ring

theorem crude_numerical_cost_exp_bound (R T b : ℕ)
    (L C U : ℝ) (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ b) :
    (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T ≤
      Real.exp ((3 + 5 * C + b * C) * R * (Real.log L) ^ 2) := by
  have hcode (n : Fin (T + 1)) :
      (Fintype.card (CrudeWordCode R n.val R) : ℝ) ≤
        Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
    have hn : n.val ≤ T := by omega
    have hnr : (n.val : ℝ) ≤ T := by exact_mod_cast hn
    exact short_crudeWordCode_bound R n.val R L C hlog le_rfl
      (hnr.trans hslots) (by linarith) hRpoly
  have hcount : (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) ≤
      Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ ((T : ℝ) + 1) * Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          (sum_le_sum (s := (univ : Finset (Fin (T + 1)))) (fun n _ => hcode n))
      _ ≤ Real.exp (2 * R * (Real.log L) ^ 2) *
          Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact hT.trans (by
          simpa using short_polynomial_exp_bound R 2 L hR hL hlog)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmass : U ^ T ≤ Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ b) ^ T := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp ((T : ℝ) * b * Real.log L) := by
        rw [← pow_mul, ← Real.exp_log hL, ← Real.exp_nat_mul, Real.log_exp]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hslots
          (show 0 ≤ (b : ℝ) * Real.log L by positivity)
        nlinarith
  calc
    _ ≤ Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) *
        Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) :=
      mul_le_mul hcount hmass (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MBoundsCrudeNumericalWordSum

section MBoundsCrudeTraceCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem crude_trace_catalog_exp_bound (R T S : ℕ) (P Q : Finset ℕ)
    (F : Finset (Fin R → SignedStep)) (L C Couter Csingle outer : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hRscale : (R : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hCe : 0 ≤ Couter)
    (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hext : outer ≤ Real.exp (Couter * L))
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : primeHarmonicMass P ≤ L ^ (2 : ℕ)) (hQ : primeHarmonicMass Q ≤ L ^ (2 : ℕ))
    (hactual : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Squarefree (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Squarefree (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hpad : ∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∑ w ∈ F, crudeTraceWeight R S (fun i => (w i).padding) L outer *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹) ≤
      Real.exp ((Couter + Csingle + 408 + 14 * C) * L * (Real.log L) ^ 2) := by
  let W := Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2)
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hweight (w) (hw : w ∈ F) :
      crudeTraceWeight R S (fun i => (w i).padding) L outer ≤ W :=
    crudeTraceWeight_exp_bound R S (fun i => (w i).padding) L outer Couter Csingle
      hL hlog hRscale hS hCe hext (hpad w hw)
  have hm := numerical_word_reciprocal_sum_le R T P Q F (fun _ => 1) 1 (L ^ (2 : ℕ))
    (by norm_num) (one_le_pow₀ hL) hP hQ (fun _ _ => le_rfl)
    hactual ht hq htP hqQ hd
  simp only [one_mul] at hm
  have hc := crude_numerical_cost_exp_bound R T 2 L C (L ^ (2 : ℕ)) hR
    (lt_of_lt_of_le zero_lt_one hL) hlog hslots hT hRpoly (one_le_pow₀ hL) le_rfl
  have hc' : (∑ w ∈ F, ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹) ≤
      Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) := by
    apply (hm.trans hc).trans
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right hRscale
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    nlinarith
  calc
    _ ≤ ∑ w ∈ F, W * ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹ := by
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_right (hweight w hw) (by positivity)
    _ = W * ∑ w ∈ F, ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ W * Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left hc' hW
    _ = _ := by dsimp [W]; rw [← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MBoundsCrudeTraceCatalog

section MBoundsFamilyPatternSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem same_family_patterns_reciprocal_sum {I : Type*} [Fintype I] [DecidableEq I]
    {R : ℕ} (P : I → Finset ℕ)
    (F : Finset (((j : I) → Fin R → P j))) (template : ((j : I) → Fin R → P j))
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, (∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹)) ≤
      ∏ j, primeHarmonicMass (P j) ^ (univ.image (template j)).card := by
  let C (j : I) := univ.image (template j)
  let rep (j : I) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : I) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : I) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ((j : I) → Fin R → P j)) (hw : w ∈ F) (j : I) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : ((j : I) → Fin R → P j)) : (j : I) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : ((j : I) → Fin R → P j)) (hw : w ∈ F) :
      (∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹) = ∏ j, ∏ c : C j, ((encode w j c).val : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro j _
    have himage : univ.image (fun c : C j => w j (rep j c)) = univ.image (w j) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep j c, mem_univ _, rfl⟩
      · rintro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify j i, mem_univ _, (hconstant w hw j i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep j c).symm.trans (((hpattern w hw j _ _).mp hcd).trans (hrep j d))
  calc
    _ = ∑ z ∈ F.image encode, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl hweight
    _ ≤ ∑ z : (j : I) → C j → P j, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, ((z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using sum_reciprocal_assignments (ι := C j) (P j)

end TwoPointCorrelations
end MBoundsFamilyPatternSum

section MBoundsCoordinateFiberSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

def outsideCoordinate {I : Type*} {β : I → Type*} (j : I) (w : ∀ i, β i) :
    (i : {i // i ≠ j}) → β i := fun i => w i

lemma update_eq_of_outside_eq {I : Type*} [DecidableEq I] {β : I → Type*}
    (j : I) (u v : ∀ i, β i) (h : outsideCoordinate j u = outsideCoordinate j v) :
    Function.update u j (v j) = v := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · rw [Function.update_of_ne hi]
    exact congrFun h ⟨i, hi⟩

theorem coordinate_fiber_sum_bound {I : Type*} [Fintype I] [DecidableEq I]
    {β : I → Type*} [∀ i, DecidableEq (β i)]
    (F : Finset (∀ i, β i)) (j : I) (weight : (i : I) → β i → ℝ)
    (hw : ∀ i x, 0 ≤ weight i x) (M : ℝ)
    (hfiber : ∀ x ∈ F.image (outsideCoordinate j),
      (∑ v ∈ (F.filter (fun w => outsideCoordinate j w = x)).image (fun w => w j),
        weight j v) ≤ M) :
    (∑ w ∈ F, ∏ i, weight i (w i)) ≤
      M * ∑ x ∈ F.image (outsideCoordinate j), ∏ i, weight i.val (x i) := by
  let fiber (x : (i : {i // i ≠ j}) → β i) :=
    F.filter (fun w => outsideCoordinate j w = x)
  have hsplit (w : ∀ i, β i) :
      (∏ i, weight i (w i)) = weight j (w j) *
        ∏ i : {i // i ≠ j}, weight i.val (outsideCoordinate j w i) := by
    rw [← mul_prod_erase univ (fun i => weight i (w i)) (mem_univ j)]
    congr 1
    exact prod_subtype (univ.erase j) (by simp) (fun i => weight i (w i))
  have hinj (x : (i : {i // i ≠ j}) → β i) :
      Set.InjOn (fun w : ∀ i, β i => w j) (fiber x) := by
    intro u hu v hv he
    funext i
    by_cases hi : i = j
    · subst i
      exact he
    · have ho := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact congrFun ho ⟨i, hi⟩
  calc
    _ = ∑ x ∈ F.image (outsideCoordinate j), ∑ w ∈ fiber x, ∏ i, weight i (w i) :=
      (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem _ hw) _).symm
    _ = ∑ x ∈ F.image (outsideCoordinate j),
        (∑ w ∈ fiber x, weight j (w j)) * ∏ i, weight i.val (x i) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_mul]
      apply sum_congr rfl
      intro w hw'
      rw [hsplit, (mem_filter.mp hw').2]
    _ ≤ ∑ x ∈ F.image (outsideCoordinate j), M * ∏ i, weight i.val (x i) := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => hw _ _))
      rw [← sum_image (hinj x)]
      exact hfiber x hx
    _ = _ := (mul_sum _ _ _).symm

end TwoPointCorrelations
end MBoundsCoordinateFiberSum

section MBoundsPaddingCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

def paddingOnlyWord {R : ℕ} (q : Fin R → ℕ) : Fin R → SignedStep :=
  fun i => ⟨false, 1, q i⟩

lemma paddingOnlyWord_injective (R : ℕ) :
    Function.Injective (paddingOnlyWord (R := R)) := by
  intro q r h
  funext i
  exact congrArg SignedStep.padding (congrFun h i)

lemma paddingOnlyWord_support {R : ℕ} (q : Fin R → ℕ) :
    wordDivisorPrimeSupport (List.ofFn (paddingOnlyWord q)) = paddingPrimeSupport q := by
  ext p
  simp only [wordDivisorPrimeSupport, List.mem_toFinset, List.mem_ofFn, mem_biUnion,
    paddingPrimeSupport, mem_univ, true_and, paddingOnlyWord]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    refine ⟨i, ?_⟩
    change p ∈ (q i * 1).primeFactors at hp
    simpa only [mul_one] using hp
  · rintro ⟨i, hp⟩
    refine ⟨⟨false, 1, q i⟩, ⟨i, rfl⟩, ?_⟩
    change p ∈ (q i * 1).primeFactors
    simpa only [mul_one] using hp

theorem padding_catalog_reciprocal_sum (R M : ℕ) (Q : Finset ℕ)
    (F : Finset (Fin R → ℕ)) (U : ℝ) (hU : 1 ≤ U)
    (hQ : primeHarmonicMass Q ≤ U)
    (hsq : ∀ q ∈ F, ∀ i, Squarefree (q i))
    (hpool : ∀ q ∈ F, ∀ i, (q i).primeFactors ⊆ Q)
    (hcount : ∀ q ∈ F, ∀ i, (q i).primeFactors.card ≤ M) :
    (∑ q ∈ F, ∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹) ≤
      (∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M) := by
  have hc : ∀ v ∈ F.image paddingOnlyWord,
      Fintype.card (ActualPrimeSlot v) ≤ R * M := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    simpa only [zero_add] using actualPrimeSlot_card_le (paddingOnlyWord q) 0 M
      (by intro i; simp [paddingOnlyWord]) (hcount q hq)
  have hb := numerical_word_reciprocal_sum_le R (R * M) ∅ Q
    (F.image paddingOnlyWord) (fun _ => 1) 1 U (by norm_num) hU
    (by simpa [primeHarmonicMass] using zero_le_one.trans hU) hQ
    (by intros; exact le_rfl) hc
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hsq q hq i)
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hpool q hq i)
    (by intro v hv i j; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord])
  rw [sum_image (fun q _ r _ he => paddingOnlyWord_injective R he)] at hb
  simpa only [one_mul, paddingOnlyWord_support] using hb

end TwoPointCorrelations
end MBoundsPaddingCatalog

section MBoundsSplitWitnessSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem split_witness_reciprocal_bound {n K h s J N : ℕ}
    {supply : ℕ → ℕ → Prop} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P Q : Finset ℕ) (main : (κ → Q) → LabeledPrimeWord ι)
    (word : (κ → Q) → Fin n → LabeledPrimeWord ι)
    (hsize : 8 * K ≤ n) (hmain : ∀ b, (main b).word.length ≤ N)
    (hword : ∀ b i, (word b i).word.length ≤ N)
    (E : (ι → P) → (κ → Q) → Prop)
    (hE : ∀ a b, E a b → HasResampledWitnesses (main b) (word b) h s J supply
      (fun z => (a z).val))
    (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ b : κ → Q, ∑ a : ι → P, if E a b then
      (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) *
        primeHarmonicMass P ^ Fintype.card ι * primeHarmonicMass Q ^ Fintype.card κ *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let C : ℝ := (Fintype.card (WitnessSystemData n N ι) : ℝ) *
    primeHarmonicMass P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K
  have hb (b : κ → Q) : (∑ a : ι → P, if E a b then ∏ i, ((a i).val : ℝ)⁻¹ else 0) ≤ C := by
    apply le_trans _ (has_resampled_witnesses_reciprocal_bound (h := h) (s := s) (J := J)
      (supply := supply) (main b) (word b)
      hsize (hmain b) (hword b) P hP hV H B hH hB hlo hhi hdelta)
    apply sum_le_sum
    intro a _
    by_cases he : E a b
    · simp only [ite_eq_left he, ite_eq_left (hE a b he)]
      exact le_rfl
    · simp only [he, ite_false]
      split_ifs <;> positivity
  calc
    _ = ∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) *
        (∑ a : ι → P, if E a b then ∏ i, ((a i).val : ℝ)⁻¹ else 0) := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ ≤ ∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) * C :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b) (by positivity))
    _ = (∑ b : κ → Q, ∏ j, ((b j).val : ℝ)⁻¹) * C := (sum_mul _ _ _).symm
    _ = _ := by rw [sum_reciprocal_assignments]; dsimp [C]; ring

end TwoPointCorrelations
end MBoundsSplitWitnessSum

section MBoundsCodedWitnessFiber
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem CrudeWordCode.witness_fiber_reciprocal_bound {R N n K M h s J : ℕ}
    {supply : ℕ → ℕ → Prop} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective) (hRM : R ≤ M)
    (mainLength : ℕ) (start len : Fin n → ℕ) (P Q : Finset ℕ)
    (E : (c.tupleClasses → P) → ({z : c.usedClasses // z ∉ c.tupleClasses} → Q) → Prop)
    (hE : ∀ a b, E a b →
      let w := c.numericalWord (joinCoordinates c.tupleClasses
        (fun i => (a i).val) (fun j => (b j).val))
      NumericalWitnessEvent (w.take mainLength)
        (fun i => (w.drop (start i)).take (len i)) (fun i => (a i).val) h s J supply)
    (hsize : 8 * K ≤ n) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
      ∑ a : c.tupleClasses → P, if E a b then
        (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
        primeHarmonicMass P ^ Fintype.card c.tupleClasses *
        primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let main := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    (c.labeledWord (fun j => (b j).val)).segment 0 mainLength
  let word := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    fun i => (c.labeledWord (fun j => (b j).val)).segment (start i) (len i)
  have hm (b) : (main b).word.length ≤ M := by
    dsimp [main]
    rw [LabeledPrimeWord.segment_length, c.labeledWord_length]
    omega
  have hw (b) (i) : (word b i).word.length ≤ M := by
    dsimp [word]
    rw [LabeledPrimeWord.segment_length, c.labeledWord_length]
    omega
  apply split_witness_reciprocal_bound (h := h) (s := s) (J := J)
    (supply := supply) P Q main word hsize hm hw E ?_
    hP hV H B hH hB hlo hhi hdelta
  intro a b he
  rw [has_resampled_witnesses_iff]
  dsimp [main, word]
  simp only [c.segment_resample_word hc hi, List.drop_zero]
  exact hE a b he

end TwoPointCorrelations
end MBoundsCodedWitnessFiber

section MBoundsEncodedWitnessSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

def PrimeWordEncoding.Witnesses {R T : ℕ} {P Q : Finset ℕ}
    (e : PrimeWordEncoding R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
    NumericalWitnessEvent (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply

theorem encoded_witness_sum_le (R T n K M mainLength h s J : ℕ)
    (start len : Fin n → ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (hRM : R ≤ M) (hsize : 8 * K ≤ n)
    (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ e : PrimeWordEncoding R T P Q,
      if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
      (∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
          primeHarmonicMass P ^ Fintype.card c.tupleClasses *
          primeHarmonicMass Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  have hP0 : 0 ≤ primeHarmonicMass P := by unfold primeHarmonicMass; positivity
  have hQ0 : 0 ≤ primeHarmonicMass Q := by unfold primeHarmonicMass; positivity
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro t _
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro c _
  rw [Fintype.sum_prod_type]
  by_cases hc : c.KindConsistent
  · by_cases hi : c.RowInjective
    · rw [sum_comm]
      let E (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) : Prop :=
        (show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply
      have hb := c.witness_fiber_reciprocal_bound hc hi hRM mainLength start len P Q E
        (fun a b he => he.2.2) hsize hP hV H B hH hB hlo hhi hdelta
      have heq : (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
          ∑ a : c.tupleClasses → P,
            if (show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
                n mainLength start len h s J supply
              then PrimeWordEncoding.weight ⟨t, c, a, b⟩ else 0) =
          ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
            ∑ a : c.tupleClasses → P, if E a b then
              (∏ i, ((a i).val : ℝ)⁻¹) * ∏ j, ((b j).val : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        dsimp only [E, PrimeWordEncoding.weight]
        rw [reciprocal_product_join]
      rw [heq]
      exact hb
    · have he (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
          ¬(show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
            n mainLength start len h s J supply := fun he => hi he.2.1
      simp only [he, ite_false, sum_const_zero]
      positivity
  · have he (a : c.tupleClasses → P)
        (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
        ¬(show PrimeWordEncoding R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply := fun he => hc he.1
    simp only [he, ite_false, sum_const_zero]
    positivity

end TwoPointCorrelations
end MBoundsEncodedWitnessSum

section MWalksColumnHarmonicSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j

noncomputable def columnReciprocalWeight {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : ℝ :=
  ∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹

lemma columnReciprocalWeight_nonneg {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : 0 ≤ columnReciprocalWeight w := by
  unfold columnReciprocalWeight
  positivity

theorem same_column_patterns_reciprocal_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (template : ColumnPrimeAssignment J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∏ j, primeHarmonicMass (P j) ^ (univ.image (template j)).card := by
  let C (j : Fin J) := univ.image (template j)
  let rep (j : Fin J) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : Fin J) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : Fin J) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) (j : Fin J) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : ColumnPrimeAssignment J R P) : (j : Fin J) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) :
      columnReciprocalWeight w = ∏ j, ∏ c : C j, ((encode w j c).val : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro j _
    have himage : univ.image (fun c : C j => w j (rep j c)) = univ.image (w j) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep j c, mem_univ _, rfl⟩
      · rintro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify j i, mem_univ _, (hconstant w hw j i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep j c).symm.trans (((hpattern w hw j _ _).mp hcd).trans (hrep j d))
  calc
    _ = ∑ z ∈ F.image encode, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl hweight
    _ ≤ ∑ z : (j : Fin J) → C j → P j, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, ((z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using sum_reciprocal_assignments (ι := C j) (P j)

theorem covered_column_patterns_reciprocal_sum {J R : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J R P))
    (decode : Code → Fin J → Fin R → Fin R → Bool) (A : ℝ) (M : ℕ)
    (hA : 1 ≤ A) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hlabels : ∀ w ∈ F, (∑ j, (univ.image (w j)).card) ≤ M)
    (hcover : ∀ w ∈ F, ∃ c, ∀ j i k, decode c j i k = decide (w j i = w j k)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤ (Fintype.card Code : ℝ) * A ^ M := by
  let fiber (c : Code) := F.filter (fun w => ∀ j i k, decode c j i k = decide (w j i = w j k))
  have hsum : (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∑ c, ∑ w ∈ fiber c, columnReciprocalWeight w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c, if ∀ j i k, decode c j i k = decide (w j i = w j k)
          then columnReciprocalWeight w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := hcover w hw
        exact le_trans (by simp only [ite_eq_left hc]; exact le_rfl)
          (single_le_sum (s := (univ : Finset Code))
            (f := fun d => if ∀ j i k, decode d j i k = decide (w j i = w j k)
              then columnReciprocalWeight w else 0)
            (fun d _ => ite_nonneg (columnReciprocalWeight_nonneg w) le_rfl) (mem_univ c))
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) : (∑ w ∈ fiber c, columnReciprocalWeight w) ≤ A ^ M := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ j i k, w j i = w j k ↔ v j i = v j k := by
        intro w hw j i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 j i k).symm.trans
          ((mem_filter.mp hv).2 j i k))
      apply (same_column_patterns_reciprocal_sum P (fiber c) v hp).trans
      calc
        _ ≤ ∏ j, A ^ (univ.image (v j)).card := by
          apply prod_le_prod₀
          · intro j _
            exact pow_nonneg (by unfold primeHarmonicMass; positivity) _
          · intro j _
            exact pow_le_pow_left₀ (by unfold primeHarmonicMass; positivity) (hmass j) _
        _ = A ^ (∑ j, (univ.image (v j)).card) := prod_pow_eq_pow_sum _ _ _
        _ ≤ A ^ M := pow_le_pow_right₀ hA (hlabels v (mem_filter.mp hv).1)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp)

end TwoPointCorrelations
end MWalksColumnHarmonicSum

section MBoundsCrudeColumnPatterns
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev CrudeColumnPatternCode (J R : ℕ) := Fin J → Fin R → Fin R

def decodeCrudeColumnPattern {J R : ℕ} (c : CrudeColumnPatternCode J R)
    (j : Fin J) (i k : Fin R) : Bool := decide (c j i = c j k)

theorem crude_column_pattern_cover {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    ∃ c : CrudeColumnPatternCode J R, ∀ j i k,
      decodeCrudeColumnPattern c j i k = decide (w j i = w j k) := by
  refine ⟨fun j => columnRepresentative (w j) ∅, ?_⟩
  intro j i k
  exact decide_eq_decide.mpr (columnRepresentative_eq_iff (w j) ∅ i k)

lemma card_crudeColumnPatternCode (J R : ℕ) :
    Fintype.card (CrudeColumnPatternCode J R) = R ^ (R * J) := by
  simp only [CrudeColumnPatternCode, Fintype.card_fun, Fintype.card_fin, pow_mul]

theorem crude_column_pattern_count_bound (J R : ℕ) (L C : ℝ)
    (hL : 0 < L) (hJ : (J : ℝ) ≤ C * Real.log L)
    (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeColumnPatternCode J R) : ℝ) ≤
      Real.exp (2 * C * R * (Real.log L) ^ 2) := by
  have hlog : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hR
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogL : 0 ≤ Real.log L := by
    have hp : (1 : ℝ) ≤ L ^ (2 : ℕ) := (by linarith : (1 : ℝ) ≤ R + 1).trans hR
    have hone : 1 ≤ L := by nlinarith
    exact Real.log_nonneg hone
  rw [card_crudeColumnPatternCode]
  push_cast
  calc
    _ ≤ ((R : ℝ) + 1) ^ (R * J) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = Real.exp (((R * J : ℕ) : ℝ) * Real.log ((R : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < R + 1)]
    _ ≤ Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * R * Real.log L by positivity)
      push_cast
      nlinarith

end TwoPointCorrelations
end MBoundsCrudeColumnPatterns

section MBoundsGoodColumnSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma twice_observed_labels_le_slots_add_singletons
    {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) :
    2 * (univ.image label).card ≤ Fintype.card τ + (singletonLabels label).card := by
  have hlocal (i : ι) :
      2 * (if 0 < (labelOccurrences label i).card then 1 else 0) ≤
        (labelOccurrences label i).card +
          (if (labelOccurrences label i).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hlocal i)
  rw [← mul_sum, sum_add_distrib, total_label_occurrences] at hs
  have hused : (∑ i : ι, if 0 < (labelOccurrences label i).card then (1 : ℕ) else 0) =
      (univ.image label).card := by
    have hi (i : ι) : 0 < (labelOccurrences label i).card ↔ i ∈ univ.image label := by
      rw [card_pos]
      simp [labelOccurrences, filter_nonempty_iff, mem_image]
    simp only [hi]
    simp
  have hsingle : (∑ i : ι, if (labelOccurrences label i).card = 1 then (1 : ℕ) else 0) =
      (singletonLabels label).card := by simp [singletonLabels, sum_boole]
  rwa [hused, hsingle] at hs

def columnSingletonCount {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : ℕ :=
  ∑ j, (singletonLabels (w j)).card

lemma column_observed_count {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    2 * (∑ j, (univ.image (w j)).card) ≤ J * R + columnSingletonCount w := by
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin J))) =>
    twice_observed_labels_le_slots_add_singletons (w j))
  simpa only [← mul_sum, sum_add_distrib, Fintype.card_fin, sum_const,
    card_univ, smul_eq_mul, columnSingletonCount] using hs

lemma good_column_observed_count {J k S : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J (2 * k) P) (hs : columnSingletonCount w ≤ 2 * S) :
    (∑ j, (univ.image (w j)).card) ≤ J * k + S := by
  have h := column_observed_count w
  nlinarith

end TwoPointCorrelations
end MBoundsGoodColumnSum

section MBoundsResidueCentering
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.average_congr_on_support {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {f g : A → ℝ} (h : ∀ x, μ.weight x ≠ 0 → f x = g x) :
    μ.average f = μ.average g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · rw [h x hx]

noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩

lemma forcedResidue_lt (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) :
    (forcedResidue B p hp hpB offset).val < p := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _

lemma divisor_test_iff_forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (offset : ℤ) (z : Fin B) (hz : z.val < p) :
    (p : ℤ) ∣ (z.val : ℤ) + offset ↔ z = forcedResidue B p hp hpB offset := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (p : ℤ) ∣ (z.val : ℤ) + offset ↔
      (z.val : ZMod p) = -(offset : ZMod p) :=
    residue_offset_divisibility (z.val : ZMod p) (z.val : ℤ) offset (by simp)
  rw [he]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hz, forcedResidue] using hv
  · intro h
    subst z
    exact ZMod.natCast_zmod_val _

theorem uniform_divisor_word_average {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R : ℝ) (G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  apply FiniteLaw.average_congr_on_support
  intro z hz
  have hs := (uniformResidueLaw_independent_support B p hp hpB z).mp hz
  have he (t : τ) := divisor_test_iff_forcedResidue B (p (label t)) (hp _) (hpB _)
    (offset t) (z (label t)) (hs (label t))
  simp only [he]

abbrev ColumnPrimeCoordinate {J : ℕ} (P : Fin J → Finset ℕ) := Σ j, P j

def tupleSlotLabel {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (t : Fin R × Fin J) : ColumnPrimeCoordinate P :=
  ⟨t.2, w t.2 t.1⟩

end TwoPointCorrelations
end MBoundsResidueCentering

section MBoundsDivisorWordMajorant
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma designation_card_le_twice_extra {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) :
    U.card ≤ 2 * ∑ i ∈ nonsingletonLabels label,
      extraReciprocalExponent (litOccurrences label (designationLit U) i).card
        (unlitOccurrences label (designationLit U) i).card := by
  have h := actual_unlit_le_twice_extra label (designationLit U)
  rw [← nonsingleton_unlit_card, designationLit_unlit label U hU] at h
  rw [← sum_coe_sort]
  exact h

end TwoPointCorrelations
end MBoundsDivisorWordMajorant

section MBoundsLitCommonOrigin
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem lit_consistency_common_origin {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (L : Finset τ) (label : τ → ι) (offset : τ → ℤ)
    (base : ι → Fin B)
    (hL : LitConsistent L label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t))) :
    ∃ n : ℤ, ∀ t ∈ L, (p (label t) : ℤ) ∣ n + offset t := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let target (t : τ) := forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t)
  let r (i : ι) : ZMod (p i) := ((litForcedTarget L label target base i).val : ZMod (p i))
  obtain ⟨n, hn⟩ := exists_common_integer_residue p hcop r
  refine ⟨n, ?_⟩
  intro t ht
  apply (residue_offset_divisibility (r (label t)) n (offset t) (hn _)).mpr
  change ((litForcedTarget L label target base (label t)).val : ZMod (p (label t))) = _
  rw [litForcedTarget_at L label target base hL t ht]
  exact ZMod.natCast_zmod_val _

end TwoPointCorrelations
end MBoundsLitCommonOrigin

section MWalksGoodWordWeightedSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma weighted_pair_sum_le {I Q : Type*} [DecidableEq I] [Fintype Q]
    (F : Finset (I × Q)) (b : I → ℝ) (weight : I → Q → ℝ) (K : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i q, 0 ≤ weight i q)
    (hK : ∀ i, (∑ q, weight i q) ≤ K) :
    (∑ a ∈ F, b a.1 * weight a.1 a.2) ≤ K * ∑ i ∈ F.image Prod.fst, b i := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.fst ha)
    (fun a : I × Q => b a.1 * weight a.1 a.2), mul_sum]
  apply sum_le_sum
  intro i _
  let S := F.filter (fun a => a.1 = i)
  have hinj : Set.InjOn (Prod.snd : I × Q → Q) S := by
    intro a ha c hc he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) he
  calc
    _ = ∑ q ∈ S.image Prod.snd, b i * weight i q := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ ∑ q : Q, b i * weight i q := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro q _ _
      exact mul_nonneg (hb i) (hw i q)
    _ = b i * ∑ q, weight i q := (mul_sum _ _ _).symm
    _ ≤ b i * K := mul_le_mul_of_nonneg_left (hK i) (hb i)
    _ = K * b i := mul_comm _ _

theorem covered_column_padding_sum {J R M : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J R P × Q))
    (decode : Code → Fin J → Fin R → Fin R → Bool)
    (weight : ColumnPrimeAssignment J R P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hlabels : ∀ a ∈ F, (∑ j, (univ.image (a.1 j)).card) ≤ M)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ M := by
  let fiber (c : Code) := F.filter (fun a =>
    ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l))
  have hsum : (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      ∑ c, ∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2 := by
    calc
      _ ≤ ∑ a ∈ F, ∑ c, if ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)
          then columnReciprocalWeight a.1 * weight a.1 a.2 else 0 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨c, hc⟩ := hcover a ha
        have hs := single_le_sum (s := (univ : Finset Code))
          (f := fun d => if ∀ j i l, decode d j i l = decide (a.1 j i = a.1 j l)
            then columnReciprocalWeight a.1 * weight a.1 a.2 else 0)
          (fun d _ => ite_nonneg (mul_nonneg (columnReciprocalWeight_nonneg _) (hw _ _)) le_rfl)
          (mem_univ c)
        simpa only [ite_eq_left hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) :
      (∑ a ∈ fiber c, columnReciprocalWeight a.1 * weight a.1 a.2) ≤ K * A ^ M := by
    apply (weighted_pair_sum_le (fiber c) columnReciprocalWeight weight K
      columnReciprocalWeight_nonneg hw hpad).trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hm : ∀ w ∈ (fiber c).image Prod.fst, (∑ j, (univ.image (w j)).card) ≤ M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact hlabels a (mem_filter.mp ha).1
    have hc : ∀ w ∈ (fiber c).image Prod.fst, ∃ _d : Unit,
        ∀ j i l, decode c j i l = decide (w j i = w j l) := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact ⟨(), (mem_filter.mp ha).2⟩
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
      covered_column_patterns_reciprocal_sum P ((fiber c).image Prod.fst)
        (fun (_ : Unit) => decode c) A M hA hmass hm hc
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, K * A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp [mul_assoc])

theorem covered_good_column_padding_sum {J k S : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (ColumnPrimeAssignment J (2 * k) P × Q))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (weight : ColumnPrimeAssignment J (2 * k) P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ (J * k + S) :=
  covered_column_padding_sum P F decode weight A K hA hK hmass hw hpad
    (fun a ha => good_column_observed_count a.1 (hsingle a ha)) hcover

end TwoPointCorrelations
end MWalksGoodWordWeightedSum

section MBoundsGoodRetainedWordSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma paddingWordWeight_nonneg (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (hweight : ∀ i n q, 0 ≤ weight i n q)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) :
    0 ≤ paddingWordWeight Q weight next i n q := by
  induction m generalizing i n with
  | zero => exact zero_le_one
  | succ m ih =>
      exact mul_nonneg (hweight _ _ _) (ih _ _ (Fin.tail q))

noncomputable def retainedColumnPaddingWeight {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  paddingWordWeight Q
    (fun i n q => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q

theorem good_retained_word_sum {J k S : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (n : ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      retainedColumnPaddingWeight Q u eligible g L K extra next n a.1 a.2) ≤
        (Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S) := by
  apply covered_good_column_padding_sum P F decode
    (retainedColumnPaddingWeight Q u eligible g L K extra next n) A (K ^ (2 * k))
    hA (pow_nonneg hK _) hmass ?_ ?_ hsingle hcover
  · intro w q
    apply paddingWordWeight_nonneg
    intro i n q
    exact retainedPaddingAtom_nonneg Q u (eligible w i) g L K (extra w i) n q hL.le (hu q)
  · intro w
    exact retained_padding_word_sum_le Q u (eligible w) g L K (extra w) (next w)
      hL hK (fun q _ => hu q) (2 * k) 0 n

end TwoPointCorrelations
end MBoundsGoodRetainedWordSum

section MBoundsGoodMomentConstant
namespace TwoPointCorrelations

open Filter

private lemma positive_nat_power_exp (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

theorem eventually_good_moment_constant (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S) ≤
          (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) := by
  let C := 2 * Real.log 2 + Real.log (2 * W)
  have hWp : 0 < W := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by linarith))
  have hgrow := (tendsto_rpow_atTop (show 0 < (3 / 4 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2 * C))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgrow] with L hL hgrow
  intro J k S hJ hk hS
  have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkj : (k : ℝ) ≤ k * J := by nlinarith
  have hL2 : L ≤ 2 * (k : ℝ) := by linarith
  have hprod : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hCS : C * (S : ℝ) ≤ (k : ℝ) * J := by
    have hh := mul_le_mul_of_nonneg_left hgrow
      (Real.rpow_nonneg hL.le (1 / 4 : ℝ))
    rw [hprod] at hh
    have hs := mul_le_mul_of_nonneg_left hS hC
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (2 * W) = Real.log 2 + Real.log W :=
    Real.log_mul (by norm_num) hWp.ne'
  have hE : 108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
      64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W) ≤
      ((J * k : ℕ) : ℝ) * (300 + Real.log W) := by
    push_cast
    dsimp [C] at hCS
    rw [hlog] at hCS ⊢
    have h2 := mul_le_mul_of_nonneg_right hlog2
      (show 0 ≤ 5 * (k : ℝ) * J by positivity)
    nlinarith
  have hsq : (Real.exp 150 * Real.sqrt W) ^ 2 = Real.exp 300 * W := by
    rw [mul_pow, Real.sq_sqrt hWp.le, ← Real.exp_nat_mul]
    norm_num
  calc
    _ = Real.exp (108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
        64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W)) := by
      rw [positive_nat_power_exp 2 (by norm_num),
        positive_nat_power_exp (2 * W) (by positivity), ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (((J * k : ℕ) : ℝ) * (300 + Real.log W)) := Real.exp_le_exp.mpr hE
    _ = (Real.exp 300 * W) ^ (J * k) := by
      have he : Real.exp 300 * W = Real.exp (300 + Real.log W) := by
        rw [Real.exp_add, Real.exp_log hWp]
      rw [he, ← Real.exp_nat_mul]
    _ = (Real.exp 150 * Real.sqrt W) ^ (2 * (J * k)) := by
      exact ((pow_mul (Real.exp 150 * Real.sqrt W) 2 (J * k)).trans
        (congrArg (fun a : ℝ => a ^ (J * k)) hsq)).symm
    _ = _ := by congr 1; ring

theorem eventually_good_moment_with_padding (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ, ∀ K : ℝ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) ≤
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_good_moment_constant W hW] with L hc
  intro J k S K hJ hk hS hK
  have hh := mul_le_mul_of_nonneg_right (hc J k S hJ hk hS) (pow_nonneg hK (2 * k))
  calc
    _ = (Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S)) * K ^ (2 * k) := by ring
    _ ≤ (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) * K ^ (2 * k) := hh
    _ = _ := by
      symm
      rw [mul_pow, ← pow_mul, show J * (2 * k) = 2 * k * J by ring, mul_comm]

end TwoPointCorrelations
end MBoundsGoodMomentConstant

section MBoundsGoodTraceCost
namespace TwoPointCorrelations

open Filter

theorem eventually_good_trace_cost (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J k S : ℕ) (K M : ℝ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      M ≤ (2 : ℝ) ^ (2 * S) *
        ((Fintype.card (BudgetColumnArrayCode J (4 * k) L) : ℝ) *
          K ^ (2 * k) * (2 * W) ^ (J * k + S)) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) * M ≤
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_budget_column_array_card,
    eventually_good_moment_with_padding W hW] with L hL hcard hmoment
  intro J k S K M hJ hklo hkhi hS hK hM
  have hk : 1 ≤ k := by
    by_contra hn
    have hz : k = 0 := by omega
    subst k
    norm_num at hklo
    linarith
  have hc := hcard k J (4 * k) hklo hkhi (by omega) le_rfl
  have hb : M ≤ (2 : ℝ) ^ (2 * S) *
      (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S)) := by
    apply hM.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hK _)
  calc
    _ ≤ Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) *
        ((2 : ℝ) ^ (2 * S) *
          (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) := by
      rw [pow_add]
      ring
    _ ≤ _ := hmoment J k S K hJ hklo hS hK

end TwoPointCorrelations
end MBoundsGoodTraceCost

section MBoundsGoodWeightedDifferenceSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem good_weighted_difference_sum {α : Type*} [Fintype α]
    {J k S : ℕ} {Code : Type*} [Fintype Code]
    (μ : FiniteLaw α) (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A T : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (origin : α → ℤ)
    (weight delta : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → α → ℝ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hT : 0 ≤ T) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hsingle : ∀ a ∈ F, columnSingletonCount a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2)
    (hdelta : ∀ a ∈ F, ∀ x, |delta a x| ≤ T)
    (hcover : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → delta a x ≠ 0 →
      ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      μ.average (fun x => weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
  have hpoint (x : α) :
      (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
    let Fx := F.filter (fun a => weight a x ≠ 0 ∧ delta a x ≠ 0)
    have heq : (∑ a ∈ F, columnReciprocalWeight a.1 * (weight a x * |delta a x|)) =
        ∑ a ∈ Fx, columnReciprocalWeight a.1 * (weight a x * |delta a x|) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · rcases not_and_or.mp ha with hw | hd
        · simp only [not_not] at hw
          rw [hw, zero_mul, mul_zero]
        · simp only [not_not] at hd
          rw [hd, abs_zero, mul_zero, mul_zero]
    rw [heq]
    calc
      _ ≤ ∑ a ∈ Fx, T * (columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) := by
        apply sum_le_sum
        intro a ha
        have haF := (mem_filter.mp ha).1
        have hb := mul_le_mul (hpad a haF x) (hdelta a haF x)
          (abs_nonneg _) (le_trans (hw a haF x) (hpad a haF x))
        calc
          _ ≤ columnReciprocalWeight a.1 *
              (retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 * T) :=
            mul_le_mul_of_nonneg_left hb (columnReciprocalWeight_nonneg _)
          _ = _ := by ring
      _ = T * ∑ a ∈ Fx, columnReciprocalWeight a.1 *
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2 :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (good_retained_word_sum P Q Fx decode u eligible g L K A extra next (origin x)
          hL hK hA hu hmass (fun a ha => hsingle a (mem_filter.mp ha).1)
          (fun a ha => hcover a (mem_filter.mp ha).1 x
            (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)) hT
  calc
    _ = μ.average (fun x => ∑ a ∈ F,
        columnReciprocalWeight a.1 * (weight a x * |delta a x|)) := by
      simp only [FiniteLaw.average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := (μ.average_mono hpoint).trans_eq (μ.average_const _)

end TwoPointCorrelations
end MBoundsGoodWeightedDifferenceSum

section MBoundsTraceErrorAbsorption
namespace TwoPointCorrelations

open Filter

lemma eventually_trace_exceptional_cost :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) ≤ 1 := by
  have hgrow := (tendsto_rpow_atTop (show 0 < (1 / 100 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 110)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hgrow] with L hL hgrow
  have hLp : 0 < L := by linarith
  have hpower : L * L ^ (1 / 100 : ℝ) = L ^ (101 / 100 : ℝ) := by
    rw [show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num,
      Real.rpow_add hLp, Real.rpow_one]
  have hlarge : 110 * L ≤ L ^ (101 / 100 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hgrow hLp.le
    rw [hpower] at hb
    linarith
  have hs : Real.exp (-L ^ (21 / 20 : ℝ)) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hthree : (3 : ℝ) ≤ Real.exp (2 * L) := by
    apply le_trans (show (3 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (108 * L) * (Real.exp (-L ^ (101 / 100 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (Real.exp_pos _).le
    _ = 3 * Real.exp (108 * L - L ^ (101 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ 3 * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ Real.exp (2 * L) * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma trace_base_double_absorbs_one (J k : ℕ) (K W : ℝ)
    (hJ : 1 ≤ J) (hk : 1 ≤ k) (hK : 1 ≤ K) (hW : 1 ≤ W) :
    1 + (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) ≤
      (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  let b := Real.exp 150 * Real.sqrt W
  have hb : 1 ≤ b := by
    have he : (1 : ℝ) ≤ Real.exp 150 := Real.one_le_exp (by norm_num)
    have hw : (1 : ℝ) ≤ Real.sqrt W := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
    exact one_le_mul_of_one_le_of_one_le he hw
  have hA : 1 ≤ (K * b ^ J) ^ (2 * k) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hb))
  have ht : 2 ≤ (2 : ℝ) ^ (J * (2 * k)) := by
    have hn : 1 ≤ J * (2 * k) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hn
  calc
    _ = 1 + (K * b ^ J) ^ (2 * k) := rfl
    _ ≤ 2 * (K * b ^ J) ^ (2 * k) := by linarith
    _ ≤ 2 ^ (J * (2 * k)) * (K * b ^ J) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]
      congr 1
      dsimp [b]
      simp only [mul_pow]
      ring

theorem eventually_trace_absorption :
    ∀ᶠ L : ℝ in atTop, ∀ (J k : ℕ) (K W M : ℝ),
      1 ≤ J → 1 ≤ k → 1 ≤ K → 1 ≤ W →
      M ≤ Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) →
      M ≤ (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_trace_exceptional_cost] with L herr
  intro J k K W M hJ hk hK hW hM
  exact (hM.trans (add_le_add herr le_rfl)).trans (trace_base_double_absorbs_one J k K W hJ hk hK hW)

end TwoPointCorrelations
end MBoundsTraceErrorAbsorption

section MBoundsFiniteDesignationSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma designation_catalog_weight {I τ : Type*} [DecidableEq I] [Fintype τ]
    (F : Finset I) (allowed : I → Finset (Finset τ)) (weight : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∑ a ∈ F.sigma allowed, weight a.1) ≤
      (2 : ℝ) ^ Fintype.card τ * ∑ i ∈ F, weight i := by
  rw [sum_sigma]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hc : (allowed i).card ≤ 2 ^ Fintype.card τ := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  simp only [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i)

theorem eventually_many_unlit_finsets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Type) [DecidableEq I] (F : Finset I)
      (E : I → ℕ) (H : ℝ) (weight : I → ℝ),
      (∀ i ∈ F, 0 ≤ weight i) →
      (∑ i ∈ F, weight i) ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      (∀ i ∈ F, L ^ (1 / 50 : ℝ) ≤ 2 * E i) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ i ∈ F, weight i * (H⁻¹) ^ E i) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_many_unlit_decay C hC] with L hdecay
  intro I _ F E H weight hw hmass hE hH
  let scale := Real.exp (C * L * (Real.log L) ^ 2)
  let target := Real.exp (-L ^ (101 / 100 : ℝ))
  have hs : 0 < scale := Real.exp_pos _
  have hi (i) (hmem : i ∈ F) : (H⁻¹) ^ E i ≤ target / scale := by
    apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm] using hdecay (E i) H (hE i hmem) hH
  calc
    _ ≤ ∑ i ∈ F, weight i * (target / scale) :=
      sum_le_sum (fun i hmem => mul_le_mul_of_nonneg_left (hi i hmem) (hw i hmem))
    _ = (∑ i ∈ F, weight i) * (target / scale) := (sum_mul _ _ _).symm
    _ ≤ scale * (target / scale) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := mul_div_cancel₀ _ hs.ne'

end TwoPointCorrelations
end MBoundsFiniteDesignationSum

end DyadicChowlaOai007
