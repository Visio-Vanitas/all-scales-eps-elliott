import Conjectures.Erdos.EpsOai007WordwiseTrace.WitnessGeometry

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MBoundsFixedColumnWords
namespace TwoPointCorrelations

structure ColumnWordPattern (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ

namespace ColumnWordPattern

variable {α : Type*}

def step (w : ColumnWordPattern α) (value : α → ℕ) (j : ℕ) : SignedStep where
  forward := w.forward j
  tuple := value (w.label j) * w.otherColumns j
  padding := w.padding j

def word (w : ColumnWordPattern α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)

def coefficient (w : ColumnWordPattern α) (h j : ℕ) : ℤ :=
  (if w.forward j then 1 else -1) * (h : ℤ) * w.padding j * w.otherColumns j

@[simp] lemma word_length (w : ColumnWordPattern α) (value : α → ℕ) :
    (w.word value).length = w.length := by simp [word]

lemma displacement (w : ColumnWordPattern α) (h : ℕ) (value : α → ℕ)
    (j : ℕ) (hj : j < w.length) :
    wordStepDisplacement h (w.word value) j = w.coefficient h j * value (w.label j) := by
  rw [wordStepDisplacement_getElem h (w.word value) j (by simpa using hj)]
  simp only [word, List.getElem_ofFn, step, SignedStep.displacement, coefficient, Nat.cast_mul]
  ring

lemma coefficient_abs (w : ColumnWordPattern α) (h j : ℕ) :
    |w.coefficient h j| = (h : ℤ) * w.padding j * w.otherColumns j := by
  cases hb : w.forward j <;> simp [coefficient, hb, abs_mul]

lemma coefficient_bound (w : ColumnWordPattern α) (h Q D : ℕ)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D) :
    ∀ j < w.length, |w.coefficient h j| ≤ (h * Q * D : ℕ) := by
  intro j hj
  rw [coefficient_abs]
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left h (hq j hj)) (hd j hj)

theorem high_rank_event_bound [Fintype α] [DecidableEq α]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : ColumnWordPattern α) (h Q D B : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (hbound : ∀ p ∈ P, p ≤ B)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (base : (α → P) → ℤ) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * w.length * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  apply high_rank_column_event_bound P hP μ w.label (w.coefficient h) left right control
    hind w.length (h * Q * D) B hl hr (w.coefficient_bound h Q D hq hd) hbound a ha hatom
    h (fun x => w.word (fun z => (x z).val)) base E
  · intro x _ j hj
    exact w.displacement h _ j (by simpa using hj)
  · intro x _ i
    simpa using hl i
  · intro x _ i
    simpa using hr i
  · exact hlit
  · exact hrit

end ColumnWordPattern

end TwoPointCorrelations
end MBoundsFixedColumnWords

section MBoundsReciprocalColumnRank
namespace TwoPointCorrelations.ColumnWordPattern

open Finset
open scoped Classical

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem reciprocal_high_rank_bound
    (w : ColumnWordPattern α) (h Q D B H : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hV : 0 < primeHarmonicMass P) (hH : 0 < H)
    (hlo : ∀ p ∈ P, H ≤ p) (hbound : ∀ p ∈ P, p ≤ B)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (base : (α → P) → ℤ) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      wordDisplacement h ((w.word (fun z => (x z).val)).take (right i))) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card α *
        Real.sqrt (((primeHarmonicMass P * H)⁻¹ *
          (1 + (Nat.log 2 (2 * w.length * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  apply primeReciprocalLaw_restore_bound P hV E
  exact w.high_rank_event_bound h Q D B P hP (primeReciprocalLaw P hV)
    hbound hq hd left right control hl hr hind (primeHarmonicMass P * H)⁻¹
    (by positivity) (primeReciprocalLaw_atom_le P hV H hH hlo) base E hlit hrit

end TwoPointCorrelations.ColumnWordPattern
end MBoundsReciprocalColumnRank

section MWalksColumnWordGeometry
namespace TwoPointCorrelations

open Finset

namespace ColumnWordPattern

variable {α : Type*}

lemma constant_run_coefficient_ne_zero (w : ColumnWordPattern α) (h : ℕ)
    (value : α → ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : wordDisplacement h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, w.coefficient h t) ≠ 0 := by
  intro hz
  apply hnonzero
  rw [wordSlice_displacement h (w.word value) hab]
  change (∑ t ∈ Ico a b, wordStepDisplacement h (w.word value) t) = 0
  calc
    _ = ∑ t ∈ Ico a b, w.coefficient h t * (value z : ℤ) := by
      apply sum_congr rfl
      intro t ht
      rw [w.displacement h value t ((mem_Ico.mp ht).2.trans_le hb), hconst t ht]
    _ = (∑ t ∈ Ico a b, w.coefficient h t) * (value z : ℤ) := (sum_mul _ _ _).symm
    _ = 0 := by rw [hz, zero_mul]

lemma constant_run_real_coefficient_ne_zero (w : ColumnWordPattern α) (h : ℕ)
    (value : α → ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : wordDisplacement h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0 := by
  have hn := w.constant_run_coefficient_ne_zero h value a b hab hb z hconst hnonzero
  exact_mod_cast hn

end ColumnWordPattern

end TwoPointCorrelations
end MWalksColumnWordGeometry

section MWalksColumnBlockGeometry
namespace TwoPointCorrelations.ColumnWordPattern

open Finset

variable {α : Type*}

theorem label_intervals_of_prime_intervals (w : ColumnWordPattern α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    (hinterval : TuplePrimeIntervals (w.word value)) :
    ∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i := by
  have hmem (i : Fin w.length) : TuplePrimeAt (w.word value) (value (w.label i)) i := by
    apply (tuplePrimeAt_iff_getElem _ _ i (by simp)).mpr
    refine ⟨hprime _, ?_⟩
    simp [word, step]
  intro i j k hij hjk heq
  have hpk : TuplePrimeAt (w.word value) (value (w.label i)) k := by
    simpa only [heq] using hmem k
  have hpj := hinterval (value (w.label i)) i j k hij hjk (by simp) (hmem i) hpk
  have hdiv := ((tuplePrimeAt_iff_getElem _ _ j (by simp)).mp hpj).2
  simp only [word, List.getElem_ofFn, step] at hdiv
  have hval : value (w.label i) ∣ value (w.label j) :=
    ((hprime _).dvd_mul.mp hdiv).resolve_right (hother _ j j.isLt)
  have he : value (w.label i) = value (w.label j) :=
    (Nat.dvd_prime (hprime _)).mp hval |>.resolve_left (hprime _).ne_one
  exact hvalue he.symm

theorem positive_block_geometry (w : ColumnWordPattern α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ}
    (hw : PositiveWord h x (w.word value)) (hh : 0 < h)
    (hlen : w.length ≤ s)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (w.word value).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i) ∧
      ∀ a b z, a < b → b ≤ w.length →
        (∀ t ∈ Ico a b, w.label t = z) →
        (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0 := by
  have hg := hw.block_geometry hh (by simpa using hlen) heligible hq hsq hcard hchain hsupport hsurvive
  refine ⟨w.label_intervals_of_prime_intervals value hvalue hprime hother hg.1, ?_⟩
  intro a b z hab hb hconst
  exact w.constant_run_real_coefficient_ne_zero h value a b hab.le hb z hconst
    (hg.2 a b hab (by simpa using hb))

end TwoPointCorrelations.ColumnWordPattern
end MWalksColumnBlockGeometry

section MWalksColumnWordSlices
namespace TwoPointCorrelations.ColumnWordPattern

open Finset

variable {α : Type*}

def slice (w : ColumnWordPattern α) (start len : ℕ) : ColumnWordPattern α where
  length := len
  label := fun t => w.label (start + t)
  forward := fun t => w.forward (start + t)
  padding := fun t => w.padding (start + t)
  otherColumns := fun t => w.otherColumns (start + t)

theorem slice_word (w : ColumnWordPattern α) (value : α → ℕ) (start len : ℕ)
    (h : start + len ≤ w.length) :
    (w.slice start len).word value = wordSlice (w.word value) start (start + len) := by
  apply List.ext_getElem
  · rw [word_length, wordSlice_length _ (by omega) (by simpa using h)]
    simp only [slice, Nat.add_sub_cancel_left]
  · intro i hi hj
    simp only [word, List.getElem_ofFn, wordSlice, List.getElem_take, List.getElem_drop,
      slice, step]

theorem slice_coefficient (w : ColumnWordPattern α) (h start len t : ℕ) :
    (w.slice start len).coefficient h t = w.coefficient h (start + t) := rfl

theorem block_geometry_of_slice (w : ColumnWordPattern α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (start len : ℕ)
    (hend : start + len ≤ w.length) (hshort : len ≤ s)
    (hw : PositiveWord h x (wordSlice (w.word value) start (start + len))) (hh : 0 < h)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (wordSlice (w.word value) start (start + len)).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (wordSlice (w.word value) start (start + len)) y →
      ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin len, i ≤ j → j ≤ k →
      w.label (start + i) = w.label (start + k) → w.label (start + j) = w.label (start + i)) ∧
    (∀ a b z, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, w.label t = z) → (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0) := by
  let u := w.slice start len
  have he : u.word value = wordSlice (w.word value) start (start + len) := w.slice_word value start len hend
  have hsub := (wordSlice_infix (w.word value) start (start + len)).subset
  have hg := u.positive_block_geometry value hvalue hprime
    (fun z t ht => hother z (start + t) (by change t < len at ht; omega))
    (by simpa only [he] using hw) hh hshort
    (fun a ha => heligible a (hsub (he ▸ ha)))
    (fun a ha => hq a (hsub (he ▸ ha)))
    (fun a ha => hsq a (hsub (he ▸ ha)))
    (fun a ha => hcard a (hsub (he ▸ ha)))
    (by rw [he]; exact hchain)
    (by
      intro p j hp
      have hj : j < len := by simpa only [word_length, u, slice] using hp.index_lt
      have hp' : TuplePrimeAt (w.word value) p (start + j) := by
        apply (tuplePrimeAt_slice _ start (start + len) p j (by omega)).mp
        rwa [he] at hp
      have hd := hsupport p (start + j) hp'
      exact ⟨hd.1, fun a ha => hd.2 a (hsub (he ▸ ha))⟩)
    (by simpa only [he] using hsurvive)
  refine ⟨hg.1, ?_⟩
  intro a b z ha hab hb hc
  have hn := hg.2 (a - start) (b - start) z (by omega) (by change b - start ≤ len; omega) (by
    intro t ht
    apply hc
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨by omega, by omega⟩)
  have heq := sum_Ico_add (fun t => (w.coefficient h t : ℝ)) (a - start) (b - start) start
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : start ≤ b)] at heq
  simpa only [u, slice_coefficient, heq] using hn

end TwoPointCorrelations.ColumnWordPattern
end MWalksColumnWordSlices

section MWalksIndexedQuotientPaths
namespace TwoPointCorrelations

open Finset

variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in

theorem indexed_chain_quotient_data (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K)
    (first : ℕ × α) (rest : List (ℕ × α))
    (hchain : (first :: rest).IsChain (IndexedRunStep label))
    (hname : ∀ p ∈ first :: rest, regularLabel (rename p.2) = p.2)
    (hline : ∀ p ∈ first :: rest,
      ∃ c : K, D.mkQ (formalDeparture label coefficient p.1) = anchor (rename p.2) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename p.2))))
    (hnonzero : ∀ p q, p ∈ first :: rest → q ∈ first :: rest → p.1 < q.1 →
      (∀ t ∈ Ico p.1 q.1, label t = p.2) → (∑ t ∈ Ico p.1 q.1, coefficient t) ≠ 0) :
    QuotientRunData D anchor regularLabel label coefficient first.1 (rename first.2)
      (rest.map (fun p => (p.1, rename p.2))) := by
  induction rest generalizing first with
  | nil => trivial
  | cons next rest ih =>
      have hfirst : first ∈ first :: next :: rest := List.mem_cons_self
      have hnext : next ∈ first :: next :: rest := by simp
      rcases hchain.rel with ⟨hlt, _, _, hne, hconst⟩
      refine ⟨hlt.le, ?_, hnonzero first next hfirst hnext hlt hconst, ?_, hline next hnext, ?_⟩
      · intro t ht
        rw [hname first hfirst]
        exact hconst t ht
      · intro heq
        apply hne
        calc
          first.2 = regularLabel (rename first.2) := (hname first hfirst).symm
          _ = regularLabel (rename next.2) := congrArg regularLabel heq
          _ = next.2 := hname next hnext
      · apply ih next hchain.tail
        · intro p hp
          exact hname p (List.mem_cons_of_mem _ hp)
        · intro p hp
          exact hline p (List.mem_cons_of_mem _ hp)
        · intro p q hp hq
          exact hnonzero p q (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq)

theorem indexed_regular_piece_quotient_data (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K) (start len : ℕ)
    (omitted : α → Bool) (first : ℕ × α) (rest : List (ℕ × α))
    (hpiece : Sum.inl (first :: rest) ∈ partitionColumnRuns (fun p => omitted p.2)
      (indexedBlockRuns label start len))
    (hname : ∀ z, omitted z = false → regularLabel (rename z) = z)
    (hline : ∀ t ∈ Ico start (start + len), omitted (label t) = false →
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (rename (label t)) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename (label t)))))
    (hnonzero : ∀ a b z, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, label t = z) → (∑ t ∈ Ico a b, coefficient t) ≠ 0) :
    QuotientRunData D anchor regularLabel label coefficient first.1 (rename first.2)
      (rest.map (fun p => (p.1, rename p.2))) := by
  have hinfix := partitionColumnRuns_regular_infix (fun p => omitted p.2)
    (indexedBlockRuns label start len) (first :: rest) hpiece
  have hmem : ∀ p ∈ first :: rest, p ∈ indexedBlockRuns label start len :=
    fun p hp => hinfix.sublist.subset hp
  have hreg := (partitionColumnRuns_regular_entries (fun p => omitted p.2)
    (indexedBlockRuns label start len) (first :: rest) hpiece).2
  apply indexed_chain_quotient_data D anchor regularLabel rename label coefficient first rest
    (partitionColumnRuns_regular_chain (IndexedRunStep label) _ _ _
      (indexedBlockRuns_chain label start len) hpiece)
  · intro p hp
    exact hname p.2 (hreg p hp)
  · intro p hp
    obtain ⟨hl, hu, he⟩ := indexedBlockRuns_mem label start len p (hmem p hp)
    simpa only [he] using hline p.1 (mem_Ico.mpr ⟨hl, hu⟩) (by rw [he]; exact hreg p hp)
  · intro p q hp hq hpq hconst
    obtain ⟨hl, _, _⟩ := indexedBlockRuns_mem label start len p (hmem p hp)
    obtain ⟨_, hu, _⟩ := indexedBlockRuns_mem label start len q (hmem q hq)
    exact hnonzero p.1 q.1 p.2 hl hpq hu.le hconst

end TwoPointCorrelations
end MWalksIndexedQuotientPaths

section MBoundsQuotientPathNumbering
namespace TwoPointCorrelations

open Finset SimpleGraph

private theorem inl_mem_incidenceVertices {ι V : Type*} (i j : ι) (steps : List (V × ι)) :
    Sum.inl j ∈ incidenceVertices i steps ↔ j ∈ i :: steps.map Prod.snd := by
  induction steps generalizing i with
  | nil => simp [incidenceVertices]
  | cons step rest ih =>
      rcases step with ⟨x, k⟩
      simp [incidenceVertices, ih]

variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]

theorem quotient_run_family_numbering {S N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (start : Fin S → ℕ) (first : Fin S → ι) (steps : Fin S → List (ℕ × ι))
    (hstart : ∀ i, ∃ c : K, D.mkQ (formalDeparture label coefficient (start i)) =
      anchor (first i) + c • D.mkQ (Pi.basisFun K α (regularLabel (first i))))
    (hdata : ∀ i, QuotientRunData D anchor regularLabel label coefficient (start i) (first i) (steps i))
    (hsize : (∑ i, (2 * (steps i).length + 1)) ≤ N) :
    ∃ (number : ι → ℕ) (code : ForestPathData.Code N S),
      (∀ i j, j ∈ first i :: (steps i).map Prod.snd → number j < N) ∧
      (∀ i j, j ∈ first i :: (steps i).map Prod.snd →
        ∀ k l, l ∈ first k :: (steps k).map Prod.snd → number j = number l → j = l) ∧
      ∀ i, evenEntries (decodeForestPaths code i) =
        (first i :: (steps i).map Prod.snd).map number := by
  classical
  let direction := fun j => D.mkQ (Pi.basisFun K α (regularLabel j))
  let G := affineIncidenceGraph (K := K) anchor direction
  let vertices := fun i => incidenceVertices (first i) (quotientRunSteps D label coefficient (steps i))
  have hne : ∀ i, vertices i ≠ [] := fun i => incidenceVertices_ne_nil _ _
  have hchain : ∀ i, (vertices i).IsChain G.Adj := fun i =>
    incidenceVertices_isChain anchor direction (first i) _
      (quotientRunData_incidenceChain D anchor regularLabel label coefficient
        (start i) (first i) (steps i) (hstart i) (hdata i))
  let starts := fun i => (vertices i).head (hne i)
  let finishes := fun i => (vertices i).getLast (hne i)
  let walk : ∀ i, G.Walk (starts i) (finishes i) := fun i =>
    Walk.ofSupport (vertices i) (hne i) (hchain i)
  have hsupport (i : Fin S) : (walk i).support = vertices i :=
    Walk.support_ofSupport (G := G) (hne i) (hchain i)
  have hG : G.IsAcyclic := affineIncidenceGraph_isAcyclic anchor direction hind
  have hred : ∀ i, List.IsChain (· ≠ ·) (walk i).edges := by
    intro i
    apply (hG.isPath_iff_isChain _).mp
    exact quotientRunData_simple D anchor regularLabel label coefficient hind
      (start i) (first i) (steps i) (hstart i) (hdata i)
  have hsize' : (∑ i, (walk i).support.length) ≤ N := by
    simp_rw [hsupport]
    simpa only [vertices, incidenceVertices_length, quotientRunSteps, List.length_map] using hsize
  obtain ⟨number, code, hinj, hbound, hdecode⟩ :=
    finite_walk_family_numbering starts finishes walk hG hred hsize'
      (Sum.elim (fun _ => true) (fun _ => false))
  have hmem : ∀ i j, j ∈ first i :: (steps i).map Prod.snd →
      Sum.inl j ∈ walkFamilySupport starts finishes walk := by
    intro i j hj
    apply mem_walkFamilySupport starts finishes walk i
    rw [hsupport]
    apply (inl_mem_incidenceVertices _ _ _).mpr
    simpa only [quotientRunSteps, List.map_map, Function.comp_def] using hj
  refine ⟨fun j => number (.inl j), code, ?_, ?_, ?_⟩
  · intro i j hj
    exact hbound _ (hmem i j hj)
  · intro i j hj k l hl heq
    exact Sum.inl.inj (hinj (hmem i j hj) (hmem k l hl) heq)
  · intro i
    rw [hdecode]
    rw [hsupport]
    rw [evenEntries_incidenceVertices]
    simp only [quotientRunSteps, List.map_map, Function.comp_def]

end TwoPointCorrelations
end MBoundsQuotientPathNumbering

section MBoundsRegularSegmentCoding
namespace TwoPointCorrelations

open Finset

variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]

theorem regular_segment_list_numbering {N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (segments : List (List (ℕ × ι)))
    (hne : ∀ segment ∈ segments, segment ≠ [])
    (hstart : ∀ first rest, first :: rest ∈ segments → ∃ c : K,
      D.mkQ (formalDeparture label coefficient first.1) =
        anchor first.2 + c • D.mkQ (Pi.basisFun K α (regularLabel first.2)))
    (hdata : ∀ first rest, first :: rest ∈ segments →
      QuotientRunData D anchor regularLabel label coefficient first.1 first.2 rest)
    (hsize : 2 * (segments.map List.length).sum ≤ N) :
    ∃ (number : ι → ℕ) (code : ForestPathData.Code N segments.length),
      (∀ segment ∈ segments, ∀ p ∈ segment, number p.2 < N) ∧
      (∀ segment ∈ segments, ∀ p ∈ segment, ∀ other ∈ segments, ∀ q ∈ other,
        number p.2 = number q.2 → p.2 = q.2) ∧
      List.ofFn (fun i => evenEntries (decodeForestPaths code i)) =
        segments.map (fun segment => segment.map (fun p => number p.2)) := by
  let seg : Fin segments.length → List (ℕ × ι) := segments.get
  have hseg (i : Fin segments.length) : seg i ∈ segments := List.get_mem _ _
  let first := fun i => (seg i).head (hne _ (hseg i))
  let rest := fun i => (seg i).tail
  have hsplit (i : Fin segments.length) : first i :: rest i = seg i :=
    List.cons_head_tail (hne _ (hseg i))
  have hmem (i : Fin segments.length) : first i :: rest i ∈ segments := by
    rw [hsplit]; exact hseg i
  have hs : (∑ i, (2 * (rest i).length + 1)) ≤ N := by
    apply le_trans (sum_le_sum (fun i _ => ?_))
      ((show (∑ i, 2 * (seg i).length) = 2 * (segments.map List.length).sum by
        rw [← mul_sum]
        congr 1
        rw [← List.sum_ofFn]
        change (List.ofFn (List.length ∘ segments.get)).sum = _
        rw [← List.map_ofFn, List.ofFn_get]).le.trans hsize)
    have hl := congrArg List.length (hsplit i)
    simp only [List.length_cons] at hl
    omega
  obtain ⟨number, code, hbound, hinj, hdecode⟩ :=
    quotient_run_family_numbering D anchor regularLabel label coefficient hind
      (fun i => (first i).1) (fun i => (first i).2) rest
      (fun i => hstart _ _ (hmem i)) (fun i => hdata _ _ (hmem i)) hs
  have hlabels (i : Fin segments.length) :
      (first i).2 :: (rest i).map Prod.snd = (seg i).map Prod.snd := by
    rw [← hsplit i]; rfl
  refine ⟨number, code, ?_, ?_, ?_⟩
  · intro segment hm p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
    apply hbound i p.2
    rw [hlabels]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · intro segment hm p hp other ho q hq heq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ho
    apply hinj i p.2 _ j q.2 _ heq
    · rw [hlabels]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · rw [hlabels]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · calc
      _ = List.ofFn (fun i => (seg i).map (fun p => number p.2)) := by
        congr 1
        funext i
        rw [hdecode, hlabels, List.map_map]
        rfl
      _ = _ := by
        change List.ofFn ((fun segment => segment.map (fun p => number p.2)) ∘ segments.get) = _
        rw [← List.map_ofFn, List.ofFn_get]

omit [Field K] [Fintype α] [DecidableEq ι] in

theorem regular_pieces_total_length_le (pieces : List (List α ⊕ α)) :
    ((pieces.filterMap (Sum.elim some (fun _ => none))).map List.length).sum ≤
      (pieces.flatMap (Sum.elim id List.singleton)).length := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece with
      | inl segment => simpa using Nat.add_le_add_left ih segment.length
      | inr a =>
          simp only [List.filterMap_cons, Sum.elim_inr, List.flatMap_cons, List.length_append]
          simpa only [List.singleton, List.length_cons, List.length_nil, Nat.add_zero] using
            (ih.trans (Nat.le_add_left _ 1))

end TwoPointCorrelations
end MBoundsRegularSegmentCoding

section MWalksIndexedBlockFamily
namespace TwoPointCorrelations

open Finset

private theorem decoded_forest_transport {N S T : ℕ} (h : S = T)
    (code : ForestPathData.Code N S) :
    List.ofFn (fun i => evenEntries (decodeForestPaths (h ▸ code) i)) =
      List.ofFn (fun i => evenEntries (decodeForestPaths code i)) := by
  cases h
  rfl

variable {α : Type*} [DecidableEq α]

def indexedRegularSegments (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) : List (List (ℕ × α)) :=
  blocks.flatMap (fun b =>
    (partitionColumnRuns (fun p => omitted p.2) (indexedBlockRuns label b.1 b.2)).filterMap
      (Sum.elim some (fun _ => none)))

theorem mem_indexedRegularSegments (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (segment : List (ℕ × α)) :
    segment ∈ indexedRegularSegments label omitted blocks ↔
      ∃ b ∈ blocks, Sum.inl segment ∈
        partitionColumnRuns (fun p => omitted p.2) (indexedBlockRuns label b.1 b.2) := by
  simp only [indexedRegularSegments, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, piece, hp, he⟩
    cases piece with
    | inl s => cases he; exact ⟨b, hb, hp⟩
    | inr z => simp at he
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, hb, .inl segment, hs, rfl⟩

theorem indexedRegularSegments_nonempty (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (segment : List (ℕ × α))
    (hs : segment ∈ indexedRegularSegments label omitted blocks) : segment ≠ [] := by
  obtain ⟨b, _, hb⟩ := (mem_indexedRegularSegments label omitted blocks segment).mp hs
  exact (partitionColumnRuns_regular_entries _ _ _ hb).1

theorem indexedBlockRuns_length_le (label : ℕ → α) (start len : ℕ) :
    (indexedBlockRuns label start len).length ≤ len := by
  have h := columnRunHeads_length_le ((blockLabelList label start len).map some) none
  rw [← indexedBlockRuns_labels] at h
  simpa only [List.length_map, blockLabelList, List.length_range] using h

theorem indexedRegularSegments_total_length (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) :
    ((indexedRegularSegments label omitted blocks).map List.length).sum ≤
      (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
      have hb := regular_pieces_total_length_le
        (partitionColumnRuns (fun p => omitted p.2) (indexedBlockRuns label b.1 b.2))
      rw [partitionColumnRuns_flatten] at hb
      have hb' := hb.trans (indexedBlockRuns_length_le label b.1 b.2)
      simpa only [indexedRegularSegments, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] using Nat.add_le_add hb' ih

theorem indexedRegularSegments_cover (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (b : ℕ × ℕ) (hb : b ∈ blocks) (z : α)
    (hz : z ∈ blockLabelList label b.1 b.2) (hregular : omitted z = false) :
    ∃ segment ∈ indexedRegularSegments label omitted blocks, ∃ p ∈ segment, p.2 = z := by
  have hr := mem_columnRunHeads _ z hz
  rw [← indexedBlockRuns_labels] at hr
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
  obtain ⟨segment, hs, hps⟩ := partitionColumnRuns_regular_cover
    (fun p : ℕ × α => omitted p.2) (indexedBlockRuns label b.1 b.2) p hp (by rw [he]; exact hregular)
  exact ⟨segment, (mem_indexedRegularSegments label omitted blocks segment).mpr ⟨b, hb, hs⟩,
    p, hps, he⟩

variable {K ι : Type*} [Field K] [Fintype α] [DecidableEq ι]

theorem indexed_block_family_numbering {N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ))
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (hname : ∀ z, omitted z = false → regularLabel (rename z) = z)
    (hline : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), omitted (label t) = false →
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (rename (label t)) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename (label t)))))
    (hnonzero : ∀ b ∈ blocks, ∀ a e z, b.1 ≤ a → a < e → e ≤ b.1 + b.2 →
      (∀ t ∈ Ico a e, label t = z) → (∑ t ∈ Ico a e, coefficient t) ≠ 0)
    (hsize : 2 * (blocks.map Prod.snd).sum ≤ N) :
    ∃ (number : ι → ℕ)
      (code : ForestPathData.Code N (indexedRegularSegments label omitted blocks).length),
      (∀ segment ∈ indexedRegularSegments label omitted blocks,
        ∀ p ∈ segment, number (rename p.2) < N) ∧
      (∀ segment ∈ indexedRegularSegments label omitted blocks, ∀ p ∈ segment,
        ∀ other ∈ indexedRegularSegments label omitted blocks, ∀ q ∈ other,
        number (rename p.2) = number (rename q.2) → p.2 = q.2) ∧
      List.ofFn (fun i => evenEntries (decodeForestPaths code i)) =
        (indexedRegularSegments label omitted blocks).map
          (fun segment => segment.map (fun p => number (rename p.2))) := by
  let segments := indexedRegularSegments label omitted blocks
  let relabel := fun p : ℕ × α => (p.1, rename p.2)
  let renamed := segments.map (List.map relabel)
  have hreg : ∀ segment ∈ segments, ∀ p ∈ segment, omitted p.2 = false := by
    intro segment hs p hp
    obtain ⟨b, _, hb⟩ := (mem_indexedRegularSegments label omitted blocks segment).mp hs
    exact (partitionColumnRuns_regular_entries _ _ _ hb).2 p hp
  have horigin : ∀ first rest, first :: rest ∈ renamed →
      ∃ p ps b, p :: ps ∈ segments ∧ b ∈ blocks ∧
        Sum.inl (p :: ps) ∈ partitionColumnRuns (fun p => omitted p.2)
          (indexedBlockRuns label b.1 b.2) ∧ first = relabel p ∧ rest = ps.map relabel := by
    intro first rest hs
    obtain ⟨segment, hsegment, he⟩ := List.mem_map.mp hs
    cases segment with
    | nil => simp at he
    | cons p ps =>
        obtain ⟨b, hb, hp⟩ := (mem_indexedRegularSegments label omitted blocks _).mp hsegment
        simp only [List.map_cons, List.cons.injEq] at he
        exact ⟨p, ps, b, hsegment, hb, hp, he.1.symm, he.2.symm⟩
  have hne : ∀ segment ∈ renamed, segment ≠ [] := by
    intro segment hs
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hs
    intro he
    exact indexedRegularSegments_nonempty label omitted blocks original ho (List.eq_nil_of_map_eq_nil he)
  have hstart : ∀ first rest, first :: rest ∈ renamed → ∃ c : K,
      D.mkQ (formalDeparture label coefficient first.1) =
        anchor first.2 + c • D.mkQ (Pi.basisFun K α (regularLabel first.2)) := by
    intro first rest hs
    obtain ⟨p, ps, b, _, hb, hp, rfl, _⟩ := horigin first rest hs
    have hm := (partitionColumnRuns_regular_infix _ _ _ hp).subset (List.mem_cons_self)
    obtain ⟨hl, hu, he⟩ := indexedBlockRuns_mem label b.1 b.2 p hm
    simpa only [relabel, he] using hline b hb p.1 (mem_Ico.mpr ⟨hl, hu⟩)
      (by rw [he]; exact (partitionColumnRuns_regular_entries _ _ _ hp).2 p List.mem_cons_self)
  have hdata : ∀ first rest, first :: rest ∈ renamed →
      QuotientRunData D anchor regularLabel label coefficient first.1 first.2 rest := by
    intro first rest hs
    obtain ⟨p, ps, b, _, hb, hp, rfl, rfl⟩ := horigin first rest hs
    exact indexed_regular_piece_quotient_data D anchor regularLabel rename label coefficient
      b.1 b.2 omitted p ps hp hname (hline b hb) (hnonzero b hb)
  have hbudget : 2 * (renamed.map List.length).sum ≤ N := by
    have h := Nat.mul_le_mul_left 2 (indexedRegularSegments_total_length label omitted blocks)
    simpa only [renamed, List.map_map, List.length_map, Function.comp_def] using h.trans hsize
  obtain ⟨number, code, hbound, hinj, hdecode⟩ := regular_segment_list_numbering D anchor
    regularLabel label coefficient hind renamed hne hstart hdata hbudget
  have hrenamedLength : renamed.length = segments.length := List.length_map (List.map relabel)
  let code' : ForestPathData.Code N segments.length := hrenamedLength ▸ code
  have hcode : List.ofFn (fun i => evenEntries (decodeForestPaths code' i)) =
      segments.map (fun segment => segment.map (fun p => number (rename p.2))) := by
    change List.ofFn (fun i => evenEntries (decodeForestPaths (hrenamedLength ▸ code) i)) = _
    rw [decoded_forest_transport]
    simpa only [renamed, List.map_map, relabel, Function.comp_def] using hdecode
  refine ⟨number, code', ?_, ?_, hcode⟩
  · intro segment hs p hp
    exact hbound (segment.map relabel) (List.mem_map.mpr ⟨segment, hs, rfl⟩)
      (relabel p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro segment hs p hp other ho q hq he
    have hr := hinj (segment.map relabel) (List.mem_map.mpr ⟨segment, hs, rfl⟩)
      (relabel p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (other.map relabel) (List.mem_map.mpr ⟨other, ho, rfl⟩)
      (relabel q) (List.mem_map.mpr ⟨q, hq, rfl⟩) he
    exact (hname p.2 (hreg segment hs p hp)).symm.trans
      ((congrArg regularLabel hr).trans (hname q.2 (hreg other ho q hq)))

end TwoPointCorrelations
end MWalksIndexedBlockFamily

section MWalksBlockFamilyDecoding
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

theorem columnChunkPieces_via_blocks (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    columnChunkPieces omitted chunks =
      (chunks.filterMap (Sum.elim some (fun _ => none))).flatMap
        (fun block => partitionColumnRuns omitted (columnRunHeads (block.map some) none)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk with
      | inl block =>
          simpa only [columnChunkPieces, List.flatMap_cons, List.filterMap_cons, Sum.elim_inl] using
            congrArg (fun rest => partitionColumnRuns omitted
              (columnRunHeads (block.map some) none) ++ rest) ih
      | inr a =>
          simpa only [columnChunkPieces, List.flatMap_cons, List.filterMap_cons,
            Sum.elim_inr, List.nil_append] using ih

theorem columnChunkPieces_from_intervals (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2)) :
    columnChunkPieces omitted chunks = blocks.flatMap (fun b =>
      partitionColumnRuns omitted (columnRunHeads ((blockLabelList label b.1 b.2).map some) none)) := by
  rw [columnChunkPieces_via_blocks, hblocks, List.flatMap_map]

theorem indexedRegularSegments_labels (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) :
    (indexedRegularSegments label omitted blocks).map (List.map Prod.snd) =
      (blocks.flatMap (fun b => partitionColumnRuns omitted
        (columnRunHeads ((blockLabelList label b.1 b.2).map some) none))).filterMap
          (Sum.elim some (fun _ => none)) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
      change ((_ ++ indexedRegularSegments label omitted blocks).map (List.map Prod.snd)) = _
      rw [List.map_append]
      simp only [List.flatMap_cons, List.filterMap_append]
      rw [ih]
      congr 1
      rw [← mapped_pieces_regular, indexedBlockRuns_partition]

theorem indexedRegularSegments_eq_regular_pieces (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2)) :
    (indexedRegularSegments label omitted blocks).map (List.map Prod.snd) =
      (columnChunkPieces omitted chunks).filterMap (Sum.elim some (fun _ => none)) := by
  rw [columnChunkPieces_from_intervals label omitted chunks blocks hblocks]
  exact indexedRegularSegments_labels label omitted blocks

omit [DecidableEq α] in

theorem perfect_entry_mem_block (chunks : List (List α ⊕ α)) (a : α)
    (ha : (a, true) ∈ columnChunkEntries chunks) :
    ∃ block, Sum.inl block ∈ chunks ∧ a ∈ block := by
  obtain ⟨chunk, hc, ha⟩ := List.mem_flatMap.mp ha
  cases chunk with
  | inl block =>
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp ha
      have he : b = a := congrArg Prod.fst heq
      exact ⟨block, hc, he ▸ hb⟩
  | inr b =>
      have heq := List.mem_singleton.mp ha
      have hfalse : false = true := (congrArg Prod.snd heq).symm
      contradiction

theorem perfect_regular_entry_covered (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2))
    (a : α) (ha : (a, true) ∈ columnChunkEntries chunks) (hr : omitted a = false) :
    ∃ segment ∈ indexedRegularSegments label omitted blocks, ∃ p ∈ segment, p.2 = a := by
  obtain ⟨block, hb, hab⟩ := perfect_entry_mem_block chunks a ha
  have hm : block ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
    List.mem_filterMap.mpr ⟨.inl block, hb, rfl⟩
  rw [hblocks] at hm
  obtain ⟨b, hbb, he⟩ := List.mem_map.mp hm
  apply indexedRegularSegments_cover label omitted blocks b hbb a _ hr
  rwa [he]

end TwoPointCorrelations
end MWalksBlockFamilyDecoding

section MBoundsRegularFamilyNames
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α] {n N : ℕ}

omit [DecidableEq α] in
theorem perfect_label_entry (label : Fin n → α) (perfect : Finset (Fin n))
    (chunks : List (List α ⊕ α))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (i : Fin n) (hi : i ∈ perfect) : (label i, true) ∈ columnChunkEntries chunks := by
  rw [hentries]
  simp only [columnPositionEntries, List.map_ofFn, Function.comp_def]
  apply List.mem_ofFn.mpr
  exact ⟨i, by simp [hi]⟩

omit [DecidableEq α] in
theorem perfect_label_position (label : Fin n → α) (perfect : Finset (Fin n))
    (chunks : List (List α ⊕ α))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (a : α) (ha : (a, true) ∈ columnChunkEntries chunks) :
    ∃ i ∈ perfect, label i = a := by
  rw [hentries] at ha
  simp only [columnPositionEntries, List.map_ofFn, Function.comp_def, List.mem_ofFn] at ha
  obtain ⟨i, he⟩ := ha
  have hlabel : label i = a := congrArg Prod.fst he
  have hperfect : decide (i ∈ perfect) = true := congrArg Prod.snd he
  exact ⟨i, of_decide_eq_true hperfect, hlabel⟩

theorem regular_family_name_properties (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (lineNumber : α → ℕ)
    (hnumber : ∀ z (hz : z ∈ regular), lineNumber z = number ⟨z, hz⟩)
    (labelNat : ℕ → α)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (hbound : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment, lineNumber p.2 < N)
    (hinj : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment,
      ∀ other ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ q ∈ other, lineNumber p.2 = lineNumber q.2 → p.2 = q.2) :
    (∀ i ∈ perfect, ∀ hi : label i ∈ regular, number ⟨label i, hi⟩ < N) ∧
    (∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j) := by
  have hcover (i : Fin n) (hi : i ∈ perfect) (hr : label i ∈ regular) :
      ∃ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∃ p ∈ segment, p.2 = label i := by
    exact perfect_regular_entry_covered labelNat (fun z => decide (z ∉ regular)) chunks blocks
      hblocks (label i) (perfect_label_entry label perfect chunks hentries i hi) (by simp [hr])
  have hnamed (i : Fin n) (hi : label i ∈ regular) (p : ℕ × α) (hp : p.2 = label i) :
      lineNumber p.2 = number ⟨label i, hi⟩ := by
    rw [hp]
    exact hnumber (label i) hi
  constructor
  · intro i hi hr
    obtain ⟨segment, hs, p, hp, he⟩ := hcover i hi hr
    simpa only [hnamed i hr p he] using hbound segment hs p hp
  · intro i hi j hj hri hrj heq
    obtain ⟨segment, hs, p, hp, hpi⟩ := hcover i hi hri
    obtain ⟨other, ho, q, hq, hqj⟩ := hcover j hj hrj
    have he : lineNumber p.2 = lineNumber q.2 := by
      simpa only [hnamed i hri p hpi, hnamed j hrj q hqj] using heq
    exact hpi.symm.trans ((hinj segment hs p hp other ho q hq he).trans hqj)

end TwoPointCorrelations
end MBoundsRegularFamilyNames

section MWalksColumnForestAssembly
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

theorem column_code_from_regular_forest {n N O I : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (lineNumber : α → ℕ)
    (hnumber : ∀ z (hz : z ∈ regular), lineNumber z = number ⟨z, hz⟩)
    (labelNat : ℕ → α)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (pathCode : ForestPathData.Code N
      (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length)
    (hbound : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment, lineNumber p.2 < N)
    (hinj : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment,
      ∀ other ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ q ∈ other, lineNumber p.2 = lineNumber q.2 → p.2 = q.2)
    (hdecode : List.ofFn (fun i => evenEntries (decodeForestPaths pathCode i)) =
      (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).map
        (fun segment => segment.map (fun p => lineNumber p.2)))
    (hO : omittedPieceCount (columnChunkPieces (fun z => decide (z ∉ regular)) chunks) ≤ O)
    (hI : ((columnPositionEntries perfect).filter (fun a => !a.2)).length ≤ I) :
    ∃ code : ColumnDecoderCode N
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length O I,
      (decodeColumnLabels code).take n =
        List.ofFn (canonicalColumnName label perfect (forestPerfectName label perfect regular number)) ∧
      decodeColumnPrefixPattern hn code = (fun i j => decide (label i = label j)) := by
  let isOmitted := fun z : α => decide (z ∉ regular)
  let segments := indexedRegularSegments labelNat isOmitted blocks
  let names := forestPerfectName label perfect regular number
  let f := observedColumnName label perfect names
  let raw := columnChunkPieces isOmitted chunks
  let pieces := raw.map (Sum.map (List.map f) f)
  let namedChunks := chunks.map (Sum.map (List.map f) f)
  let cuts := columnChunkCuts namedChunks
  have hprops := regular_family_name_properties label perfect regular number lineNumber hnumber
    labelNat chunks blocks hentries hblocks hbound hinj
  have heq (i j : Fin n) : f (label i) = f (label j) ↔ label i = label j :=
    observed_forest_name_eq_iff label perfect regular number hprops.2 i j
  have hlocal : ∀ block, Sum.inl block ∈ chunks →
      ∀ a ∈ block, ∀ b ∈ block, f a = f b ↔ a = b := by
    intro block hb a ha b hbb
    have ha' : (a, true) ∈ columnChunkEntries chunks :=
      List.mem_flatMap.mpr ⟨.inl block, hb, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have hb' : (b, true) ∈ columnChunkEntries chunks :=
      List.mem_flatMap.mpr ⟨.inl block, hb, List.mem_map.mpr ⟨b, hbb, rfl⟩⟩
    obtain ⟨i, _, hi⟩ := perfect_label_position label perfect chunks hentries a ha'
    obtain ⟨j, _, hj⟩ := perfect_label_position label perfect chunks hentries b hb'
    simpa only [hi, hj] using heq i j
  have hcuts : cuts.map Prod.fst = canonicalPerfectEntries label perfect names := by
    change (columnChunkCuts namedChunks).map Prod.fst = _
    rw [columnChunkCuts_values]
    change (columnChunkEntries (chunks.map (Sum.map (List.map f) f))).map _ = _
    rw [columnChunkEntries_map, hentries]
    simp only [columnPositionEntries, List.map_ofFn, canonicalPerfectEntries,
      Function.comp_def]
    congr 1
    funext i
    by_cases hi : i ∈ perfect <;> simp [f, observedColumnName_at, hi]
  have hpieces : pieces.length ≤ N := by
    change (raw.map _).length ≤ N
    rw [List.length_map]
    apply (columnChunkPieces_length_le isOmitted chunks).trans
    rw [hentries, List.length_map]
    simpa only [columnPositionEntries, List.length_ofFn] using hn
  have hlabels : segments.map (List.map Prod.snd) =
      raw.filterMap (Sum.elim some (fun _ => none)) :=
    indexedRegularSegments_eq_regular_pieces labelNat isOmitted chunks blocks hblocks
  have hregularName : ∀ segment ∈ segments, ∀ p ∈ segment,
      f p.2 = .regular (lineNumber p.2) := by
    intro segment hs p hp
    have hs' : segment.map Prod.snd ∈ raw.filterMap (Sum.elim some (fun _ => none)) := by
      rw [← hlabels]
      exact List.mem_map.mpr ⟨segment, hs, rfl⟩
    obtain ⟨piece, hpiece, hs'⟩ := List.mem_filterMap.mp hs'
    have hinl : Sum.inl (segment.map Prod.snd) ∈ raw := by
      cases piece with
      | inl l => cases hs'; exact hpiece
      | inr a => simp at hs'
    have hm := (columnChunkPieces_regular_membership isOmitted chunks _ hinl).2 p.2
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hr : p.2 ∈ regular := by simpa only [isOmitted, decide_eq_false_iff_not, not_not] using hm.1
    obtain ⟨i, hip, hi⟩ := perfect_label_position label perfect chunks hentries p.2 hm.2
    have hir : label i ∈ regular := hi.symm ▸ hr
    have hn' : lineNumber p.2 = number ⟨label i, hir⟩ := by
      rw [← hi]
      exact hnumber (label i) hir
    calc
      f p.2 = f (label i) := congrArg f hi.symm
      _ = .regular (number ⟨label i, hir⟩) := observed_forest_name_regular label perfect regular number i hip hir
      _ = _ := congrArg CanonicalColumnLabel.regular hn'.symm
  have hregular : List.ofFn (fun i => (evenEntries (decodeForestPaths pathCode i)).map
      CanonicalColumnLabel.regular) = pieces.filterMap (Sum.elim some (fun _ => none)) := by
    have hd := congrArg (List.map (List.map CanonicalColumnLabel.regular)) hdecode
    simp only [List.map_ofFn, List.map_map, Function.comp_def] at hd
    calc
      _ = segments.map (fun segment => segment.map (fun p => .regular (lineNumber p.2))) := hd
      _ = segments.map (fun segment => segment.map (fun p => f p.2)) := by
        apply List.map_congr_left
        intro segment hs
        apply List.map_congr_left
        intro p hp
        exact (hregularName segment hs p hp).symm
      _ = (segments.map (List.map Prod.snd)).map (List.map f) := by
        simp only [List.map_map, Function.comp_def]
      _ = (raw.filterMap (Sum.elim some (fun _ => none))).map (List.map f) := by rw [hlabels]
      _ = _ := (mapped_pieces_regular f raw).symm
  have homit : ∀ a ∈ pieces.filterMap (Sum.elim (fun _ => none) some),
      ∃ j : Fin N, a = .omitted j.val := by
    intro a ha
    change a ∈ (raw.map (Sum.map (List.map f) f)).filterMap _ at ha
    rw [mapped_pieces_omitted] at ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨piece, hp, hz⟩ := List.mem_filterMap.mp hz
    have hinr : Sum.inr z ∈ raw := by
      cases piece with
      | inl l => simp at hz
      | inr b => cases hz; exact hp
    have hm := columnChunkPieces_omitted_membership isOmitted chunks z hinr
    have hr : z ∉ regular := of_decide_eq_true hm.1
    obtain ⟨i, hip, hi⟩ := perfect_label_position label perfect chunks hentries z hm.2
    have hir : label i ∉ regular := hi.symm ▸ hr
    refine ⟨Fin.castLE hn (columnRepresentative label perfect i), ?_⟩
    simpa only [f, names, hi, Fin.val_castLE] using
      observed_forest_name_omitted label perfect regular number i hip hir
  obtain ⟨omittedNames, holen, homap⟩ := omitted_names_lift _ homit
  have ho : omittedNames.length ≤ O := by
    rw [holen]
    change ((raw.map (Sum.map (List.map f) f)).filterMap _).length ≤ O
    rw [mapped_pieces_omitted, List.length_map]
    exact hO
  have hheads : pieces.flatMap (Sum.elim id List.singleton) = columnRunHeadsWithCuts cuts none :=
    mapped_column_pieces_heads f isOmitted chunks hlocal
  obtain ⟨code, hprefix⟩ := canonical_column_encoding hN hn label perfect names pathCode cuts hcuts pieces hpieces []
    (by simpa only [List.append_nil] using hregular) omittedNames ho homap.symm hheads hI
  exact ⟨code, hprefix, column_prefix_pattern_recovers hn code label _ hprefix
    (canonical_forest_name_eq_iff label perfect regular number hprops.2)⟩

end TwoPointCorrelations
end MWalksColumnForestAssembly

section MWalksColumnGeometryEncoding
namespace TwoPointCorrelations

open Finset

private theorem partition_all_omitted {α : Type*} (runs : List α) :
    partitionColumnRuns (fun _ => true) runs = runs.map Sum.inr := by
  induction runs with
  | nil => rfl
  | cons a runs ih => simp only [partitionColumnRuns, ite_true, List.map_cons, ih]

theorem indexedRegularSegments_eq_nil {α : Type*} [DecidableEq α]
    (label : ℕ → α) (omitted : α → Bool) (blocks : List (ℕ × ℕ))
    (h : ∀ z, omitted z = true) : indexedRegularSegments label omitted blocks = [] := by
  have ho : omitted = fun _ => true := funext h
  subst omitted
  have hp (runs : List (ℕ × α)) :
      (partitionColumnRuns (fun _ => true) runs).filterMap (Sum.elim some (fun _ => none)) = [] := by
    rw [partition_all_omitted]
    simp only [List.filterMap_map, Function.comp_def, Sum.elim_inr, List.filterMap_eq_nil_iff]
    simp
  apply List.flatMap_eq_nil_iff.mpr
  intro b _
  exact hp _

private def emptyForestPathCode (N : ℕ) : ForestPathData.Code N 0 :=
  (⟨BinaryTree.nil, by simp⟩, Fin.elim0)

theorem column_code_from_quotient_geometry {α : Type*} [Fintype α] [DecidableEq α]
    {n N O I : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n)) (regular : Finset α)
    (labelNat : ℕ → α) (coefficient : ℕ → ℝ)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : columnChunkEntries chunks =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (D : Submodule ℝ (α → ℝ)) (anchor : regular → (α → ℝ) ⧸ D)
    (hind : LinearIndependent ℝ (fun z : regular => D.mkQ (Pi.basisFun ℝ α z)))
    (hline : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) = anchor ⟨labelNat t, ht⟩ +
        c • D.mkQ (Pi.basisFun ℝ α (labelNat t)))
    (hnonzero : ∀ b ∈ blocks, ∀ a e z, b.1 ≤ a → a < e → e ≤ b.1 + b.2 →
      (∀ t ∈ Ico a e, labelNat t = z) → (∑ t ∈ Ico a e, coefficient t) ≠ 0)
    (hsize : 2 * (blocks.map Prod.snd).sum ≤ N)
    (hO : omittedPieceCount (columnChunkPieces (fun z => decide (z ∉ regular)) chunks) ≤ O)
    (hI : ((columnPositionEntries perfect).filter (fun a => !a.2)).length ≤ I) :
    ∃ code : ColumnDecoderCode N
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length O I,
      decodeColumnPrefixPattern hn code = fun i j => decide (label i = label j) := by
  classical
  by_cases hR : regular.Nonempty
  · let base : regular := ⟨hR.choose, hR.choose_spec⟩
    let rename : α → regular := fun z => if hz : z ∈ regular then ⟨z, hz⟩ else base
    have hrename (z : α) (hz : z ∈ regular) : rename z = ⟨z, hz⟩ := by
      simp only [rename, dite_eq_left hz]
    have hname : ∀ z, decide (z ∉ regular) = false → (rename z : α) = z := by
      intro z hz
      have hr : z ∈ regular := by simpa using hz
      rw [hrename z hr]
    have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), decide (labelNat t ∉ regular) = false →
        ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) = anchor (rename (labelNat t)) +
          c • D.mkQ (Pi.basisFun ℝ α (rename (labelNat t))) := by
      intro b hb t ht hr
      have hm : labelNat t ∈ regular := by simpa using hr
      simpa only [hrename _ hm] using hline b hb t ht hm
    obtain ⟨number, pathCode, hbound, hinj, hdecode⟩ := indexed_block_family_numbering D anchor
      (fun z : regular => (z : α)) rename labelNat coefficient (fun z => decide (z ∉ regular))
      blocks hind hname hl hnonzero hsize
    obtain ⟨code, _, hp⟩ := column_code_from_regular_forest hN hn label perfect regular number
      (fun z => number (rename z)) (fun z hz => congrArg number (hrename z hz))
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hdecode hO hI
    exact ⟨code, hp⟩
  · have hno (z : α) : z ∉ regular := fun hz => hR ⟨z, hz⟩
    have hs := indexedRegularSegments_eq_nil labelNat (fun z => decide (z ∉ regular)) blocks
      (fun z => by simp [hno z])
    let number : regular → ℕ := fun z => False.elim (hno z z.property)
    let pathCode : ForestPathData.Code N
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length := by
      rw [hs]
      exact emptyForestPathCode N
    have hbound : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment, (0 : ℕ) < N := by simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hinj : ∀ segment ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment,
        ∀ other ∈ indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ q ∈ other, (0 : ℕ) = 0 → p.2 = q.2 := by
      simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hd : List.ofFn (fun i => evenEntries (decodeForestPaths pathCode i)) =
        (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).map
          (fun segment => segment.map (fun _ => (0 : ℕ))) := by
      have hl : (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length = 0 := by rw [hs]; rfl
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_ofFn, hl]) |>.trans (by rw [hs]; rfl)
    obtain ⟨code, _, hp⟩ := column_code_from_regular_forest hN hn label perfect regular number
      (fun _ => 0) (fun z hz => (hno z hz).elim)
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hd hO hI
    exact ⟨code, hp⟩

end TwoPointCorrelations
end MWalksColumnGeometryEncoding

section MBoundsLowRankColumnEncoding
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def imperfectColumnCount (perfect : Finset (Fin n)) : ℕ :=
  ((columnPositionEntries perfect).filter (fun p => !p.2)).length

theorem imperfectColumnCount_le (perfect : Finset (Fin n)) :
    imperfectColumnCount perfect ≤ n := by
  exact (List.length_filter_le _ _).trans (by simp [columnPositionEntries])

def ShortColumnGeometry (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s : ℕ) : Prop :=
  ∀ start len, start + len ≤ n → len ≤ s →
      (∀ t ∈ intervalPositions (start, len), columnNatPerfect perfect t = true) →
      (∀ i j k : Fin (blockLabelList (columnNatLabel label hn) start len).length,
        i ≤ j → j ≤ k →
        (blockLabelList (columnNatLabel label hn) start len).get i =
          (blockLabelList (columnNatLabel label hn) start len).get k →
        (blockLabelList (columnNatLabel label hn) start len).get j =
          (blockLabelList (columnNatLabel label hn) start len).get i) ∧
      (∀ a b z, start ≤ a → a < b → b ≤ start + len →
        (∀ t ∈ Ico a b, columnNatLabel label hn t = z) →
        (∑ t ∈ Ico a b, coefficient t) ≠ 0)

theorem low_rank_short_column_code (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : ShortColumnGeometry label hn coefficient perfect s) :
    ∃ omittedLabels blocks segments omittedRuns : ℕ,
      omittedLabels < 2 * r ∧
      blocks ≤ n / s + imperfectColumnCount perfect + 1 ∧
      segments ≤ (omittedLabels + 1) * blocks ∧
      omittedRuns ≤ omittedLabels * blocks ∧
      segments ≤ n ∧ omittedRuns ≤ n ∧
      ∃ code : ColumnDecoderCode (2 * n) segments omittedRuns (imperfectColumnCount perfect),
        decodeColumnPrefixPattern (show n ≤ 2 * n by omega) code =
          fun i j => decide (label i = label j) := by
  classical
  let labelNat := columnNatLabel label hn
  let chunks := shortColumnChunks label hn perfect s
  obtain ⟨blocks, hblocks, hsum, hcount, hvalid⟩ := shortColumnChunks_blocks label hn perfect s hs
  obtain ⟨D, regular, anchor, hsmall, hind, hline⟩ :=
    exists_regular_line_anchors (fun i : perfect => label i.val)
      (fun i => formalDeparture labelNat coefficient i.val.val) r hno
  have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) =
        anchor ⟨labelNat t, ht⟩ + c • D.mkQ (Pi.basisFun ℝ α (labelNat t)) := by
    intro b hb t ht hr
    obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
    have htn : t < n := (mem_Ico.mp ht).2.trans_le (hvalid b hb).1
    have htp : columnNatPerfect perfect t = true := (hvalid b hb).2.2 t (by
      simp only [intervalPositions, List.mem_map, List.mem_range]
      exact ⟨t - b.1, by omega, by omega⟩)
    have hip : (⟨t, htn⟩ : Fin n) ∈ perfect := by
      simpa only [columnNatPerfect, dite_eq_left htn, decide_eq_true_eq] using htp
    exact hline ⟨labelNat t, hr⟩ ⟨⟨t, htn⟩, hip⟩ (by
      change label ⟨t, htn⟩ = columnNatLabel label hn t
      simp only [columnNatLabel, dite_eq_left htn])
  have hg (b) (hb : b ∈ blocks) := hgeometry b.1 b.2
    (hvalid b hb).1 (hvalid b hb).2.1 (hvalid b hb).2.2
  have hi : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length,
      i ≤ j → j ≤ k → l.get i = l.get k → l.get j = l.get i := by
    intro l hl
    have hm : l ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
      List.mem_filterMap.mpr ⟨.inl l, hl, rfl⟩
    rw [hblocks] at hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact (hg b hb).1
  have ho := columnChunk_piece_budgets chunks regularᶜ hi
  let pieces := columnChunkPieces (fun z => decide (z ∉ regular)) chunks
  let S := (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).length
  let O := omittedPieceCount pieces
  have hp : (indexedRegularSegments labelNat (fun z => decide (z ∉ regular)) blocks).map
      (List.map Prod.snd) = pieces.filterMap (Sum.elim some (fun _ => none)) :=
    indexedRegularSegments_eq_regular_pieces labelNat _ chunks blocks hblocks
  have hS : S = regularPieceCount pieces := by
    have he := congrArg List.length hp
    simpa only [List.length_map, regularPieceCount] using he
  have hB : perfectChunkCount chunks = blocks.length := by
    change (chunks.filterMap (Sum.elim some (fun _ => none))).length = blocks.length
    change (shortColumnChunks label hn perfect s |>.filterMap (Sum.elim some (fun _ => none))).length = _
    rw [hblocks, List.length_map]
  have hO : O ≤ regularᶜ.card * blocks.length := by
    simpa only [pieces, mem_compl, hB] using ho.1
  have hSbound : S ≤ (regularᶜ.card + 1) * blocks.length := by
    rw [hS]
    simpa only [pieces, mem_compl, hB] using ho.2
  have hentries := shortColumnChunks_entries label hn perfect s
  have hpieces : pieces.length ≤ n := (columnChunkPieces_length_le _ chunks).trans (by
    rw [hentries]
    simp only [List.length_map, columnPositionEntries, List.length_ofFn]
    exact le_rfl)
  have hSn : S ≤ n := by
    rw [hS]
    exact (List.length_filterMap_le _ _).trans hpieces
  have hOn : O ≤ n := (List.length_filterMap_le _ _).trans hpieces
  obtain ⟨code, hcode⟩ := column_code_from_quotient_geometry (by omega : 0 < 2 * n)
    (by omega : n ≤ 2 * n) label perfect regular labelNat coefficient chunks blocks hentries hblocks
    D anchor hind hl (fun b hb => (hg b hb).2) (Nat.mul_le_mul_left 2 hsum) le_rfl le_rfl
  exact ⟨regularᶜ.card, blocks.length, S, O, hsmall, hcount, hSbound, hO, hSn, hOn, code, hcode⟩

end TwoPointCorrelations
end MBoundsLowRankColumnEncoding

section MBoundsLitBlockGeometry
namespace TwoPointCorrelations

open Finset

theorem positiveWord_iff_departures (h : ℕ) (x : ℤ) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + wordDisplacement h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [positiveWord_cons, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              wordDisplacement_cons, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            wordDisplacement_cons, add_assoc] using hw ⟨i.val + 1, by simp⟩

theorem positiveWord_slice_of_lit {h : ℕ} {x : ℤ} {w : List SignedStep}
    (start len : ℕ) (hend : start + len ≤ w.length)
    (hlit : ∀ i : Fin w.length, start ≤ i.val → i.val < start + len →
      (w.get i).divisor ∣ x + wordDisplacement h (w.take i.val)) :
    PositiveWord h (x + wordDisplacement h (w.take start)) (wordSlice w start (start + len)) := by
  rw [positiveWord_iff_departures]
  intro i
  have hi : i.val < len := by
    have hl : (wordSlice w start (start + len)).length = len := by
      rw [wordSlice_length w (a := start) (b := start + len) (by omega) hend, Nat.add_sub_cancel_left]
    exact i.isLt.trans_eq hl
  have hp := hlit ⟨start + i.val, by omega⟩
    (show start ≤ start + i.val by omega) (show start + i.val < start + len by omega)
  have htake : (wordSlice w start (start + len)).take i.val = wordSlice w start (start + i.val) := by
    simp only [wordSlice, List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left hi.le]
  have he := congrArg (wordDisplacement h) (wordSlice_split w (show start ≤ start + i.val by omega))
  rw [wordDisplacement_append] at he
  change ((wordSlice w start (start + len))[i.val]).divisor ∣ _
  rw [htake]
  simpa only [List.get_eq_getElem, wordSlice, List.getElem_take, List.getElem_drop,
    ← he, add_assoc] using hp

theorem wordVertex_slice {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (start len : ℕ)
    (hy : WordVertex h (x + wordDisplacement h (w.take start))
      (wordSlice w start (start + len)) y) : WordVertex h x w y := by
  obtain ⟨a, b, hab, hy⟩ := hy
  refine ⟨w.take start ++ a, b ++ w.drop (start + len), ?_, ?_⟩
  · calc
      w = w.take (start + len) ++ w.drop (start + len) := (List.take_append_drop _ _).symm
      _ = (w.take start ++ wordSlice w start (start + len)) ++ w.drop (start + len) := by
        rw [wordSlice_split w (by omega)]
      _ = (w.take start ++ a) ++ (b ++ w.drop (start + len)) := by
        rw [hab]
        simp only [List.append_assoc]
  · rw [wordDisplacement_append]
    simpa only [add_assoc] using hy

namespace ColumnWordPattern

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in

theorem short_geometry_of_lit (w : ColumnWordPattern α) (hn : 0 < w.length)
    (value : α → ℕ) (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h)
    (perfect : Finset (Fin w.length))
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + wordDisplacement h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : ∀ start len, start + len ≤ w.length → len ≤ s →
      (∀ t ∈ intervalPositions (start, len), columnNatPerfect perfect t = true) →
      (wordSlice (w.word value) start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    ShortColumnGeometry (fun i : Fin w.length => w.label i.val) hn
      (fun t => (w.coefficient h t : ℝ)) perfect s := by
  intro start len hend hlen hperfect
  have hlabel (t : ℕ) (ht : t < w.length) :
      columnNatLabel (fun i : Fin w.length => w.label i.val) hn t = w.label t := by
    simp only [columnNatLabel, dite_eq_left ht]
  have hpositive := positiveWord_slice_of_lit (h := h) (x := x) (w := w.word value)
    start len (by simpa using hend) (by
      intro i hlo hhi
      have hit : i.val < w.length := by simpa only [word_length] using i.isLt
      have hp := hperfect i.val (by
        simp only [intervalPositions, List.mem_map, List.mem_range]
        exact ⟨i.val - start, by omega, by omega⟩)
      have him : (⟨i.val, hit⟩ : Fin w.length) ∈ perfect := by
        simpa only [columnNatPerfect, dite_eq_left hit, decide_eq_true_eq] using hp
      change ((w.word value)[i.val]).divisor ∣ _
      simpa only [word, List.getElem_ofFn] using hlit ⟨i.val, hit⟩ him)
  have hg := w.block_geometry_of_slice value hvalue hprime hother start len hend hlen
    hpositive hh heligible hq hsq hcard (hchain start len hend hlen hperfect) hsupport
    (fun y hy => hsurvive y (wordVertex_slice start len hy))
  constructor
  · intro i j k hij hjk he
    have hi : i.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using i.isLt
    have hj : j.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using j.isLt
    have hk : k.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using k.isLt
    have hget (q : Fin (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).length)
        (hq : q.val < len) :
        (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).get q =
          w.label (start + q.val) := by
      change (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len)[q.val] = _
      simp only [blockLabelList, List.getElem_map, List.getElem_range]
      exact hlabel _ (by omega)
    rw [hget i hi, hget k hk] at he
    rw [hget j hj, hget i hi]
    exact hg.1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk he
  · intro a b z ha hab hb hc
    apply hg.2 a b z ha hab hb
    intro t ht
    rw [← hlabel t (by have := (mem_Ico.mp ht).2; omega)]
    exact hc t ht

end ColumnWordPattern

end TwoPointCorrelations
end MBoundsLitBlockGeometry

section MBoundsLowRankColumnCover
namespace TwoPointCorrelations

open Finset Filter

theorem low_rank_column_in_budget_universe {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (n : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount perfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : ShortColumnGeometry label hn coefficient perfect s) :
    ∃ code : BudgetColumnCode (2 * n) L,
      decodeBudgetColumnPattern (show n ≤ 2 * n by omega) code =
        fun i j => decide (label i = label j) := by
  obtain ⟨O, B, S, R, hO, hB, hS, hR, hSn, hRn, code, hcode⟩ :=
    low_rank_short_column_code label hn coefficient perfect s r hs hno hgeometry
  have hO' : (O : ℝ) ≤ 2 * L ^ (1 / 50 : ℝ) := by
    have : (O : ℝ) < 2 * r := by exact_mod_cast hO
    linarith
  have hbudget := column_budget_bound L hL n s (imperfectColumnCount perfect) O B S R
    hnL hsL hI hO' (by omega) hS hR
  obtain ⟨full, hfull⟩ := budget_column_code_of_counts (by omega : n ≤ 2 * n)
    (by omega : S ≤ 2 * n) (by omega : R ≤ 2 * n)
    ((imperfectColumnCount_le perfect).trans (by omega)) hbudget code
  exact ⟨full, hfull.trans hcode⟩

end TwoPointCorrelations
end MBoundsLowRankColumnCover

section MBoundsMidpointCut
namespace TwoPointCorrelations

open Finset

theorem imperfectColumnCount_eq_card_compl {n : ℕ} (perfect : Finset (Fin n)) :
    imperfectColumnCount perfect = perfectᶜ.card := by
  classical
  let entries := (List.finRange n).filter (fun i => !decide (i ∈ perfect))
  have he : columnPositionEntries perfect =
      (List.finRange n).map (fun i => (i, decide (i ∈ perfect))) := by
    simp [columnPositionEntries, List.finRange, List.map_ofFn, Function.comp_def]
  have hn : entries.Nodup := (List.nodup_finRange n).filter _
  have hs : entries.toFinset = perfectᶜ := by
    ext i
    simp [entries]
  rw [imperfectColumnCount, he, List.filter_map, List.length_map]
  change entries.length = perfectᶜ.card
  rw [← List.toFinset_card_of_nodup hn, hs]

theorem imperfectColumnCount_erase_le {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n) :
    imperfectColumnCount (perfect.erase cut) ≤ imperfectColumnCount perfect + 1 := by
  classical
  rw [imperfectColumnCount_eq_card_compl, imperfectColumnCount_eq_card_compl]
  have hs : (perfect.erase cut)ᶜ ⊆ insert cut perfectᶜ := by
    intro i hi
    by_cases he : i = cut
    · simp [he]
    · have hp : i ∉ perfect := by
        intro hip
        exact (mem_compl.mp hi) (mem_erase.mpr ⟨he, hip⟩)
      exact mem_insert_of_mem (mem_compl.mpr hp)
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem perfect_block_avoids_cut {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (start len : ℕ) (_hend : start + len ≤ n)
    (hperfect : ∀ t ∈ intervalPositions (start, len),
      columnNatPerfect (perfect.erase cut) t = true) :
    start + len ≤ cut.val ∨ cut.val < start := by
  by_contra h
  have hlo : start ≤ cut.val := by omega
  have hhi : cut.val < start + len := by omega
  have hm : cut.val ∈ intervalPositions (start, len) := by
    simp only [intervalPositions, List.mem_map, List.mem_range]
    exact ⟨cut.val - start, by omega, by omega⟩
  have hp := hperfect cut.val hm
  simp [columnNatPerfect_fin] at hp

theorem isChain_slice_of_two_halves {α : Type*} {R : α → α → Prop}
    (w : List α) (cut start len : ℕ)
    (hleft : (w.take cut).IsChain R) (hright : (w.drop cut).IsChain R)
    (hside : start + len ≤ cut ∨ cut ≤ start) :
    ((w.drop start).take len).IsChain R := by
  rcases hside with hl | hr
  · have hs := (hleft.drop start).take len
    simpa only [List.drop_take, List.take_take, Nat.min_eq_left (by omega : len ≤ cut - start)] using hs
  · have hs := (hright.drop (start - cut)).take len
    simpa only [List.drop_drop, Nat.add_sub_cancel' hr] using hs

theorem trace_perfect_block_chain {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (w : List SignedStep)
    (hleft : (w.take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : (w.drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (start len : ℕ) (hend : start + len ≤ n)
    (hperfect : ∀ t ∈ intervalPositions (start, len),
      columnNatPerfect (perfect.erase cut) t = true) :
    (wordSlice w start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hs := perfect_block_avoids_cut perfect cut start len hend hperfect
  have hc := isChain_slice_of_two_halves w cut.val start len hleft hright
    (hs.imp_right Nat.le_of_lt)
  simpa only [wordSlice, Nat.add_sub_cancel_left] using hc

theorem eventually_imperfect_with_cut_bound :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ singletons unlit imperfect : ℕ,
      imperfect ≤ singletons + unlit + 1 →
      (singletons : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (unlit : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (imperfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0 < (23 / 100 : ℝ) by norm_num)).eventually
    (Filter.eventually_ge_atTop 2)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hp] with L hL hp
  intro S U I hI hS hU
  have hone : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : L ^ (1 / 50 : ℝ) * L ^ (23 / 100 : ℝ) = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  have hprod := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith) (1 / 50 : ℝ))
  have hi : (I : ℝ) ≤ (S : ℝ) + U + 1 := by exact_mod_cast hI
  nlinarith

end TwoPointCorrelations
end MBoundsMidpointCut

section MBoundsNumericalColumnCover
namespace TwoPointCorrelations.ColumnWordPattern

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem numerical_column_in_universe (w : ColumnWordPattern α) (hn : 0 < w.length)
    (value : α → ℕ) (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length)
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + wordDisplacement h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hleft : ((w.word value).take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : ((w.word value).drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (w.length : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs
        (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors
        (fun i : perfect.erase cut => w.label i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
          (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)) :
    ∃ code : BudgetColumnCode (2 * w.length) L,
      decodeBudgetColumnPattern (show w.length ≤ 2 * w.length by omega) code =
        fun i j => decide (w.label i.val = w.label j.val) := by
  have hg := w.short_geometry_of_lit hn value hvalue hprime hother hh (perfect.erase cut)
    (fun i hi => hlit i (mem_of_mem_erase hi)) heligible hq hsq hcard
    (fun start len hend _ hp => trace_perfect_block_chain perfect cut (w.word value)
      hleft hright start len hend hp) hsupport hsurvive
  exact low_rank_column_in_budget_universe (fun i : Fin w.length => w.label i.val) hn
    (fun t => (w.coefficient h t : ℝ)) (perfect.erase cut) s r hs L hL hnL hsL hrL hI hno hg

end TwoPointCorrelations.ColumnWordPattern
end MBoundsNumericalColumnCover

end DyadicChowlaOai007
