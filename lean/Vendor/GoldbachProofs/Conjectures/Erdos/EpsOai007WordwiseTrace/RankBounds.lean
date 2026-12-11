import Conjectures.Erdos.EpsOai007WordwiseTrace.ResidueLaws

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksColumnClosedEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ofFn_rev_eq_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_reverse]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

def closedColumnRows {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    Fin (k + k) → ((j : Fin J) → P j) × (Q × Bool) :=
  Fin.append a (fun i => ((b i.rev).1, (b i.rev).2.1, !(b i.rev).2.2))

lemma closedColumnRows_word {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    integerStepWord Q (fun d => ∏ j, (d j).val) (closedColumnRows Q a b) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) (a, b) := by
  unfold integerStepWord closedColumnRows integerClosedWordCode
  rw [List.ofFn_fin_append, List.map_append]
  congr 1
  rw [reverseWord]
  simp only [integerStepWord, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [← ofFn_rev_eq_reverse]
  simp only [SignedStep.flip]

def closedColumnAssignment {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    ColumnPrimeAssignment J (k + k) P :=
  fun j i => (closedColumnRows Q a b i).1 j

def closedColumnPadding {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Q :=
  fun i => (closedColumnRows Q a b i).2.1

def closedColumnForward {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Bool :=
  fun i => (closedColumnRows Q a b i).2.2

theorem closedColumn_encoding_word {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    columnTupleWord (closedColumnAssignment Q a b) (closedColumnForward Q a b)
      (fun i => (closedColumnPadding Q a b i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) (a, b) := by
  rw [← closedColumnRows_word]
  simp only [columnTupleWord, columnTuple, closedColumnAssignment, closedColumnForward,
    closedColumnPadding, integerStepWord, List.map_ofFn, Function.comp_def]

end TwoPointCorrelations
end MWalksColumnClosedEncoding

section MWalksClosedTraceEncoding
namespace TwoPointCorrelations

open Finset

lemma columnTupleWord_reindex {J R S : ℕ} {P : Fin J → Finset ℕ}
    (he : R = S) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    columnTupleWord (fun j i => w j (Fin.cast he.symm i))
      (fun i => forward (Fin.cast he.symm i)) (fun i => padding (Fin.cast he.symm i)) =
      columnTupleWord w forward padding := by
  subst S
  rfl

def closedTraceEncoding {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    (Fin (2 * k) → Bool) × (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
  let castIndex : Fin (2 * k) → Fin (k + k) := Fin.cast (by omega)
  (fun i => closedColumnForward Q p.1 p.2 (castIndex i),
    (fun j i => closedColumnAssignment Q p.1 p.2 j (castIndex i),
      fun i => closedColumnPadding Q p.1 p.2 (castIndex i)))

theorem closedTraceEncoding_word {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    columnTupleWord (closedTraceEncoding Q p).2.1 (closedTraceEncoding Q p).1
      (fun i => ((closedTraceEncoding Q p).2.2 i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) p := by
  dsimp only [closedTraceEncoding]
  exact (columnTupleWord_reindex (show k + k = 2 * k by omega)
    (closedColumnAssignment Q p.1 p.2) (closedColumnForward Q p.1 p.2)
    (fun i => (closedColumnPadding Q p.1 p.2 i).val)).trans
      (closedColumn_encoding_word Q p.1 p.2)

end TwoPointCorrelations
end MWalksClosedTraceEncoding

section MWalksClosedTraceSummation
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def closedTraceFiber {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool) :
    Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
  (F.filter (fun p => (closedTraceEncoding Q p).1 = forward)).image
    (fun p => (closedTraceEncoding Q p).2)

lemma mem_closedTraceFiber {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :
    a ∈ closedTraceFiber Q F forward ↔
      ∃ p ∈ F, (closedTraceEncoding Q p).1 = forward ∧ (closedTraceEncoding Q p).2 = a := by
  simp only [closedTraceFiber, mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hf⟩, ha⟩
    exact ⟨p, hp, hf, ha⟩
  · rintro ⟨p, hp, hf, ha⟩
    exact ⟨p, ⟨hp, hf⟩, ha⟩

lemma closedTraceFiber_word {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ closedTraceFiber Q F forward) :
    ∃ p ∈ F, columnTupleWord a.1 forward (fun i => (a.2 i).val) =
      integerClosedWordCode Q (fun d => ∏ j, (d j).val) p := by
  obtain ⟨p, hp, hf, he⟩ := (mem_closedTraceFiber Q F forward a).mp ha
  refine ⟨p, hp, ?_⟩
  simpa only [hf, he] using closedTraceEncoding_word Q p

end TwoPointCorrelations
end MWalksClosedTraceSummation

section MWalksWitnessCatalogCost
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def witnessCatalogCost (R T n M : ℕ) (VP VQ : ℝ) : ℝ :=
  ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
    (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
      VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}

lemma witnessCatalogCost_nonneg (R T n M : ℕ) (VP VQ : ℝ)
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) : 0 ≤ witnessCatalogCost R T n M VP VQ := by
  unfold witnessCatalogCost
  positivity

theorem witnessCatalogCost_exp_bound (R T n M : ℕ) (L C : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRp : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hTM : T ≤ M + 1) (hnM : n ≤ M + 1) (hn : (n : ℝ) ≤ 4 * L)
    (hM : (M : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (VP VQ : ℝ) (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPup : VP ≤ L ^ (2 : ℕ)) (hQup : VQ ≤ L ^ (2 : ℕ)) :
    witnessCatalogCost R T n M VP VQ ≤
      Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) := by
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hmeta (t : Fin (T + 1)) (c : CrudeWordCode R t.val R) :
      (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) ≤
        Real.exp (63 * L * (Real.log L) ^ 2) := by
    apply card_witnessSystemData_scale n M c.tupleClasses L hL hlog _ hnM hn hM
    have hc := c.class_count_le_slots
    omega
  calc
    _ ≤ ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        Real.exp (63 * L * (Real.log L) ^ 2) * (L ^ (2 : ℕ)) ^ T := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro c _
      have hmass := (c.class_mass_le hP hQ hPup hQup hU).trans
        (pow_le_pow_right₀ hU (show t.val ≤ T by omega))
      calc
        _ = (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
            (VP ^ Fintype.card c.tupleClasses *
              VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := by ring
        _ ≤ _ := mul_le_mul (hmeta t c) hmass (by positivity) (by positivity)
    _ = Real.exp (63 * L * (Real.log L) ^ 2) *
        ((∑ t : Fin (T + 1), (Fintype.card (CrudeWordCode R t.val R) : ℝ)) *
          (L ^ (2 : ℕ)) ^ T) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ Real.exp (63 * L * (Real.log L) ^ 2) *
        Real.exp ((3 + 7 * C) * R * (Real.log L) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert crude_numerical_cost_exp_bound R T 2 L C (L ^ (2 : ℕ)) hR
        (zero_lt_one.trans_le hL) hlog hslots hT hRp hU le_rfl using 1
      congr 1
      ring
    _ = _ := (Real.exp_add _ _).symm

end TwoPointCorrelations
end MWalksWitnessCatalogCost

section MBoundsEncodedWitnessDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_encoded_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M mainLength h s J H B : ℕ)
      (start len : Fin n → ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      W * (∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  let A := 63 + Cw + 4 * (3 + 7 * C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_singleton_progression_factor, eventually_singleton_total A hA]
      with L hL hlog hfactor hdecay
  intro R T n K M mainLength h s J H B start len P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  have hLp : 0 < L := by linarith
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  have hraw := encoded_witness_sum_le R T n K M mainLength h s J start len P Q supply
    hRM hsize hP hV H B hHN hB hlo hhi (hfactor B H hB hBexp hH).2
  have hcost : W * witnessCatalogCost R T n M (primeHarmonicMass P) (primeHarmonicMass Q) ≤
      Real.exp (A * L * (Real.log L) ^ 2) := by
    have hb := witnessCatalogCost_exp_bound R T n M L C hR (by linarith) hlog
      hslots hT hRp hTM hnM hn hM (primeHarmonicMass P) (primeHarmonicMass Q)
      (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity) hPup hQup
    have hr := mul_le_mul_of_nonneg_right hRL
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    calc
      _ ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) :=
        mul_le_mul hWup hb (witnessCatalogCost_nonneg _ _ _ _ _ _
          (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))
          (Real.exp_pos _).le
      _ = Real.exp (Cw * L * (Real.log L) ^ 2 +
          (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2)) :=
        (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [A]; nlinarith)
  have hlogB : Real.log (B : ℝ) ≤ L := by
    have hb := Real.log_le_log (show (0 : ℝ) < B by exact_mod_cast (by omega : 0 < B)) hBexp
    simpa only [Real.log_exp] using hb
  have hnum : 2 + Real.log B ≤ Real.exp (A * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    calc
      _ ≤ L ^ (2 : ℕ) := by nlinarith
      _ = Real.exp (2 * Real.log L) := he.symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA2 (by linarith))
  apply hdecay K B H (W * witnessCatalogCost R T n M (primeHarmonicMass P) (primeHarmonicMass Q))
    _ hKlo hKhi hH hnum (mul_nonneg hW (witnessCatalogCost_nonneg _ _ _ _ _ _
      (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))) hcost
  have hb := mul_le_mul_of_nonneg_left hraw hW
  simpa only [witnessCatalogCost, mul_assoc] using hb

end TwoPointCorrelations
end MBoundsEncodedWitnessDecay

section MWalksWitnessRelabel
namespace TwoPointCorrelations

open scoped Classical

theorem NumericalWitnessEvent.relabel {n : ℕ} {ι κ : Type*}
    {main : List SignedStep} {word : Fin n → List SignedStep}
    {p : ι → ℕ} {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (he : NumericalWitnessEvent main word p h s J supply)
    (q : κ → ℕ) (hq : Function.Injective q) (hprime : ∀ j, (q j).Prime)
    (hcover : ∀ i r, r ∈ wordPrimeSupport (word i) → ∃ j, q j = r) :
    NumericalWitnessEvent main word q h s J supply := by
  obtain ⟨mark, attachment, position, horder, hbound, _hp, _hprime,
    hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, origin, hpositive⟩ := he
  have hex (i : Fin n) : ∃ j, q j = p (mark i) := hcover i _ (hmark i)
  choose mark' hmark' using hex
  refine ⟨mark', attachment, position, horder, hbound, hq, hprime,
    hminimal, hsq, hcard, hsupport, ?_, ?_, ?_, origin, hpositive⟩
  · intro i
    rw [hmark' i]
    exact hmark i
  · intro i j hji
    rw [hmark' i]
    exact hprivate i j hji
  · intro i v hv
    rw [hmark' i] at hv
    exact hmain i v hv

end TwoPointCorrelations
end MWalksWitnessRelabel

section MBoundsNumericalWitnessEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma LabeledPrimeWord.realizes_support_covered {ι : Type*} [DecidableEq ι]
    (w : LabeledPrimeWord ι) (value : ι → ℕ) (hw : w.Realizes value)
    (hprime : ∀ i, (value i).Prime) (r : ℕ) (hr : r ∈ wordPrimeSupport w.word) :
    ∃ i, value i = r := by
  obtain ⟨t, ht, hr⟩ := (mem_wordPrimeSupport r w.word).mp hr
  obtain ⟨k, hk⟩ := List.get_of_mem ht
  have hpr := (Nat.mem_primeFactors.mp hr).1
  have hdvd := (Nat.mem_primeFactors.mp hr).2.1
  have htup : (∏ i ∈ w.labels k, value i) = t.tuple := (hw k).trans (congrArg SignedStep.tuple hk)
  rw [← htup] at hdvd
  obtain ⟨i, _, hi⟩ := (hpr.prime.dvd_finsetProd_iff value).mp hdvd
  exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hpr (hprime i)).mp hi).symm⟩

lemma wordPrimeSupport_mono {v w : List SignedStep}
    (hvw : ∀ t ∈ v, t ∈ w) : wordPrimeSupport v ⊆ wordPrimeSupport w := by
  intro p hp
  obtain ⟨t, ht, hpt⟩ := (mem_wordPrimeSupport p v).mp hp
  exact (mem_wordPrimeSupport p w).mpr ⟨t, hvw t ht, hpt⟩

lemma PrimeWordEncoding.tuple_support_covered {R T : ℕ} {P Q : Finset ℕ}
    (e : PrimeWordEncoding R T P Q) (hc : e.2.1.KindConsistent)
    (hi : e.2.1.RowInjective) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ) (hr : r ∈ wordPrimeSupport e.decode) :
    ∃ z, (e.2.2.1 z).val = r := by
  let a := fun z => (e.2.2.1 z).val
  let b := fun z => (e.2.2.2 z).val
  have he := e.2.1.labeledWord_resample hc hi a b
  apply ((e.2.1.labeledWord b).resample a).realizes_support_covered a
    ((e.2.1.labeledWord b).resample_realizes a) (fun z => hP _ (e.2.2.1 z).property) r
  rw [he]
  exact hr

theorem PrimeWordEncoding.covers_witnesses {R T n : ℕ} {P Q : Finset ℕ}
    (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hprime : ∀ p ∈ P, p.Prime)
    (mainLength : ℕ) (start len : Fin n → ℕ) (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    {ι : Type*} (p : ι → ℕ)
    (hnum : NumericalWitnessEvent ((List.ofFn w).take mainLength)
      (fun i => ((List.ofFn w).drop (start i)).take (len i)) p h s J supply) :
    ∃ e : PrimeWordEncoding R T P Q, e.Witnesses n mainLength start len h s J supply ∧
      e.decode = List.ofFn w ∧
      e.weight = ∏ q ∈ wordDivisorPrimeSupport (List.ofFn w), (q : ℝ)⁻¹ := by
  obtain ⟨e, he, hc, hi, hinj, hweight⟩ := covers w hT ht hq hP hQ hd
  have hnum' : NumericalWitnessEvent (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i)) p h s J supply := by
    simpa only [he] using hnum
  have hcover (i : Fin n) (r : ℕ)
      (hr : r ∈ wordPrimeSupport ((e.decode.drop (start i)).take (len i))) :
      ∃ z, (e.2.2.1 z).val = r := by
    apply e.tuple_support_covered hc hi hprime r
    apply wordPrimeSupport_mono (fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)) hr
  exact ⟨e, ⟨hc, hi, hnum'.relabel _ hinj (fun z => hprime _ (e.2.2.1 z).property) hcover⟩,
    he, hweight⟩

end TwoPointCorrelations
end MBoundsNumericalWitnessEncoding

section MWalksWitnessSegmentation
namespace TwoPointCorrelations

open Finset

abbrev WitnessSegmentation (n R : ℕ) :=
  Fin (R + 1) × (Fin n → Fin (R + 1)) × (Fin n → Fin (R + 1))

lemma card_witnessSegmentation (n R : ℕ) :
    Fintype.card (WitnessSegmentation n R) = (R + 1) ^ (2 * n + 1) := by
  simp only [WitnessSegmentation, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [show 2 * n + 1 = n + n + 1 by omega, pow_add, pow_add]
  ring

lemma witnessSegmentation_cost (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessSegmentation n R) : ℝ) ≤
      Real.exp (18 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = ((R : ℝ) + 1) ^ (2 * n + 1) := by
      rw [card_witnessSegmentation]
      push_cast
      rfl
    _ ≤ (L ^ (2 : ℕ)) ^ (2 * n + 1) :=
      pow_le_pow_left₀ (by positivity) hR _
    _ = Real.exp (((2 * n + 1 : ℕ) : ℝ) * (2 * Real.log L)) := by
      rw [Real.exp_nat_mul, he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hcoef : 4 * (n : ℝ) + 2 ≤ 18 * L := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Real.log L by linarith)
      have hm' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 18 * L by positivity)
      nlinarith

lemma sum_le_of_card_mul_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (B : ℝ) (hf : ∀ i, (Fintype.card ι : ℝ) * f i ≤ B) :
    ∑ i, f i ≤ B := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    (Fintype.card ι : ℝ) * (∑ i, f i) = ∑ i, (Fintype.card ι : ℝ) * f i :=
      mul_sum _ _ _
    _ ≤ ∑ _i : ι, B := sum_le_sum (fun i _ => hf i)
    _ = (Fintype.card ι : ℝ) * B := by simp

end TwoPointCorrelations
end MWalksWitnessSegmentation

section MBoundsRecordedWitnessSegments
namespace TwoPointCorrelations

open scoped Classical

def recordedWitnessWord {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten

theorem recorded_witness_segments {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    ∃ d : WitnessSegmentation n (recordedWitnessWord main word).length,
      (recordedWitnessWord main word).take d.1.val = main ∧
      ∀ i, ((recordedWitnessWord main word).drop (d.2.1 i).val).take (d.2.2 i).val = word i := by
  let v := recordedWitnessWord main word
  have hmain : main.length ≤ v.length := by simp [v, recordedWitnessWord]
  have hseg (i : Fin n) : ∃ start len : Fin (v.length + 1),
      (v.drop start.val).take len.val = word i := by
    obtain ⟨before, after, he⟩ := List.mem_iff_append.mp
      (List.mem_ofFn.mpr ⟨i, rfl⟩ : word i ∈ List.ofFn word)
    let preword := main ++ before.flatten
    have hv : v = preword ++ (word i ++ after.flatten) := by
      simp only [v, recordedWitnessWord, he, List.flatten_append, List.flatten_cons,
        preword, List.append_assoc]
    have hs : preword.length ≤ v.length := by rw [hv]; simp
    have hl : (word i).length ≤ v.length := by rw [hv]; simp; omega
    refine ⟨⟨preword.length, by omega⟩, ⟨(word i).length, by omega⟩, ?_⟩
    change (v.drop preword.length).take (word i).length = word i
    rw [hv, List.drop_left, List.take_left]
  choose start len hsegments using hseg
  refine ⟨(⟨main.length, Nat.lt_succ_of_le hmain⟩, start, len), ?_, hsegments⟩
  exact List.take_left

end TwoPointCorrelations
end MBoundsRecordedWitnessSegments

section MWalksAttachedWitnessCatalog
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

abbrev WitnessRecord (n R : ℕ) :=
  WitnessSegmentation n R × (Fin n → Fin (R + 1))

lemma witnessAttachment_cost (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin n → Fin (R + 1)) : ℝ) ≤
      Real.exp (8 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = ((R : ℝ) + 1) ^ n := by simp
    _ ≤ (L ^ (2 : ℕ)) ^ n := pow_le_pow_left₀ (by positivity) hR n
    _ = Real.exp ((n : ℝ) * (2 * Real.log L)) := by rw [Real.exp_nat_mul, he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * Real.log L by positivity)
      have hm' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * L by positivity)
      nlinarith

lemma witnessRecord_cost (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessRecord n R) : ℝ) ≤
      Real.exp (26 * L * (Real.log L) ^ 2) := by
  change (Fintype.card (WitnessSegmentation n R × (Fin n → Fin (R + 1))) : ℝ) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ Real.exp (18 * L * (Real.log L) ^ 2) *
        Real.exp (8 * L * (Real.log L) ^ 2) :=
      mul_le_mul (witnessSegmentation_cost n R L hL hlog hn hR)
        (witnessAttachment_cost n R L hL hlog hn hR) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem recorded_witness_record {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (attachment : Fin n → ℕ)
    (hattachment : ∀ i, attachment i ≤ main.length) :
    ∃ d : WitnessRecord n (recordedWitnessWord main word).length,
      (recordedWitnessWord main word).take d.1.1.val = main ∧
      (∀ i, ((recordedWitnessWord main word).drop (d.1.2.1 i).val).take
        (d.1.2.2 i).val = word i) ∧ ∀ i, (d.2 i).val = attachment i := by
  obtain ⟨d, hd, hw⟩ := recorded_witness_segments main word
  have hmain : main.length ≤ (recordedWitnessWord main word).length := by
    simp [recordedWitnessWord]
  exact ⟨(d, fun i => ⟨attachment i, Nat.lt_succ_of_le ((hattachment i).trans hmain)⟩),
    hd, hw, fun _ => rfl⟩

theorem eventually_attached_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M h s J H B : ℕ)
      (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ d : WitnessRecord n R, W * (∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0)) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_encoded_witness_decay C (Cw + 26) hC (by positivity)]
      with L hL hlog hdecay
  intro R T n K M h s J H B P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (WitnessRecord n R) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 26) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (26 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (witnessRecord_cost n R L hL hlog hn hRp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply sum_le_of_card_mul_le
  intro d
  have hb := hdecay R T n K M d.1.1.val h s J H B
    (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val) P Q supply W'
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
  dsimp only [W'] at hb
  rw [mul_assoc, mul_left_comm W (Fintype.card (WitnessRecord n R) : ℝ)] at hb
  exact hb

end TwoPointCorrelations
end MWalksAttachedWitnessCatalog

section MBoundsActualWitnessRecord
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem actual_witness_has_encoded_record {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℕ) (hatt : ∀ i, attachment i ≤ main.length)
    (P Q : Finset ℕ) (T h s J : ℕ) (supply : ℕ → ℕ → Prop) (p : ι → ℕ)
    (hnum : NumericalWitnessEvent main word p h s J supply)
    (hT : Fintype.card (ActualPrimeSlot (recordedWitnessWord main word).get) ≤ T)
    (ht : ∀ t ∈ recordedWitnessWord main word, Squarefree t.tuple)
    (hq : ∀ t ∈ recordedWitnessWord main word, Squarefree t.padding)
    (hP : ∀ t ∈ recordedWitnessWord main word, t.tuple.primeFactors ⊆ P)
    (hQ : ∀ t ∈ recordedWitnessWord main word, t.padding.primeFactors ⊆ Q)
    (hd : ∀ t ∈ recordedWitnessWord main word, ∀ u ∈ recordedWitnessWord main word,
      Disjoint t.tuple.primeFactors u.padding.primeFactors)
    (hprime : ∀ p ∈ P, p.Prime) :
    ∃ d : WitnessRecord n (recordedWitnessWord main word).length,
      ∃ e : PrimeWordEncoding (recordedWitnessWord main word).length T P Q,
        e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply ∧
        e.decode = recordedWitnessWord main word ∧
        e.decode.take d.1.1.val = main ∧
        (∀ i, (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val = word i) ∧
        (∀ i, (d.2 i).val = attachment i) ∧
        e.weight = ∏ q ∈ wordDivisorPrimeSupport e.decode, (q : ℝ)⁻¹ := by
  let v := recordedWitnessWord main word
  obtain ⟨d, hdmain, hdword, hdatt⟩ := recorded_witness_record main word attachment hatt
  have hnum' : NumericalWitnessEvent ((List.ofFn v.get).take d.1.1.val)
      (fun i => ((List.ofFn v.get).drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
      p h s J supply := by
    simpa only [List.ofFn_get, v, hdmain, hdword] using hnum
  obtain ⟨e, he, hdecode, hweight⟩ := PrimeWordEncoding.covers_witnesses v.get hT
    (fun i => ht _ (List.get_mem v i)) (fun i => hq _ (List.get_mem v i))
    (fun i => hP _ (List.get_mem v i)) (fun i => hQ _ (List.get_mem v i))
    (fun i j => hd _ (List.get_mem v i) _ (List.get_mem v j)) hprime
    d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
    h s J supply p hnum'
  rw [List.ofFn_get] at hdecode hweight
  refine ⟨d, e, he, hdecode, ?_, ?_, hdatt, ?_⟩
  · simpa only [hdecode] using hdmain
  · intro i
    simpa only [hdecode] using hdword i
  · simpa only [hdecode] using hweight

end TwoPointCorrelations
end MBoundsActualWitnessRecord

section MBoundsBoundedWitnessDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma PrimeWordEncoding.Witnesses.length_pos {R T n mainLength h s J : ℕ}
    {P Q : Finset ℕ} {start len : Fin n → ℕ} {supply : ℕ → ℕ → Prop}
    {e : PrimeWordEncoding R T P Q}
    (he : e.Witnesses n mainLength start len h s J supply) (hn : 0 < n) : 0 < R := by
  obtain ⟨_, _, _, _, _, _, _, hminimal, _⟩ := he.2.2
  have hl := (hminimal ⟨0, hn⟩).1.1
  have ht := List.length_take_le' (len ⟨0, hn⟩) (e.decode.drop (start ⟨0, hn⟩))
  have hd : (e.decode.drop (start ⟨0, hn⟩)).length ≤ e.decode.length := by
    rw [List.length_drop]
    exact Nat.sub_le _ _
  have heLen : e.decode.length = R := e.2.1.numericalWord_length _
  have hR : 3 ≤ R := hl.trans (ht.trans (hd.trans_eq heLen))
  omega

lemma witnessLengthRecord_cost (D : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hD : (D : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin (D + 1)) : ℝ) ≤ Real.exp (2 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = (D : ℝ) + 1 := by simp
    _ ≤ L ^ (2 : ℕ) := hD
    _ = Real.exp (2 * Real.log L) := he.symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log L))
      nlinarith

theorem eventually_bounded_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (D n K M h s J H B : ℕ) (slots : ℕ → ℕ)
      (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      (D : ℝ) ≤ 4 * L → D ≤ M →
      (∀ R ≤ D, (slots R : ℝ) ≤ C * R * Real.log L) →
      (∀ R ≤ D, (slots R : ℝ) + 1 ≤ L ^ (2 : ℕ)) →
      (D : ℝ) + 1 ≤ L ^ (2 : ℕ) → (∀ R ≤ D, slots R ≤ M + 1) →
      0 < n → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        W * (∑ e : PrimeWordEncoding R.val (slots R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0)) ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_attached_witness_decay C (Cw + 2) hC (by positivity)]
      with L hL hlog hdecay
  intro D n K M h s J H B slots P Q supply W
    hD hDM hslots hslotpoly hDp hslotM hn hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (Fin (D + 1)) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 2) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (witnessLengthRecord_cost D L hL hlog hDp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply sum_le_of_card_mul_le
  intro r
  have hrD : r.val ≤ D := by omega
  by_cases hr : 0 < r.val
  · have hrL : (r.val : ℝ) ≤ 4 * L :=
      (by exact_mod_cast hrD : (r.val : ℝ) ≤ D).trans hD
    have hrp : (r.val : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
      have hh : (r.val : ℝ) ≤ D := by exact_mod_cast hrD
      linarith
    have hb := hdecay r.val (slots r.val) n K M h s J H B P Q supply W'
      hr hrL (hrD.trans hDM) (hslots _ hrD) (hslotpoly _ hrD) hrp
      (hslotM _ hrD) hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
      hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
    calc
      _ = ∑ d : WitnessRecord n r.val, W' *
          (∑ e : PrimeWordEncoding r.val (slots r.val) P Q,
            if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
                (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        dsimp only [W']
        ring
      _ ≤ _ := hb
  · have he (d : WitnessRecord n r.val) (e : PrimeWordEncoding r.val (slots r.val) P Q) :
        ¬e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
          (fun i => (d.1.2.2 i).val) h s J supply := fun he => hr (he.length_pos hn)
    simp only [he, ite_false, sum_const_zero, mul_zero]
    exact (Real.exp_pos _).le

end TwoPointCorrelations
end MBoundsBoundedWitnessDecay

section MWalksWitnessProbabilityWeight
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma wordDivisorPrimeSupport_append (v w : List SignedStep) :
    wordDivisorPrimeSupport (v ++ w) =
      wordDivisorPrimeSupport v ∪ wordDivisorPrimeSupport w := by
  simp only [wordDivisorPrimeSupport, List.toFinset_append, union_biUnion]

lemma recordedWitnessWord_support {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    wordDivisorPrimeSupport (recordedWitnessWord main word) =
      wordDivisorPrimeSupport main ∪ univ.biUnion (fun j => wordDivisorPrimeSupport (word j)) := by
  rw [recordedWitnessWord, wordDivisorPrimeSupport_append]
  congr 1
  ext p
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset,
    List.mem_flatten, List.mem_ofFn, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ⟨i, rfl⟩, ha⟩, hp⟩
    exact ⟨i, a, ha, hp⟩
  · rintro ⟨i, a, ha, hp⟩
    exact ⟨a, ⟨word i, ⟨i, rfl⟩, ha⟩, hp⟩

lemma coordinate_reciprocal_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hinj : Function.Injective p) (Q : Finset ℕ)
    (hcover : ∀ q ∈ Q, ∃ i, p i = q) :
    (∏ i ∈ univ.filter (fun i => p i ∈ Q), (p i : ℝ)⁻¹) =
      ∏ q ∈ Q, (q : ℝ)⁻¹ := by
  have he : (univ.filter (fun i => p i ∈ Q)).image p = Q := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  conv_rhs => rw [← he, prod_image (fun i _ j _ hij => hinj hij)]

end TwoPointCorrelations
end MWalksWitnessProbabilityWeight

section MBoundsEncodedWitnessProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

def WitnessRecord.Realizes {R T n : ℕ} {P Q : Finset ℕ}
    (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q) (main : List SignedStep) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = recordedWitnessWord main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ wordDivisorPrimeSupport e.decode, (q : ℝ)⁻¹

end TwoPointCorrelations
end MBoundsEncodedWitnessProbability

section MBoundsPaddingWitnessProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

def RetainedMainTests {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i))

theorem retainedMainTests_congr {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    RetainedMainTests p S h B main x ↔ RetainedMainTests p S h B main y := by
  constructor
  · intro hx i hi k hk
    rw [← hxy i hi]
    exact hx i hi k hk
  · intro hy i hi k hk
    rw [hxy i hi]
    exact hy i hi k hk

theorem tuple_weight_mul_padding_hybrid_probability_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word), ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (fun x => RetainedMainTests p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B y) ≤
      ∏ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word), (q : ℝ)⁻¹ := by
  let words : Fin (n + 1) → List SignedStep := Fin.cases main word
  let atts : Fin (n + 1) → ℤ := Fin.cases 0 attachment
  have hmono :
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (fun x => RetainedMainTests p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B y) ≤
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (RetainedWitnessTests p S h B words atts) := by
    apply FiniteLaw.probability_mono_of_imp
    rintro x ⟨hm, y, hy, hw⟩ i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [words, atts, Fin.cases_zero, zero_add] using hm i hi
    · intro k hk
      rw [← hy i hi]
      exact hw j k i hk
  have hb := hmono.trans (retained_witness_probability_le (n + 1) B h p hp hpB S words atts)
  apply (mul_le_mul_of_nonneg_left hb (prod_nonneg (fun _ _ => by positivity))).trans_eq
  rw [main_witness_reciprocal_product]
  have hw (q : ℕ) : (∃ j, q ∈ wordDivisorPrimeSupport (words j)) ↔
      q ∈ wordDivisorPrimeSupport (recordedWitnessWord main word) := by
    rw [recordedWitnessWord_support, mem_union, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun hj => Or.inl hj
      · exact fun hj => Or.inr ⟨i, mem_univ _, hj⟩
    · rintro (hm | ⟨j, _, hj⟩)
      · exact ⟨0, hm⟩
      · exact ⟨j.succ, hj⟩
  have he : S ∪ univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (words j)) =
      univ.filter (fun i => p i ∈ wordDivisorPrimeSupport (recordedWitnessWord main word)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro (hi | hi)
      · rw [recordedWitnessWord_support]
        exact mem_union_left _ (hS i hi)
      · exact hi
    · intro hi
      exact Or.inr hi
  rw [he]
  exact coordinate_reciprocal_product p hinj _ hcover

end TwoPointCorrelations
end MBoundsPaddingWitnessProbability

section MBoundsEncodedPaddingWitness
namespace TwoPointCorrelations

open Finset
open scoped Classical

def EncodedPaddingWitnessEvent {R T n : ℕ} {P Q : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ RetainedMainTests p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, AttachedResiduePositiveWord p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (wordDisplacement h (main.take (d.2 j).val)) B y

lemma EncodedPaddingWitnessEvent.congr {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : WitnessRecord n R)
    (e : PrimeWordEncoding R T P Q) (main : List SignedStep) (p : ι → ℕ)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    EncodedPaddingWitnessEvent S d e main p B h s J supply x ↔
      EncodedPaddingWitnessEvent S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (retainedMainTests_congr p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (retainedMainTests_congr p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm

theorem encoded_padding_witness_probability_le {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport e.decode, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (EncodedPaddingWitnessEvent S d e main p B h s J supply) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  have hnonneg : 0 ≤ ∏ i ∈ S, (p i : ℝ)⁻¹ := by positivity
  by_cases hw : e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
      (fun i => (d.1.2.2 i).val) h s J supply
  · rw [ite_eq_left hw]
    by_cases hr : d.Realizes e main
    · have hc : ∀ q ∈ wordDivisorPrimeSupport (recordedWitnessWord main
          (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)),
          ∃ i, p i = q := by
        simpa only [← hr.2.1] using hcover
      have hb := tuple_weight_mul_padding_hybrid_probability_le n B h p hinj hp hpB S main
        (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
        (fun i => wordDisplacement h (main.take (d.2 i).val)) hS hc
      have hmono := μ.probability_mono_of_imp
        (fun x (he : EncodedPaddingWitnessEvent S d e main p B h s J supply x) => he.2.2)
      apply (mul_le_mul_of_nonneg_left hmono hnonneg).trans
      simpa only [← hr.2.1, ← hr.2.2] using hb
    · have he : ∀ x, ¬EncodedPaddingWitnessEvent S d e main p B h s J supply x :=
        fun _ hx => hr hx.2.1
      simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
        sum_const_zero]
      exact e.weight_nonneg
  · rw [ite_eq_right hw]
    have he : ∀ x, ¬EncodedPaddingWitnessEvent S d e main p B h s J supply x :=
      fun _ hx => hw hx.1
    simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
      sum_const_zero, le_refl]

end TwoPointCorrelations
end MBoundsEncodedPaddingWitness

section MBoundsEncodedPaddingUnion
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem sum_main_encoded_padding_probability_le {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : WitnessRecord n R) (e : PrimeWordEncoding R T P Q)
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport e.decode, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply)) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  let g (main : List SignedStep) :=
    (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      μ.probability (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply)
  have hzero (main : List SignedStep) (hne : main ≠ e.decode.take d.1.1.val) : g main = 0 := by
    have hfalse : ∀ x, ¬EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x := by
      intro x hx
      exact hne hx.2.1.1.symm
    simp only [g, FiniteLaw.probability, FiniteLaw.average, hfalse, ite_false,
      mul_zero, sum_const_zero]
  change ∑ main ∈ F, g main ≤ _
  by_cases hm : e.decode.take d.1.1.val ∈ F
  · rw [sum_eq_single_of_mem (e.decode.take d.1.1.val) hm (fun main _ hne => hzero main hne)]
    exact encoded_padding_witness_probability_le (S _) d e _ p hinj B h s J supply hp hpB (hS _ hm) hcover
  · rw [sum_eq_zero (fun main hmain => hzero main (fun he => hm (he ▸ hmain)))]
    split_ifs
    · exact e.weight_nonneg
    · exact le_refl 0

theorem main_sum_padding_witness_union_probability_le {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (fun x => ∃ d : WitnessRecord n R, ∃ e : PrimeWordEncoding R T P Q,
          EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x)) ≤
      ∑ d : WitnessRecord n R, ∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ d : WitnessRecord n R, ∑ e : PrimeWordEncoding R T P Q,
        (∏ i ∈ S main, (p i : ℝ)⁻¹) *
          μ.probability (EncodedPaddingWitnessEvent (S main) d e main p B h s J supply) := by
      apply sum_le_sum
      intro main _
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
      apply (μ.probability_exists_le _).trans
      exact sum_le_sum (fun d _ => μ.probability_exists_le _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      exact sum_main_encoded_padding_probability_le d e F S p hinj B h s J supply hp hpB
        (fun q hq => hcover q (e.divisor_support_subset hP hQ hq)) hS

end TwoPointCorrelations
end MBoundsEncodedPaddingUnion

section MBoundsBoundedPaddingUnion
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem main_sum_bounded_padding_union_probability_le {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (fun x => ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
          ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
            EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x)) ≤
      ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : PrimeWordEncoding R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ R : Fin (D + 1),
        (∏ i ∈ S main, (p i : ℝ)⁻¹) * μ.probability
          (fun x => ∃ d : WitnessRecord n R.val, ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
            EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x) := by
      apply sum_le_sum
      intro main _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (μ.probability_exists_le _)
        (prod_nonneg (fun _ _ => by positivity))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro R _
      exact main_sum_padding_witness_union_probability_le F S p hinj B h s J supply hp hpB hP hQ hcover hS

theorem weighted_supported_padding_averages_le_catalog {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ wordDivisorPrimeSupport main)
    (f : List SignedStep → (ι → Fin B) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ main ∈ F, ∀ x, |f main x| ≤ C)
    (hsupport : ∀ main ∈ F, ∀ x, f main x ≠ 0 →
      ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
        ∃ e : PrimeWordEncoding R.val (T R.val) P Q,
          EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => |f main x|)) ≤
      C * ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : PrimeWordEncoding R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  let E (main : List SignedStep) (x : ι → Fin B) :=
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (T R.val) P Q, EncodedPaddingWitnessEvent (S main) d e main p B h s J supply x
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
        (C * μ.probability (E main)) := by
      apply sum_le_sum
      intro main hm
      exact mul_le_mul_of_nonneg_left
        (μ.average_abs_le_support (f main) (E main) C (hf main hm) (hsupport main hm))
        (prod_nonneg (fun _ _ => by positivity))
    _ = C * ∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
        μ.probability (E main) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro main _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (main_sum_bounded_padding_union_probability_le T F S p hinj B h s J supply hp hpB hP hQ hcover hS) hC

end TwoPointCorrelations
end MBoundsBoundedPaddingUnion

section MBoundsForcedSingletonDifference
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem selectedMixedDifference_invariant_factor {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S M : Finset ι) (hSM : S ⊆ M) (a x : ι → A)
    (R F : (ι → A) → ℝ)
    (hR : ∀ y z, (∀ i, i ∉ M → y i = z i) → R y = R z) :
    selectedMixedDifference S a (fun y => R y * F y) x =
      R x * selectedMixedDifference S a F x := by
  have hsame (z : S → A) :
      R (joinCoordinates S z (fun i : {i // i ∉ S} => x i)) = R x := by
    apply hR
    intro i hi
    have hiS : i ∉ S := fun his => hi (hSM his)
    simp only [joinCoordinates, hiS, dite_false]
  unfold selectedMixedDifference
  simp_rw [hsame]
  exact mixedDifference_const_mul _ _ _ _

theorem selectedMixedDifference_force_disjoint {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (S T : Finset ι) (hST : Disjoint S T)
    (a b x : ι → A) (F : (ι → A) → ℝ) :
    selectedMixedDifference S a (fun y => F (forceCoordinates T b y)) x =
      selectedMixedDifference S a F (forceCoordinates T b x) := by
  have hcomm (z : S → A) :
      forceCoordinates T b (joinCoordinates S z (fun i : {i // i ∉ S} => x i)) =
        joinCoordinates S z (fun i : {i // i ∉ S} => forceCoordinates T b x i) := by
    funext i
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun hiT => disjoint_left.mp hST hiS hiT
      simp only [forceCoordinates_apply, hiT, ite_false, joinCoordinates, hiS, dite_true]
    · simp only [joinCoordinates, hiS, dite_false, forceCoordinates_apply]
  have hx : (fun i : S => forceCoordinates T b x i) = (fun i : S => x i) := by
    funext i
    have hiT : i.val ∉ T := fun hiT => disjoint_left.mp hST i.property hiT
    simp only [forceCoordinates_apply, hiT, ite_false]
  unfold selectedMixedDifference
  simp_rw [hcomm]
  rw [hx]

lemma witnessAvoidance_abs_le_one {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) : |witnessAvoidance I x| ≤ 1 := by
  unfold witnessAvoidance
  rw [abs_prod]
  calc
    _ ≤ ∏ _w : W, (1 : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro w _
      cases hi : I w x <;> norm_num [hi]
    _ = _ := prod_const_one

end TwoPointCorrelations
end MBoundsForcedSingletonDifference

section MBoundsMainPaddingTests
namespace TwoPointCorrelations

open Finset
open scoped Classical

def MainPaddingTests {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i))

theorem mainPaddingTests_retained {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : MainPaddingTests p h B main x) : RetainedMainTests p S h B main x := by
  intro i hi k hk
  rw [Nat.primeFactors_mul (hpad _ (List.get_mem main k))
    (htuple _ (List.get_mem main k)), mem_union] at hk
  rcases hk with hk | hk
  · exact hx k i hk
  · exact (hi (hcover k i hk)).elim

theorem mainPaddingTests_congr {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    MainPaddingTests p h B main x ↔ MainPaddingTests p h B main y := by
  constructor
  · intro hx k i hi
    rw [← hxy i (hsep k i hi)]
    exact hx k i hi
  · intro hy k i hi
    rw [hxy i (hsep k i hi)]
    exact hy k i hi

noncomputable def paddingWeightedFunction {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (x : ι → Fin B) : ℝ :=
  if MainPaddingTests p h B main x then R x else 0

lemma paddingWeightedFunction_nonneg {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ)
    (hR : ∀ x, 0 ≤ R x) (x : ι → Fin B) :
    0 ≤ paddingWeightedFunction p h B main R x := by
  unfold paddingWeightedFunction
  split_ifs
  · exact hR x
  · exact le_rfl

lemma paddingWeightedFunction_le {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hR : ∀ x, R x ≤ C) (x : ι → Fin B) :
    paddingWeightedFunction p h B main R x ≤ C := by
  unfold paddingWeightedFunction
  split_ifs
  · exact hR x
  · exact hC

theorem paddingWeightedFunction_retained {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : paddingWeightedFunction p h B main R x ≠ 0) :
    RetainedMainTests p S h B main x := by
  apply mainPaddingTests_retained p S h B main x hpad htuple hcover
  by_contra hn
  exact hx (ite_eq_right hn)

theorem paddingWeightedFunction_invariant {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (hR : ∀ x y, (∀ i, i ∉ S → x i = y i) → R x = R y)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    paddingWeightedFunction p h B main R x = paddingWeightedFunction p h B main R y := by
  unfold paddingWeightedFunction
  rw [mainPaddingTests_congr p S h B main hsep x y hxy, hR x y hxy]

end TwoPointCorrelations
end MBoundsMainPaddingTests

section MBoundsWeightedCenteredWord
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniform_weighted_centered_word_majorant {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        if LitConsistent (nonsingletonSlots label \ U) label target then
          designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
            (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
              (fun x => R x * |selectedMixedDifference (singletonLabels label)
                (singletonTarget label target base)
                (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
                  (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|)
        else 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hforce (U : Finset τ) (x : ι → Fin B) :
      R (forceCoordinates ((nonsingletonSlots label \ U).image label)
        (litForcedTarget (nonsingletonSlots label \ U) label target base) x) = R x := by
    apply hRdep
    intro i hi
    have hiT : i ∉ (nonsingletonSlots label \ U).image label := by
      intro hit
      obtain ⟨t, _, ht⟩ := mem_image.mp hit
      exact hi (mem_image.mpr ⟨t, mem_univ _, ht⟩)
    simp only [forceCoordinates_apply, hiT, ite_false]
  have hdelta (U : Finset τ) (x : ι → Fin B) :
      selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => R (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y) *
          G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x =
      R x * selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x := by
    simp_rw [hforce]
    exact selectedMixedDifference_invariant_factor _ _ hS _ x R _ hRdep
  have he : (fun x => R x * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x) =
      (fun x => (1 : ℝ) * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R x * G x)) := by
    funext x
    ring
  rw [he]
  apply (uniform_centered_word_majorant B p hp hpB label target base htarget
    1 (by norm_num) (fun x => R x * G x)).trans_eq
  apply sum_congr rfl
  intro U _
  split_ifs
  · simp only [one_mul, hdelta, abs_mul, abs_of_nonneg (hR _)]
  · rfl

end TwoPointCorrelations
end MBoundsWeightedCenteredWord

section MBoundsWeightedDivisorWord
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniform_weighted_divisor_word_average {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  have he := uniform_divisor_word_average B p hp hpB label offset 1 (fun z => R z * G z)
  have hl : (fun z : ι → Fin B => R z * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  have hr : (fun z : ι → Fin B => R z * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  rw [hl, hr]
  exact he

end TwoPointCorrelations
end MBoundsWeightedDivisorWord

section MWalksRetainedMainProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem tuple_weight_mul_retained_main_probability_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (RetainedMainTests p S h B main) ≤
      ∏ q ∈ wordDivisorPrimeSupport main, (q : ℝ)⁻¹ := by
  have hrecord : recordedWitnessWord main (fun i : Fin 0 => i.elim0) = main := by
    simp [recordedWitnessWord]
  have hc : ∀ q ∈ wordDivisorPrimeSupport
      (recordedWitnessWord main (fun i : Fin 0 => i.elim0)), ∃ i, p i = q := by
    simpa only [hrecord] using hcover
  have hb := tuple_weight_mul_padding_hybrid_probability_le 0 B h p hinj hp hpB S main
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) hS hc
  have he (x : ι → Fin B) :
      (RetainedMainTests p S h B main x ∧
        ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
          ∀ j : Fin 0, AttachedResiduePositiveWord p h j.elim0 j.elim0 B y) ↔
      RetainedMainTests p S h B main x := by
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, x, (fun _ _ => rfl), (fun j => j.elim0)⟩
  simpa only [he, hrecord] using hb

end TwoPointCorrelations
end MWalksRetainedMainProbability

section MBoundsWeightedDesignationBound
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem weighted_designation_bound {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q)
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => R x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card) *
        ∏ q ∈ wordDivisorPrimeSupport main, (q : ℝ)⁻¹ := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  let delta := selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
    (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
      (litForcedTarget (nonsingletonSlots label \ U) label target base) y))
  let E := ∑ i ∈ nonsingletonLabels label,
    extraReciprocalExponent (litOccurrences label (designationLit U) i).card
      (unlitOccurrences label (designationLit U) i).card
  have hdelta (x : ι → Fin B) : |delta x| ≤ 2 ^ (singletonLabels label).card :=
    selectedMixedDifference_bound _ _ _ (fun _ => hG _) x
  have habs (x : ι → Fin B) : |R x * delta x| = R x * |delta x| := by
    rw [abs_mul, abs_of_nonneg (hR x)]
  have hav : μ.average (fun x => R x * |delta x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        μ.probability (RetainedMainTests p (univ.image label) h B main) := by
    have hf := μ.average_abs_le_support (fun x => R x * delta x)
      (RetainedMainTests p (univ.image label) h B main) (C * 2 ^ (singletonLabels label).card)
      (fun x => by rw [habs]; exact mul_le_mul (hRC x) (hdelta x) (abs_nonneg _) hC)
      (fun x hx => hretain x (fun hr => hx (by rw [hr, zero_mul])))
    simpa only [habs] using hf
  have hc := full_word_designated_reciprocal_bound_on_support label U hU p H hH hpH
  have hprob := tuple_weight_mul_retained_main_probability_le B h p hinj hp hpB
    (univ.image label) main hS hcover
  calc
    _ ≤ ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^ E) *
        ((C * 2 ^ (singletonLabels label).card) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by
      apply mul_le_mul hc hav
      · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · positivity
    _ = ((C * 2 ^ (singletonLabels label).card) * H⁻¹ ^ E) *
        ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)

end TwoPointCorrelations
end MBoundsWeightedDesignationBound

section MBoundsWeightedTupleDesignation
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem weighted_designation_le_tuple_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ r ∈ P j, r.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hq : ∀ i, q i ≠ 0) (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q))
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : Fin R × Fin J → ι) (target : Fin R × Fin J → Fin B) (base : ι → Fin B)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport (columnTupleWord w forward q))
    (hcover : ∀ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), ∃ i, p i = r)
    (weight G : (ι → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x) (hwC : ∀ x, weight x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, weight x ≠ 0 →
      RetainedMainTests p (univ.image label) h B (columnTupleWord w forward q) x) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => weight x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) * columnReciprocalWeight w *
        ∏ r ∈ paddingPrimeSupport q, (r : ℝ)⁻¹ := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hb := weighted_designation_bound B h p hinj hp hpB (columnTupleWord w forward q)
    label target base U hU H C hHp hC hpH hS hcover weight G hw hwC hG hretain
  have he : H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
      extraReciprocalExponent (litOccurrences label (designationLit U) i).card
        (unlitOccurrences label (designationLit U) i).card) ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ hHp).mpr hH)
  rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  apply hb.trans
  calc
    _ ≤ (C * 2 ^ (singletonLabels label).card) * 1 *
        ∏ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (r : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_one, ← tupleWord_reciprocal w forward q hprime hdisjoint hq hsep]
      ring

end TwoPointCorrelations
end MBoundsWeightedTupleDesignation

section MWalksHighRankWeightedWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_weighted_high_rank_words
    (h : ℕ) (Cj Cm Cw : ℝ) (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (J R M Q D B H Z : ℕ)
      (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (origin : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpZ : ∀ i, p i ≤ Z)
      (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → Fin R × Fin J → ι)
      (target : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → Fin R × Fin J → Fin Z)
      (base : ι → Fin Z) (U : Finset (Fin R × Fin J))
      (weight G : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → (ι → Fin Z) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass Qp ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ l, ∀ r ∈ P l, r.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ r ∈ P j, H ≤ r) → (∀ r ∈ P j, r ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ origin a.1 a.2 +
        wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      Function.Injective p →
      (∀ a ∈ F, U ⊆ nonsingletonSlots (label a)) →
      (∀ a ∈ F, ∀ i ∈ nonsingletonLabels (label a), (H : ℝ) ≤ p i) →
      (∀ a ∈ F, Disjoint (tuplePrimeSupport a.1) (paddingPrimeSupport a.2)) →
      (∀ a ∈ F, ∀ i ∈ univ.image (label a),
        p i ∈ wordDivisorPrimeSupport (columnTupleWord a.1 forward a.2)) →
      (∀ a ∈ F, ∀ r ∈ wordDivisorPrimeSupport (columnTupleWord a.1 forward a.2), ∃ i, p i = r) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, |G a x| ≤ 1) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        RetainedMainTests p (univ.image (label a)) h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, designatedReciprocal p (singletonLabels (label a))
        (nonsingletonSlots (label a) \ U) U (label a) *
        (FiniteLaw.independent (fun i => uniformResidueLaw Z (p i) (hp i) (hpZ i))).average
          (fun x => weight a x * |selectedMixedDifference (singletonLabels (label a))
            (singletonTarget (label a) (target a) base)
            (fun y => G a (forceCoordinates ((nonsingletonSlots (label a) \ U).image (label a))
              (litForcedTarget (nonsingletonSlots (label a) \ U) (label a) (target a) base) y)) x|)) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_high_rank_decay h Cj Cm Cw hCj hCm hCw] with L hL hdecay
  intro ι _ _ J R M Q D B H Z P Qp F forward j perfect cut origin p hp hpZ label target base U
    weight G cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint hlo hB hQ hD
    hBexp hH hq hd hsq hpool hcount hrank hlit hW hWexp hinj hU hpH hsep hseen hcover
    hcap hw hwcap hG hretain hcost
  have hHone : (1 : ℝ) ≤ H :=
    (Real.one_le_exp (Real.rpow_nonneg (by linarith) _)).trans hH
  apply le_trans _ (hdecay J R M Q D B H P Qp F forward j perfect cut origin
    (fun a => cap a * 2 ^ (singletonLabels (label a)).card) W
    hR hRL hJ hM hT hRp hmass hQmass hV (hprime j) hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hcost)
  apply sum_le_sum
  intro a ha
  have hb := weighted_designation_le_tuple_weight a.1 forward a.2 hprime hdisjoint
    (fun i => (hsq a ha i).ne_zero) (hsep a ha) Z h p hinj hp hpZ
    (label a) (target a) base U (hU a ha) H (cap a) hHone (hcap a ha) (hpH a ha)
    (hseen a ha) (hcover a ha) (weight a) (G a) (hw a ha) (hwcap a ha) (hG a ha) (hretain a ha)
  exact hb

end TwoPointCorrelations
end MWalksHighRankWeightedWords

section MWalksManyUnlitWeightedWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_many_unlit_weighted_words
    (C Couter Csingle : ℝ) (hC : 0 ≤ C) (hCe : 0 ≤ Couter) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (R J T S B h : ℕ) (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
      (target : (Fin R → SignedStep) → Fin R × Fin J → Fin B) (base : ι → Fin B)
      (weight G : (Fin R → SignedStep) → (ι → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ outer → outer ≤ Real.exp (Couter * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Function.Injective p →
      (∀ w ∈ F, ∀ i ∈ nonsingletonLabels (label w), H ≤ p i) →
      (∀ w ∈ F, ∀ i ∈ univ.image (label w), p i ∈ wordDivisorPrimeSupport (List.ofFn w)) →
      (∀ w ∈ F, ∀ q ∈ wordDivisorPrimeSupport (List.ofFn w), ∃ i, p i = q) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, |G w x| ≤ 1) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 →
        RetainedMainTests p (univ.image (label w)) h B (List.ofFn w) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        crudeTraceWeight R S (fun i => (w i).padding) L outer) →
      (∑ a ∈ largeUnlitCatalog F label L,
        if LitConsistent (nonsingletonSlots (label a.1) \ a.2) (label a.1) (target a.1) then
          designatedReciprocal p (singletonLabels (label a.1))
            (nonsingletonSlots (label a.1) \ a.2) a.2 (label a.1) *
          (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
            (fun x => weight a.1 x * |selectedMixedDifference (singletonLabels (label a.1))
              (singletonTarget (label a.1) (target a.1) base)
              (fun y => G a.1 (forceCoordinates ((nonsingletonSlots (label a.1) \ a.2).image (label a.1))
                (litForcedTarget (nonsingletonSlots (label a.1) \ a.2) (label a.1) (target a.1) base) y)) x|)
        else 0) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_many_unlit_numerical_words C Couter Csingle hC hCe hCs] with L hL hdecay
  intro ι _ _ R J T S B h P Q F label p hp hpB target base weight G cap outer H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad
    hH hinj hpH hseen hcover hcap hw hwcap hG hretain hcost
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  apply le_trans _ (hdecay R J T S ι P Q F label outer H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad hH)
  apply sum_le_sum
  intro a ha
  have haw : a.1 ∈ F := (mem_sigma.mp ha).1
  have hau : a.2 ⊆ nonsingletonSlots (label a.1) :=
    mem_powerset.mp (mem_filter.mp (mem_sigma.mp ha).2).1
  split_ifs
  · have hb := weighted_designation_bound B h p hinj hp hpB (List.ofFn a.1)
      (label a.1) (target a.1) base a.2 hau H (cap a.1) hHp (hcap a.1 haw)
      (hpH a.1 haw) (hseen a.1 haw) (hcover a.1 haw) (weight a.1) (G a.1)
      (hw a.1 haw) (hwcap a.1 haw) (hG a.1 haw) (hretain a.1 haw)
    rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
    apply hb.trans
    change (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
        H⁻¹ ^ designationExtra (label a.1) a.2 *
        (∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) ≤ _
    calc
      _ = (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
          ((∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ designationExtra (label a.1) a.2) := by ring
      _ ≤ crudeTraceWeight R S (fun i => (a.1 i).padding) L outer *
          ((∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ designationExtra (label a.1) a.2) :=
        mul_le_mul_of_nonneg_right (hcost a.1 haw) (by positivity)
      _ = _ := by ring
  · have hc := crudeTraceWeight_nonneg R S (fun i => (a.1 i).padding) L outer
      (by linarith) hextpos
    positivity

end TwoPointCorrelations
end MWalksManyUnlitWeightedWords

section MWalksSelectedGoodHybrid
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma selected_difference_nonzero_hybrid {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S : Finset ι) (a x : ι → A) (G : (ι → A) → ℝ)
    (hG : selectedMixedDifference S a G x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ S → y i = x i) ∧ G y ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_forced_value_ne_zero (fun i : S => a i)
    (fun z : S → A => G (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i) hG
  refine ⟨joinCoordinates S (forceCoordinates T (fun i : S => a i) (fun i : S => x i))
    (fun i : {i // i ∉ S} => x i), ?_, hT⟩
  intro i hi
  simp only [joinCoordinates, hi, dite_false]

theorem selected_forced_nonzero_hybrid {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S T M : Finset ι) (hS : S ⊆ M) (hT : T ⊆ M)
    (a b x : ι → A) (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ M → y i = z i) → weight y = weight z)
    (hG : selectedMixedDifference S a (fun y => G (forceCoordinates T b y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ M → y i = x i) ∧
      (∀ i ∈ T, y i = b i) ∧ weight y = weight x ∧ G y ≠ 0 := by
  obtain ⟨z, hz, hGz⟩ := selected_difference_nonzero_hybrid S a x
    (fun y => G (forceCoordinates T b y)) hG
  have he : ∀ i, i ∉ M → forceCoordinates T b z i = x i := by
    intro i hi
    have hiT : i ∉ T := fun hit => hi (hT hit)
    have hiS : i ∉ S := fun his => hi (hS his)
    simpa only [forceCoordinates_apply, hiT, ite_false] using hz i hiS
  exact ⟨forceCoordinates T b z, he, (fun i hi => by simp only [forceCoordinates_apply, hi, ite_true]),
    hweight _ _ he, hGz⟩

theorem centered_word_nonzero_hybrid {ι τ A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (U : Finset τ)
    (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hL : LitConsistent (nonsingletonSlots label \ U) label target)
    (hG : selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
      (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
        (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ univ.image label → y i = x i) ∧
      (∀ t ∈ nonsingletonSlots label \ U, y (label t) = target t) ∧
      weight y = weight x ∧ G y ≠ 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hT : (nonsingletonSlots label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  obtain ⟨y, hy, hylit, hyw, hyG⟩ := selected_forced_nonzero_hybrid (singletonLabels label)
    ((nonsingletonSlots label \ U).image label) (univ.image label) hS hT
    (singletonTarget label target base) (litForcedTarget (nonsingletonSlots label \ U) label target base)
    x G weight hweight hG
  refine ⟨y, hy, ?_, hyw, hyG⟩
  intro t ht
  rw [hylit _ (mem_image.mpr ⟨t, ht, rfl⟩), litForcedTarget_at _ _ _ _ hL t ht]

end TwoPointCorrelations
end MWalksSelectedGoodHybrid

end DyadicChowlaOai007
