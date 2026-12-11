import Conjectures.Erdos.EpsOai007WordwiseTrace.CenteredWords

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksWordBlockGeometry
namespace TwoPointCorrelations

open Finset

lemma tuplePrimeAt_iff_getElem (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]

lemma wordStepDisplacement_getElem (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    wordStepDisplacement h w i = w[i].displacement h := by
  simp [wordStepDisplacement, List.getElem?_eq_getElem hi]

lemma tuplePrime_dvd_step {h p i : ℕ} {w : List SignedStep} (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ wordStepDisplacement h w i := by
  have hi := hp.index_lt
  have hpd := ((tuplePrimeAt_iff_getElem w p i hi).mp hp).2
  have hcast : (p : ℤ) ∣ (w[i].tuple : ℤ) := by exact_mod_cast hpd
  rw [wordStepDisplacement_getElem h w i hi]
  exact (hcast.mul_left (w[i].padding : ℤ)).trans (w[i].divisor_dvd_displacement h)

lemma PositiveWord.tuplePrime_departure {h p i : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ x + wordDisplacement h (w.take i) := by
  induction w generalizing x i with
  | nil => simp [TuplePrimeAt] at hp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      cases i with
      | zero =>
          have hp' := (tuplePrimeAt_iff_getElem (a :: w) p 0 (by simp)).mp hp
          have hcast : (p : ℤ) ∣ (a.tuple : ℤ) := by exact_mod_cast hp'.2
          simpa only [List.take_zero, wordDisplacement_nil, add_zero] using
            (hcast.mul_left (a.padding : ℤ)).trans ha
      | succ i =>
          have hp' : TuplePrimeAt w p i := by simpa [TuplePrimeAt] using hp
          simpa only [List.take_succ_cons, wordDisplacement_cons, add_assoc] using ih hw hp'

lemma PositiveWord.tuplePrime_departure_sum {h : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) : ∀ p i, i < w.length → TuplePrimeAt w p i →
      (p : ℤ) ∣ x + ∑ a ∈ range i, wordStepDisplacement h w a := by
  intro p i _ hp
  rw [← wordDisplacement_take]
  exact hw.tuplePrime_departure hp

lemma adjacent_tuple_prime_change (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p i ∧ ¬TuplePrimeAt w p (i + 1) := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i].tuple.primeFactors ≠ w[i + 1].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i].tuple.primeFactors ⊆ w[i + 1].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpa, hpb⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpa
  refine ⟨p, (tuplePrimeAt_iff_getElem w p i hi0).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpbi := (tuplePrimeAt_iff_getElem w p (i + 1) hi).mp hpi
  exact hpb (Nat.mem_primeFactors.mpr ⟨hpbi.1, hpbi.2, (hsq _ hb).ne_zero⟩)

lemma word_prime_support {h : ℕ} {w : List SignedStep}
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∀ p i, (∃ j, j < w.length ∧ TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i := by
  intro p i hseen hi hnot
  obtain ⟨j, _, hpj⟩ := hseen
  have hp := hpj.1
  have hdata := hsupport p j hpj
  have ha := List.getElem_mem hi
  have htuple : ¬p ∣ w[i].tuple := by
    intro hdiv
    exact hnot ((tuplePrimeAt_iff_getElem w p i hi).mpr ⟨hp, hdiv⟩)
  rw [wordStepDisplacement_getElem h w i hi]
  exact w[i].prime_not_dvd_displacement h p hp hdata.1 (hdata.2 _ ha) htuple

lemma word_step_nonzero {h : ℕ} {w : List SignedStep} (hh : 0 < h)
    (hq : ∀ a ∈ w, 0 < a.padding) (hd : ∀ a ∈ w, Squarefree a.tuple) :
    ∀ i, i < w.length → wordStepDisplacement h w i ≠ 0 := by
  intro i hi
  rw [wordStepDisplacement_getElem h w i hi]
  have ha := List.getElem_mem hi
  have hq' : (w[i].padding : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq _ ha))
  have hd' : (w[i].tuple : ℤ) ≠ 0 := by exact_mod_cast (hd _ ha).ne_zero
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  unfold SignedStep.displacement
  split <;> simp_all

theorem PositiveWord.block_geometry {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) (hh : 0 < h)
    (hlen : w.length ≤ s) (heligible : ∀ a ∈ w, supply a.tuple a.padding)
    (hq : ∀ a ∈ w, 0 < a.padding) (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y) :
    TuplePrimeIntervals w ∧
      ∀ a b, a < b → b ≤ w.length → wordDisplacement h (wordSlice w a b) ≠ 0 := by
  have havoid := hw.avoids_prohibitedIntervals hsurvive hlen heligible hchain
  have hinterval := block_occurrence_intervals (TuplePrimeAt w) (wordStepDisplacement h w)
    id x w.length hw.tuplePrime_departure_sum (fun _ _ _ hp => tuplePrime_dvd_step hp)
    (word_prime_support hsupport) havoid
  refine ⟨?_, ?_⟩
  · intro p i j k hij hjk hk hpi hpk
    exact hinterval p i j k (Nat.zero_le _) hij hjk hk hpi hpk
  · intro a b hab hbw
    rw [wordSlice_displacement h w hab.le]
    exact block_nonzero_subintervals (TuplePrimeAt w) (wordStepDisplacement h w) id w.length
      hinterval (fun _ _ _ hp => tuplePrime_dvd_step hp) (word_prime_support hsupport)
      (word_step_nonzero hh hq hsq) (adjacent_tuple_prime_change w J hsq hcard hchain)
      havoid a b hab hbw

end TwoPointCorrelations
end MWalksWordBlockGeometry

section MWalksReversedSegments
namespace TwoPointCorrelations

lemma tuplePrimeAt_reverseWord (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt (reverseWord w) p i ↔ TuplePrimeAt w p (w.length - 1 - i) := by
  rw [tuplePrimeAt_iff_getElem _ _ _ (by simpa using hi),
    tuplePrimeAt_iff_getElem _ _ _ (by omega)]
  simp [reverseWord, SignedStep.flip]

lemma TuplePrimeIntervals.slice {w : List SignedStep} (hw : TuplePrimeIntervals w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) : TuplePrimeIntervals (wordSlice w a b) := by
  have hlen := wordSlice_length w hab hb
  intro p i j k hij hjk hk hpi hpk
  have hi : i < b - a := by omega
  have hj : j < b - a := by omega
  have hk' : k < b - a := by omega
  apply (tuplePrimeAt_slice w a b p j hj).mpr
  exact hw p (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    ((tuplePrimeAt_slice w a b p i hi).mp hpi)
    ((tuplePrimeAt_slice w a b p k hk').mp hpk)

lemma TuplePrimeIntervals.reverse {w : List SignedStep} (hw : TuplePrimeIntervals w) :
    TuplePrimeIntervals (reverseWord w) := by
  intro p i j k hij hjk hk hpi hpk
  have hk' : k < w.length := by simpa using hk
  rw [tuplePrimeAt_reverseWord w p j (by omega)]
  exact hw p (w.length - 1 - k) (w.length - 1 - j) (w.length - 1 - i)
    (by omega) (by omega) (by omega)
    ((tuplePrimeAt_reverseWord w p k hk').mp hpk)
    ((tuplePrimeAt_reverseWord w p i (by omega)).mp hpi)

lemma reverseWord_drop (w : List SignedStep) (i : ℕ) :
    (reverseWord w).drop i = reverseWord (w.take (w.length - i)) := by
  simp [reverseWord, List.drop_reverse]

lemma reverseWord_slice_drop (w : List SignedStep) {a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ w.length) :
    (reverseWord (wordSlice w a b)).drop (b - c) = reverseWord (wordSlice w a c) := by
  rw [reverseWord_drop, wordSlice_length w (by omega) hb]
  rw [show b - a - (b - c) = c - a by omega]
  congr 1
  simp only [wordSlice, List.take_take, Nat.min_eq_left (by omega : c - a ≤ b - a)]

lemma reverseWord_chain {w : List SignedStep}
    (hw : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    (reverseWord w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  rw [List.isChain_iff_getElem] at hw ⊢
  intro i hi
  have hi' : i + 1 < w.length := by simpa using hi
  have h := hw (w.length - 2 - i) (by omega)
  have heq : w.length - 2 - i + 1 = w.length - 1 - i := by omega
  simp only [reverseWord, List.getElem_map, List.getElem_reverse,
    SignedStep.flip] at *
  simpa only [heq, show w.length - 1 - (i + 1) = w.length - 2 - i by omega] using h.symm

lemma reversed_interval_forwardProhibited (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hinterval : TuplePrimeIntervals w) {a b c p : ℕ}
    (hac : a + 1 < c) (hcb : c < b) (hb : b ≤ w.length)
    (hp : TuplePrimeAt w p (b - 1)) (hnot : ¬TuplePrimeAt w p a)
    (hdiv : (p : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a c) :
    ForwardProhibited h s supply (reverseWord (wordSlice w a b)) := by
  have hab : a ≤ b := by omega
  have hlength := wordSlice_length w hab hb
  refine ⟨by simp only [reverseWord_length, hlength]; omega,
    by simp only [reverseWord_length, hlength]; omega, ?_,
    reverseWord_chain ((hchain.drop a).take (b - a)),
    (hinterval.slice hab hb).reverse, p, ?_, ?_, b - c, by omega, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hum : u ∈ wordSlice w a b := by simpa using hu
    exact hsupply u ((wordSlice_infix w a b).subset hum)
  · rw [tuplePrimeAt_reverseWord _ _ _ (by omega)]
    apply (tuplePrimeAt_slice w a b p _ (by omega)).mpr
    simpa only [show a + ((wordSlice w a b).length - 1 - 0) = b - 1 by omega] using hp
  · intro hp'
    rw [tuplePrimeAt_reverseWord _ _ _ (by simp only [reverseWord_length] at *; omega)] at hp'
    have hp'' := (tuplePrimeAt_slice w a b p _ (by omega)).mp hp'
    exact hnot (by simpa only [reverseWord_length,
      show a + ((wordSlice w a b).length - 1 - ((wordSlice w a b).length - 1)) = a by omega] using hp'')
  · simp only [reverseWord_length, hlength]
    omega
  · rw [reverseWord_slice_drop w (by omega) (by omega) hb,
      wordDisplacement_reverseWord, wordSlice_displacement h w (by omega)]
    exact hdiv.neg_right

end TwoPointCorrelations
end MWalksReversedSegments

section MBoundsActiveLabels
namespace TwoPointCorrelations

open Finset

noncomputable def wordPrimeContribution (h : ℕ) (w : List SignedStep) (p a b : ℕ) : ℤ := by
  classical
  exact ∑ i ∈ Ico a b, if TuplePrimeAt w p i then wordStepDisplacement h w i else 0

def ActivePrime (h : ℕ) (w : List SignedStep) (p : ℕ) : Prop :=
  ∃ c a b, a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
    (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b ∧
    ¬(c : ℤ) ∣ wordPrimeContribution h w p a b

lemma wordPrimeContribution_eq_singleton (h : ℕ) (w : List SignedStep) (p a b j : ℕ)
    (hj : j ∈ Ico a b) (hp : TuplePrimeAt w p j)
    (hunique : ∀ i ∈ Ico a b, TuplePrimeAt w p i → i = j) :
    wordPrimeContribution h w p a b = wordStepDisplacement h w j := by
  classical
  unfold wordPrimeContribution
  rw [sum_eq_single j]
  · simp only [hp, ite_true]
  · intro i hi hne
    have hnot : ¬TuplePrimeAt w p i := fun hpi => hne (hunique i hi hpi)
    simp only [hnot, ite_false]
  · exact fun h => False.elim (h hj)

lemma ForwardProhibited.last_new_active {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : ForwardProhibited h s supply w) {z : ℕ}
    (hz : TuplePrimeAt w z (w.length - 1))
    (hearlier : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i) :
    ActivePrime h w z := by
  rcases hw with ⟨hlen, _, _, _, _, c, hc, hclast, a, ha, halast, hdiv⟩
  refine ⟨c, a, w.length, by omega, le_rfl, ⟨0, hc⟩, ?_, ?_⟩
  · simpa only [wordSlice, Nat.sub_self, List.take_length, List.length_drop] using
      (show (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a w.length from by
        rw [← wordSlice_displacement h w (by omega)]
        simpa only [wordSlice, ← List.length_drop, List.take_length] using hdiv)
  · rw [wordPrimeContribution_eq_singleton h w z a w.length (w.length - 1)
      (by simp only [mem_Ico]; omega) hz]
    · exact hoff c (w.length - 1) ⟨0, hc⟩ (by omega) hclast
    · intro i hi hzi
      have hi' := (mem_Ico.mp hi).2
      by_contra hne
      exact hearlier i (by omega) hzi

lemma prime_dvd_wordPrimeContribution (h : ℕ) (w : List SignedStep) (p a b : ℕ) :
    (p : ℤ) ∣ wordPrimeContribution h w p a b := by
  classical
  unfold wordPrimeContribution
  apply Finset.dvd_sum
  intro i _
  by_cases hpi : TuplePrimeAt w p i
  · simpa only [hpi, ite_true] using (tuplePrime_dvd_step (h := h) hpi)
  · simp only [hpi, ite_false, dvd_zero]

lemma ActivePrime.distinct_controller {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) :
    ∃ c a b, c ≠ p ∧ a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
      (c : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b ∧
      ¬(c : ℤ) ∣ wordPrimeContribution h w p a b := by
  obtain ⟨c, a, b, hab, hb, hc, hd, hn⟩ := hp
  refine ⟨c, a, b, ?_, hab, hb, hc, hd, hn⟩
  intro heq
  subst c
  exact hn (prime_dvd_wordPrimeContribution h w p a b)

lemma TuplePrimeIntervals.prefix_occurrences {w : List SignedStep}
    (hw : TuplePrimeIntervals w) (p n : ℕ) (hn : n ≤ w.length)
    (hp : ∃ j, j < n ∧ TuplePrimeAt w p j) :
    ∃ a b, a < b ∧ b ≤ n ∧ ∀ i, i < n →
      (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b) := by
  classical
  let S := (range n).filter (TuplePrimeAt w p)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hpj⟩ := hp
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hpj⟩⟩
  let a := S.min' hS
  let b := S.max' hS + 1
  have haS : a ∈ S := min'_mem S hS
  have hbS : b - 1 ∈ S := by
    simpa only [b, Nat.add_sub_cancel] using max'_mem S hS
  have han := (mem_range.mp (mem_filter.mp haS).1)
  have hbn := (mem_range.mp (mem_filter.mp hbS).1)
  have hab : a < b := by
    have h := min'_le S (S.max' hS) (max'_mem S hS)
    dsimp [a, b]
    omega
  refine ⟨a, b, hab, by dsimp [b] at *; omega, ?_⟩
  intro i hi
  constructor
  · intro hpi
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi, hpi⟩
    exact ⟨min'_le S i hiS, Nat.lt_succ_of_le (le_max' S i hiS)⟩
  · rintro ⟨hai, hib⟩
    exact hw p a i (b - 1) hai (by omega) (by omega)
      (mem_filter.mp haS).2 (mem_filter.mp hbS).2

lemma wordPrimeContribution_restrict (h : ℕ) (w : List SignedStep) (p n a b : ℕ)
    (hbn : b ≤ n)
    (hp : ∀ i, i < n → (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b)) :
    wordPrimeContribution h w p 0 n = intervalDisplacement (wordStepDisplacement h w) a b := by
  classical
  unfold wordPrimeContribution intervalDisplacement
  calc
    _ = ∑ i ∈ Ico a b, if TuplePrimeAt w p i then wordStepDisplacement h w i else 0 := by
      symm
      apply Finset.sum_subset (Ico_subset_Ico (Nat.zero_le a) hbn)
      intro i hi hin
      have hnot : ¬TuplePrimeAt w p i := by
        intro hpi
        exact hin (mem_Ico.mpr ((hp i (mem_Ico.mp hi).2).mp hpi))
      simp only [hnot, ite_false]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp only [(hp i (lt_of_lt_of_le (mem_Ico.mp hi).2 hbn)).mpr
        ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩, ite_true]

lemma MinimalWord.no_reversed_divisible_interval {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (ForwardProhibited h s supply) w)
    {a c p : ℕ} (ha : 0 < a) (hac : a + 1 < c) (hc : c < w.length)
    (hp : TuplePrimeAt w p (w.length - 1)) (hnot : ¬TuplePrimeAt w p a) :
    ¬(p : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a c := by
  intro hdiv
  have hpro := reversed_interval_forwardProhibited h s supply w hw.1.2.1 hw.1.2.2.1
    hw.1.2.2.2.1 hw.1.2.2.2.2.1 hac hc le_rfl hp hnot hdiv
  apply hw.2 (reverseWord (wordSlice w a w.length))
    (Or.inr (reverseWord_infix (wordSlice_infix w a w.length))) ?_ hpro
  rw [reverseWord_length, wordSlice_length w (by omega) le_rfl]
  omega

theorem MinimalWord.active_dichotomy {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (ForwardProhibited h s supply) w)
    (hnew : ∀ i, i + 1 < w.length →
      ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ wordStepDisplacement h w i)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ wordPrimeContribution h w y 0 i := by
  classical
  have hlen : 3 ≤ w.length := hw.1.1
  have hinter : TuplePrimeIntervals w := hw.1.2.2.2.2.1
  obtain ⟨z, hzlast', hzprev⟩ := hnew (w.length - 2) (by omega)
  have heqlast : w.length - 2 + 1 = w.length - 1 := by omega
  have hzlast : TuplePrimeAt w z (w.length - 1) := heqlast ▸ hzlast'
  have hzearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i := by
    intro i hi hzi
    exact hzprev (hinter z i (w.length - 2) (w.length - 1)
      (by omega) (by omega) (by omega) hzi hzlast)
  have hzactive := hw.1.last_new_active hzlast hzearly hoff
  by_cases hypre : ∃ j, j < w.length - 1 ∧ TuplePrimeAt w y j
  · obtain ⟨a, b, hab, hbn, hyinterval⟩ :=
      hinter.prefix_occurrences y (w.length - 1) (by omega) hypre
    have hyeq := wordPrimeContribution_restrict h w y (w.length - 1) a b hbn hyinterval
    by_cases hzd : (z : ℤ) ∣ wordPrimeContribution h w y 0 (w.length - 1)
    · have hdiv : (z : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) a b := by
        rwa [hyeq] at hzd
      have hab2 : a + 1 < b := by
        by_contra hn
        have hb : b = a + 1 := by omega
        have hd := hoff z a ⟨w.length - 1, hzlast⟩ (by omega) (hzearly a (by omega))
        exact hd (by simpa only [hb, intervalDisplacement_singleton] using hdiv)
      have ha : a = 0 := by
        by_contra hn
        exact hw.no_reversed_divisible_interval (by omega) hab2 (by omega)
          hzlast (hzearly a (by omega)) hdiv
      obtain ⟨z', hz'one, hz'zero⟩ := hnew 0 (by omega)
      obtain ⟨a', b', hab', hb'b, hz'interval⟩ :=
        hinter.prefix_occurrences z' b (by omega) ⟨1, by omega, hz'one⟩
      have ha' : a' = 1 := by
        have hle := ((hz'interval 1 (by omega)).mp hz'one).1
        have hne : a' ≠ 0 := by
          intro heq
          have hp := (hz'interval a' (by omega)).mpr ⟨le_rfl, hab'⟩
          exact hz'zero (by simpa only [heq] using hp)
        omega
      have hzeq := wordPrimeContribution_restrict h w z' b a' b' hb'b hz'interval
      have hnonzero : ¬(z : ℤ) ∣ wordPrimeContribution h w z' 0 b := by
        intro hzero
        have hdiv' : (z : ℤ) ∣ intervalDisplacement (wordStepDisplacement h w) 1 b' := by
          simpa only [hzeq, ha'] using hzero
        have hb' : 2 < b' := by
          by_contra hn
          have hb'eq : b' = 1 + 1 := by omega
          exact (hoff z 1 ⟨w.length - 1, hzlast⟩ (by omega) (hzearly 1 (by omega)))
            (by simpa only [hb'eq, intervalDisplacement_singleton] using hdiv')
        exact hw.no_reversed_divisible_interval (by omega) hb' (by omega)
          hzlast (hzearly 1 (by omega)) hdiv'
      have hz'active : ActivePrime h w z' := by
        refine ⟨z, 0, b, by omega, by omega, ⟨w.length - 1, hzlast⟩, ?_, hnonzero⟩
        simpa only [ha] using hdiv
      right
      refine ⟨z', 1, hz'active, hz'one, ?_⟩
      have hyzero : TuplePrimeAt w y 0 := (hyinterval 0 (by omega)).mpr ⟨by omega, by omega⟩
      rw [wordPrimeContribution_eq_singleton h w y 0 1 0 (by simp) hyzero]
      · exact hoff z' 0 ⟨1, hz'one⟩ (by omega) hz'zero
      · intro i hi _
        have := mem_Ico.mp hi
        omega
    · exact Or.inr ⟨z, w.length - 1, hzactive, hzlast, hzd⟩
  · left
    have hyearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w y i := by
      intro i hi hpi
      exact hypre ⟨i, hi, hpi⟩
    obtain ⟨j, hyj⟩ := hy
    have hj := hyj.index_lt
    have hjeq : j = w.length - 1 := by
      by_contra hn
      exact hyearly j (by omega) hyj
    exact hw.1.last_new_active (hjeq ▸ hyj) hyearly hoff

lemma adjacent_tuple_new_prime (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i + 1].tuple.primeFactors ≠ w[i].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i + 1].tuple.primeFactors ⊆ w[i].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpb, hpa⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpb
  refine ⟨p, (tuplePrimeAt_iff_getElem w p (i + 1) hi).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpai := (tuplePrimeAt_iff_getElem w p i hi0).mp hpi
  exact hpa (Nat.mem_primeFactors.mpr ⟨hpai.1, hpai.2, (hsq _ ha).ne_zero⟩)

theorem MinimalWord.active_dichotomy_of_squarefree {h s J : ℕ}
    {supply : ℕ → ℕ → Prop} {w : List SignedStep}
    (hw : MinimalWord (ForwardProhibited h s supply) w)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ wordPrimeContribution h w y 0 i := by
  apply hw.active_dichotomy (adjacent_tuple_new_prime w J hsq hcard hw.1.2.2.2.1) ?_ y hy
  intro p i hseen hi hnot
  apply word_prime_support hsupport p i ?_ hi hnot
  obtain ⟨j, hj⟩ := hseen
  exact ⟨j, hj.index_lt, hj⟩

end TwoPointCorrelations
end MBoundsActiveLabels

section MBoundsPhysicalPathSupport
namespace TwoPointCorrelations

open scoped Classical

variable {D V : Type*} [DecidableEq D] [Fintype V]

lemma physicalShiftWeight_nonzero (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (e : D × (Q × Bool)) (x : D × ℤ)
    (he : physicalShiftWeight Q tuple h gate weight e x ≠ 0) :
    x.1 ≠ e.1 ∧ weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 ≠ 0 := by
  unfold physicalShiftWeight at he
  split_ifs at he with hc
  · exact ⟨hc.1, he⟩
  · contradiction

lemma physicalShiftWord_copy_chain (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w ≠ 0) :
    (x.1 :: (List.ofFn w).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have he := (retainedShiftWeight_nonzero _ _ _ _ _ hp.1).2
      have hc := (physicalShiftWeight_nonzero Q tuple h gate weight (w 0) x he).1
      have ht := ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w) hp.2
      simp only [List.ofFn_succ, List.map_cons]
      exact ht.cons_cons hc

theorem physicalShiftWord_tuple_chain (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (hinj : Function.Injective tuple) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hc := (physicalShiftWord_copy_chain embed Q tuple h gate weight x w hw).tail
  have hs := (List.isChain_map Prod.fst).mp hc
  apply (List.isChain_map (fun e : D × (Q × Bool) =>
    SignedStep.mk e.2.2 (tuple e.1) e.2.1.val)).mpr
  exact hs.imp (fun _ _ hne he => hne (hinj he))

lemma scalarWalkProduct_one (h : ℕ) (n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h (fun _ _ => 1) n w = 1 := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih => simp only [scalarWalkProduct, ih, one_mul]

theorem integerPathMask_tuple_chain (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (hinj : Function.Injective tuple) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : integerPathMask embed Q tuple h gate x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  apply physicalShiftWord_tuple_chain embed Q tuple hinj h gate (fun _ _ => 1) x w
  rw [physicalShiftWord_product, scalarWalkProduct_one, mul_one]
  exact hw

end TwoPointCorrelations
end MBoundsPhysicalPathSupport

section MWalksWitnessSupport
namespace TwoPointCorrelations

open Finset

def wordPrimeSupport : List SignedStep → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ wordPrimeSupport w

lemma mem_wordPrimeSupport (p : ℕ) (w : List SignedStep) :
    p ∈ wordPrimeSupport w ↔ ∃ a ∈ w, p ∈ a.tuple.primeFactors := by
  induction w with
  | nil => simp [wordPrimeSupport]
  | cons a w ih => simp only [wordPrimeSupport, mem_union, ih, List.mem_cons]; aesop

lemma mem_wordPrimeSupport_iff (p : ℕ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree a.tuple) :
    p ∈ wordPrimeSupport w ↔ ∃ i, TuplePrimeAt w p i := by
  rw [mem_wordPrimeSupport]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hprime := Nat.mem_primeFactors.mp hp
    exact ⟨i, hprime.1, a, hi, hprime.2.1⟩
  · rintro ⟨i, hp, a, hi, hpa⟩
    have ha : a ∈ w := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact ⟨a, ha, Nat.mem_primeFactors.mpr ⟨hp, hpa, (hsq a ha).ne_zero⟩⟩

lemma wordPrimeSupport_card_le (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordPrimeSupport w).card ≤ w.length * J := by
  induction w with
  | nil => simp [wordPrimeSupport]
  | cons a w ih =>
      have hw := ih (fun b hb => hcard b (List.mem_cons_of_mem a hb))
      have ha := hcard a (List.mem_cons_self)
      calc
        (wordPrimeSupport (a :: w)).card ≤ a.tuple.primeFactors.card + (wordPrimeSupport w).card :=
          Finset.card_union_le _ _
        _ ≤ J + w.length * J := Nat.add_le_add ha hw
        _ = (a :: w).length * J := by simp [Nat.add_mul, Nat.add_comm]

def wordCoordinateSupport {ι : Type*} [Fintype ι] (prime : ι → ℕ) (w : List SignedStep) : Finset ι :=
  Finset.univ.filter (fun i => prime i ∈ wordPrimeSupport w)

lemma wordCoordinateSupport_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hinj : Function.Injective prime) (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordCoordinateSupport prime w).card ≤ w.length * J := by
  apply (Finset.card_le_card_of_injOn prime ?_ (fun _ _ _ _ heq => hinj heq)).trans
    (wordPrimeSupport_card_le w J hcard)
  intro i hi
  exact (Finset.mem_filter.mp hi).2

lemma bounded_wordCoordinateSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hinj : Function.Injective prime) (w : List SignedStep) (s J : ℕ)
    (hlen : w.length ≤ s) (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (wordCoordinateSupport prime w).card ≤ s * J :=
  (wordCoordinateSupport_card_le prime hinj w J hcard).trans (Nat.mul_le_mul_right J hlen)

theorem numerical_witness_cover {ι W A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype W] [DecidableEq W] (prime : ι → ℕ) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (wordCoordinateSupport prime (word w)) (I w))
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (forceCoordinates H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, (∃ i, TuplePrimeAt (word w) (prime (mark w)) i) ∧
          ∀ v ∈ R, v ≠ w → ¬∃ i, TuplePrimeAt (word v) (prime (mark w)) i := by
  obtain ⟨R, hR, H, hI, mark, hinjmark, hmark⟩ :=
    mixedDifference_private_witnesses (fun w => wordCoordinateSupport prime (word w))
      I hdepends a x hnonzero (s * J) T
      (fun w => bounded_wordCoordinateSupport prime hinj (word w) s J (hlen w) (hcard w)) hT
  refine ⟨R, hR, H, hI, mark, hinjmark, ?_⟩
  intro w
  constructor
  · apply (mem_wordPrimeSupport_iff _ _ (hsq w)).mp
    exact (Finset.mem_filter.mp (hmark w).1).2
  · intro v hv hne hocc
    apply (hmark w).2 v hv hne
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (mem_wordPrimeSupport_iff _ _ (hsq v)).mpr hocc⟩

end TwoPointCorrelations
end MWalksWitnessSupport

section MWalksWitnessOrdering
namespace TwoPointCorrelations

open Finset

lemma exists_monotone_enumeration {W : Type*} [Fintype W]
    (attachment : W → ℕ) (n : ℕ) (hcard : Fintype.card W = n) :
    ∃ e : Fin n ≃ W, Monotone (fun i => attachment (e i)) := by
  classical
  let e₀ : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin n → ℕ := fun i => attachment (e₀ i)
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩

theorem ordered_numerical_witness_cover {ι W A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (prime : ι → ℕ) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (attachment : W → ℕ)
    (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (wordCoordinateSupport prime (word w)) (I w))
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ index : Fin T → W, Function.Injective index ∧
      Monotone (fun i => attachment (index i)) ∧ ∃ H : Finset ι,
      (∀ i, I (index i) (forceCoordinates H a x) = true) ∧
      ∃ mark : Fin T → ι, Function.Injective mark ∧
        ∀ i, (∃ r, TuplePrimeAt (word (index i)) (prime (mark i)) r) ∧
          ∀ j, j ≠ i → ¬∃ r, TuplePrimeAt (word (index j)) (prime (mark i)) r := by
  classical
  obtain ⟨R, hR, H, hI, mark, hmark, hprivate⟩ := numerical_witness_cover
    prime hinj word I a x hdepends hnonzero s J T hlen hsq hcard hT
  obtain ⟨e, he⟩ := exists_monotone_enumeration (fun i : R => attachment i.val) T
    (by simpa only [Fintype.card_coe] using hR)
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, he, H,
    fun i => hI (e i) (e i).property, fun i => mark (e i), hmark.comp e.injective, ?_⟩
  intro i
  refine ⟨(hprivate (e i)).1, ?_⟩
  intro j hji
  apply (hprivate (e i)).2 (e j) (e j).property
  exact fun hij => hji (e.injective (Subtype.ext hij))

end TwoPointCorrelations
end MWalksWitnessOrdering

section MWalksWitnessSelection
namespace TwoPointCorrelations

open Finset

noncomputable def freshActiveBefore {n : ℕ} (h : ℕ) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, j < i → z ∉ wordPrimeSupport (word j)

noncomputable def freshActiveAfter {n : ℕ} (h : ℕ) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, i < j → z ∉ wordPrimeSupport (word j)

theorem select_witness_relations {n K h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i))
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ word i → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i) p j →
      ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding)
    (hmark : ∀ i, mark i ∈ wordPrimeSupport (word i))
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j)) :
    ∃ R : Finset (Fin n), K ≤ R.card ∧
      ((∀ i ∈ R, freshActiveBefore h word i) ∨
       (∀ i ∈ R, freshActiveAfter h word i) ∨
       (∀ i ∈ R, attachment i ≤ position i ∧
         ∃ z r j, j < i ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : ℤ) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
           z ∈ wordPrimeSupport (word j)) ∨
       (∀ i ∈ R, position i < attachment i ∧
         ∃ z r j, i < j ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : ℤ) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
           z ∈ wordPrimeSupport (word j))) := by
  classical
  let B : Finset (Fin n) := univ.filter (freshActiveBefore h word)
  let A : Finset (Fin n) := univ.filter (freshActiveAfter h word)
  let C : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ attachment i ≤ position i)
  let D : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ position i < attachment i)
  have hcover : B ∪ A ∪ C ∪ D = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hiB : i ∈ B
    · simp only [mem_union]; tauto
    by_cases hiA : i ∈ A
    · simp only [mem_union]; tauto
    by_cases hi : attachment i ≤ position i
    · have hiC : i ∈ C := mem_filter.mpr ⟨mem_univ _, hiB, hiA, hi⟩
      simp only [mem_union]; tauto
    · have hiD : i ∈ D := mem_filter.mpr ⟨mem_univ _, hiB, hiA, by omega⟩
      simp only [mem_union]; tauto
  have hcount : n ≤ B.card + A.card + C.card + D.card := by
    have hBA := card_union_le B A
    have hBAC := card_union_le (B ∪ A) C
    have hBACD := card_union_le (B ∪ A ∪ C) D
    rw [hcover, card_univ, Fintype.card_fin] at hBACD
    omega
  have hcompare (i : Fin n) (hiB : i ∉ B) (hiA : i ∉ A) :
      ∃ z r, ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
        ¬(z : ℤ) ∣ wordPrimeContribution h (word i) (mark i) 0 r ∧
        (∃ j : Fin n, j < i ∧ z ∈ wordPrimeSupport (word j)) ∧
        (∃ j : Fin n, i < j ∧ z ∈ wordPrimeSupport (word j)) := by
    have hnotactive : ¬ActivePrime h (word i) (mark i) := by
      intro ha
      apply hiB
      exact mem_filter.mpr ⟨mem_univ _, mark i, ha,
        fun j hji => hprivate i j (ne_of_lt hji)⟩
    have hocc := (mem_wordPrimeSupport_iff (mark i) (word i) (hsq i)).mp (hmark i)
    rcases (hminimal i).active_dichotomy_of_squarefree (hsq i) (hcard i) (hsupport i)
      (mark i) hocc with ha | ⟨z, r, hz, hzr, hn⟩
    · exact False.elim (hnotactive ha)
    · refine ⟨z, r, hz, hzr, hn, ?_, ?_⟩
      · by_contra! hj
        exact hiB (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
      · by_contra! hj
        exact hiA (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
  by_cases hB : K ≤ B.card
  · exact ⟨B, hB, Or.inl (fun i hi => (mem_filter.mp hi).2)⟩
  by_cases hA : K ≤ A.card
  · exact ⟨A, hA, Or.inr (Or.inl (fun i hi => (mem_filter.mp hi).2))⟩
  by_cases hC : K ≤ C.card
  · refine ⟨C, hC, Or.inr (Or.inr (Or.inl ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, ⟨j, hji, hzj⟩, _⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hji, hz, hzr, hn, hzj⟩
  · have hD : K ≤ D.card := by omega
    refine ⟨D, hD, Or.inr (Or.inr (Or.inr ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, _, ⟨j, hij, hzj⟩⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hij, hz, hzr, hn, hzj⟩

lemma wordPrimeContribution_zero_of_not_mem (h : ℕ) (w : List SignedStep) (p a b : ℕ)
    (hsq : ∀ t ∈ w, Squarefree t.tuple) (hp : p ∉ wordPrimeSupport w) :
    wordPrimeContribution h w p a b = 0 := by
  classical
  unfold wordPrimeContribution
  apply sum_eq_zero
  intro i _
  have hnot : ¬TuplePrimeAt w p i := fun hpi =>
    hp ((mem_wordPrimeSupport_iff p w hsq).mpr ⟨i, hpi⟩)
  simp only [hnot, ite_false]

lemma ActivePrime.mem_wordPrimeSupport {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) (hsq : ∀ t ∈ w, Squarefree t.tuple) :
    p ∈ wordPrimeSupport w := by
  by_contra hnot
  obtain ⟨c, a, b, _, _, _, _, hnonzero⟩ := hp
  apply hnonzero
  rw [wordPrimeContribution_zero_of_not_mem h w p a b hsq hnot]
  exact dvd_zero _

theorem select_fresh_before_labels {n h : ℕ} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hfresh : ∀ i ∈ R, freshActiveBefore h word i) :
    ∃ z : R → ℕ, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, i.val < j.val → z j ∉ wordPrimeSupport (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, j < i.val → z ∉ wordPrimeSupport (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hij => (hz j).2 i hij⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz j).2 i hij (heq ▸ (hz i).1.mem_wordPrimeSupport (hsq i))
  · exact (hz i).2 j hji (heq.symm ▸ (hz j).1.mem_wordPrimeSupport (hsq j))

theorem select_fresh_after_labels {n h : ℕ} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hfresh : ∀ i ∈ R, freshActiveAfter h word i) :
    ∃ z : R → ℕ, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, j.val < i.val → z j ∉ wordPrimeSupport (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, i.val < j → z ∉ wordPrimeSupport (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hji => (hz j).2 i hji⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz i).2 j hij (heq.symm ▸ (hz j).1.mem_wordPrimeSupport (hsq j))
  · exact (hz j).2 i hji (heq ▸ (hz i).1.mem_wordPrimeSupport (hsq i))

lemma shared_prime_ne_private {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j : Fin n} (hij : i ≠ j) {z : ℕ}
    (hi : z ∈ wordPrimeSupport (word i)) (hj : z ∈ wordPrimeSupport (word j)) :
    ∀ k, z ≠ mark k := by
  intro k heq
  by_cases hki : k = i
  · subst k
    exact hprivate i j hij.symm (heq ▸ hj)
  · exact hprivate k i (fun heq => hki heq.symm) (heq ▸ hi)

lemma earlier_comparison_excludes_later {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j k : Fin n} (hji : j < i) (hik : i < k) (hpos : attachment k ≤ position k) :
    mark k ∉ wordPrimeSupport (word i) ∧ mark k ∉ wordPrimeSupport (word j) ∧
      ∀ v ∈ Ico (attachment j) (attachment i), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_lt hik), hprivate k j (ne_of_lt (hji.trans hik)), ?_⟩
  intro v hv heq
  have hle := horder hik.le
  have hv' := (mem_Ico.mp hv).2
  omega

lemma later_comparison_excludes_earlier {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    {i j k : Fin n} (hij : i < j) (hki : k < i) (hpos : position k < attachment k) :
    mark k ∉ wordPrimeSupport (word i) ∧ mark k ∉ wordPrimeSupport (word j) ∧
      ∀ v ∈ Ico (attachment i) (attachment j), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_gt hki), hprivate k j (ne_of_gt (hki.trans hij)), ?_⟩
  intro v hv heq
  have hle := horder hki.le
  have hv' := (mem_Ico.mp hv).1
  omega

lemma PositiveWord.comparison_relation {h p ri rj : ℕ} {xi xj : ℤ}
    {wi wj : List SignedStep} (hi : PositiveWord h xi wi) (hj : PositiveWord h xj wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : ℤ) ∣ (xi + wordDisplacement h (wi.take ri)) -
      (xj + wordDisplacement h (wj.take rj)) :=
  (hi.tuplePrime_departure hpi).sub (hj.tuplePrime_departure hpj)

lemma wordPrimeContribution_zero_of_avoids (h : ℕ) (w : List SignedStep) (p a b : ℕ)
    (hp : ∀ i ∈ Ico a b, ¬TuplePrimeAt w p i) :
    wordPrimeContribution h w p a b = 0 := by
  classical
  unfold wordPrimeContribution
  apply sum_eq_zero
  intro i hi
  simp only [hp i hi, ite_false]

lemma wordPrimeContribution_zero_of_unique_position (h : ℕ) (w : List SignedStep)
    (p a b position : ℕ) (hunique : ∀ i, TuplePrimeAt w p i → i = position)
    (hposition : ∀ i ∈ Ico a b, i ≠ position) :
    wordPrimeContribution h w p a b = 0 := by
  apply wordPrimeContribution_zero_of_avoids
  intro i hi hpi
  exact hposition i hi (hunique i hpi)

lemma PositiveWord.main_comparison_relation {h p ai aj ri rj : ℕ} {x : ℤ}
    {main wi wj : List SignedStep} (haji : aj ≤ ai)
    (hi : PositiveWord h (x + wordDisplacement h (main.take ai)) wi)
    (hj : PositiveWord h (x + wordDisplacement h (main.take aj)) wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : ℤ) ∣ intervalDisplacement (wordStepDisplacement h main) aj ai +
      wordDisplacement h (wi.take ri) - wordDisplacement h (wj.take rj) := by
  have hr := hi.comparison_relation hj hpi hpj
  rw [intervalDisplacement_eq_sub _ haji]
  simp only [wordDisplacement_take] at hr ⊢
  convert hr using 1
  ring

lemma earlier_comparison_private_contribution {n h : ℕ}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hji : j < i) (hpos : attachment i ≤ position i)
    (ri rj : ℕ) :
    wordPrimeContribution h main (mark i) (attachment j) (attachment i) +
      wordPrimeContribution h (word i) (mark i) 0 ri -
      wordPrimeContribution h (word j) (mark i) 0 rj =
      wordPrimeContribution h (word i) (mark i) 0 ri := by
  have hm : wordPrimeContribution h main (mark i) (attachment j) (attachment i) = 0 := by
    apply wordPrimeContribution_zero_of_unique_position h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).2
    omega
  have hjzero := wordPrimeContribution_zero_of_not_mem h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_lt hji))
  rw [hm, hjzero]
  ring

lemma later_comparison_private_contribution {n h : ℕ}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ wordPrimeSupport (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hij : i < j) (hpos : position i < attachment i)
    (ri rj : ℕ) :
    wordPrimeContribution h main (mark i) (attachment i) (attachment j) +
      wordPrimeContribution h (word j) (mark i) 0 rj -
      wordPrimeContribution h (word i) (mark i) 0 ri =
      -wordPrimeContribution h (word i) (mark i) 0 ri := by
  have hm : wordPrimeContribution h main (mark i) (attachment i) (attachment j) = 0 := by
    apply wordPrimeContribution_zero_of_unique_position h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).1
    omega
  have hjzero := wordPrimeContribution_zero_of_not_mem h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_gt hij))
  rw [hm, hjzero]
  ring

end TwoPointCorrelations
end MWalksWitnessSelection

section MBoundsLabeledPrimeWords
namespace TwoPointCorrelations

open Finset

structure LabeledPrimeWord (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def Realizes (w : LabeledPrimeWord ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple

def monomial (w : LabeledPrimeWord ι) (h : ℕ) (i : Fin w.word.length) : PrimeMonomial ι where
  coefficient := (if (w.word[i.val]'i.isLt).forward then 1 else -1) * (h : ℤ) * (w.word[i.val]'i.isLt).padding
  labels := w.labels i

omit [DecidableEq ι] in
lemma monomial_eval (w : LabeledPrimeWord ι) (h : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (i : Fin w.word.length) :
    (w.monomial h i).eval (fun j => (value j : ℤ)) = wordStepDisplacement h w.word i := by
  rw [wordStepDisplacement_getElem h w.word i i.isLt]
  unfold monomial PrimeMonomial.eval SignedStep.displacement
  rw [← Nat.cast_prod, hw i]

omit [DecidableEq ι] in
lemma label_iff_occurrence (w : LabeledPrimeWord ι) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (i : Fin w.word.length) :
    y ∈ w.labels i ↔ TuplePrimeAt w.word (value y) i := by
  rw [tuplePrimeAt_iff_getElem w.word (value y) i i.isLt, ← hw i]
  constructor
  · intro hy
    exact ⟨hprime y, Finset.dvd_prod_of_mem value hy⟩
  · rintro ⟨_, hy⟩
    obtain ⟨j, hj, hyj⟩ := ((hprime y).prime.dvd_finsetProd_iff value).mp hy
    have heq := hinj ((Nat.prime_dvd_prime_iff_eq (hprime y) (hprime j)).mp hyj)
    exact heq.symm ▸ hj

def intervalRelation (w : LabeledPrimeWord ι) (h a b : ℕ) (i : Fin w.word.length) : PrimeMonomial ι :=
  if a ≤ i.val ∧ i.val < b then w.monomial h i else ⟨0, ∅⟩

lemma intervalRelation_support (w : LabeledPrimeWord ι) (h a b : ℕ) (y : ι) :
    y ∈ primeRelationSupport (w.intervalRelation h a b) ↔
      ∃ i : Fin w.word.length, a ≤ i.val ∧ i.val < b ∧ y ∈ w.labels i := by
  simp only [primeRelationSupport, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hab : a ≤ i.val ∧ i.val < b
    · exact ⟨i, hab.1, hab.2, by simpa only [intervalRelation, ite_eq_left hab, monomial] using hi⟩
    · simp only [intervalRelation, ite_eq_right hab, notMem_empty] at hi
  · rintro ⟨i, hai, hib, hi⟩
    exact ⟨i, by simpa only [intervalRelation, ite_eq_left (And.intro hai hib), monomial] using hi⟩

end LabeledPrimeWord

lemma sum_fin_interval (n a b : ℕ) (D : ℕ → ℤ) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then D i.val else 0) = ∑ i ∈ Ico a b, D i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if a ≤ i ∧ i < b then D i else 0) n]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma intervalRelation_eval (w : LabeledPrimeWord ι) (h a b : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) :
    primeRelationEval (w.intervalRelation h a b) (fun j => (value j : ℤ)) =
      intervalDisplacement (wordStepDisplacement h w.word) a b := by
  unfold primeRelationEval
  have ht (i : Fin w.word.length) :
      (w.intervalRelation h a b i).eval (fun j => (value j : ℤ)) =
        if a ≤ i.val ∧ i.val < b then wordStepDisplacement h w.word i.val else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [intervalRelation, ite_eq_left hi]
      exact w.monomial_eval h value hw i
    · simp only [intervalRelation, ite_eq_right hi, PrimeMonomial.eval, zero_mul]
  simp_rw [ht]
  exact sum_fin_interval _ _ _ _ hb

lemma intervalRelation_contribution (w : LabeledPrimeWord ι) (h a b : ℕ)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) (y : ι) :
    primeRelationContribution (w.intervalRelation h a b) y (fun j => (value j : ℤ)) =
      wordPrimeContribution h w.word (value y) a b := by
  classical
  unfold primeRelationContribution
  have ht (i : Fin w.word.length) :
      (if y ∈ (w.intervalRelation h a b i).labels
        then (w.intervalRelation h a b i).eval (fun j => (value j : ℤ)) else 0) =
      if a ≤ i.val ∧ i.val < b then
        (if TuplePrimeAt w.word (value y) i.val then wordStepDisplacement h w.word i.val else 0)
      else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [intervalRelation, ite_eq_left hi, monomial]
      by_cases hy : y ∈ w.labels i
      · have hp := (w.label_iff_occurrence value hinj hprime hw y i).mp hy
        simp only [hy, hp, ite_true]
        exact w.monomial_eval h value hw i
      · have hp : ¬TuplePrimeAt w.word (value y) i.val := fun hp =>
          hy ((w.label_iff_occurrence value hinj hprime hw y i).mpr hp)
        simp only [hy, hp, ite_false]
    · simp only [intervalRelation, ite_eq_right hi, notMem_empty, ite_false]
  simp_rw [ht]
  unfold wordPrimeContribution
  exact sum_fin_interval w.word.length a b
    (fun i => if TuplePrimeAt w.word (value y) i then wordStepDisplacement h w.word i else 0) hb

end LabeledPrimeWord

end TwoPointCorrelations
end MBoundsLabeledPrimeWords

section MWalksWordRelations
namespace TwoPointCorrelations

open Finset

variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]

def relationAdd (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) : τ ⊕ σ → PrimeMonomial ι :=
  Sum.elim m n

def relationNeg (m : τ → PrimeMonomial ι) (t : τ) : PrimeMonomial ι :=
  ⟨-(m t).coefficient, (m t).labels⟩

omit [DecidableEq ι] in
lemma relationAdd_eval (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) (x : ι → ℤ) :
    primeRelationEval (relationAdd m n) x = primeRelationEval m x + primeRelationEval n x := by
  simp [primeRelationEval, relationAdd, Fintype.sum_sum_type]

omit [DecidableEq ι] in
lemma relationNeg_eval (m : τ → PrimeMonomial ι) (x : ι → ℤ) :
    primeRelationEval (relationNeg m) x = -primeRelationEval m x := by
  simp [primeRelationEval, relationNeg, PrimeMonomial.eval]

lemma relationAdd_contribution (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι)
    (y : ι) (x : ι → ℤ) :
    primeRelationContribution (relationAdd m n) y x =
      primeRelationContribution m y x + primeRelationContribution n y x := by
  simp only [primeRelationContribution, relationAdd, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1

lemma relationNeg_contribution (m : τ → PrimeMonomial ι) (y : ι) (x : ι → ℤ) :
    primeRelationContribution (relationNeg m) y x = -primeRelationContribution m y x := by
  unfold primeRelationContribution
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ht : y ∈ (m t).labels <;> simp [relationNeg, PrimeMonomial.eval, ht]

lemma relationAdd_support (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) :
    primeRelationSupport (relationAdd m n) = primeRelationSupport m ∪ primeRelationSupport n := by
  ext y
  simp [primeRelationSupport, relationAdd, Sum.exists]

lemma relationNeg_support (m : τ → PrimeMonomial ι) :
    primeRelationSupport (relationNeg m) = primeRelationSupport m := rfl

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma occurrence_has_label (w : LabeledPrimeWord ι) (value : ι → ℕ)
    (hprime : ∀ j, (value j).Prime) (hw : w.Realizes value)
    (p : ℕ) (i : Fin w.word.length) (hp : TuplePrimeAt w.word p i) :
    ∃ c ∈ w.labels i, value c = p := by
  rw [tuplePrimeAt_iff_getElem w.word p i i.isLt, ← hw i] at hp
  obtain ⟨c, hc, hpc⟩ := (hp.1.prime.dvd_finsetProd_iff value).mp hp.2
  exact ⟨c, hc, ((Nat.prime_dvd_prime_iff_eq hp.1 (hprime c)).mp hpc).symm⟩

lemma intervalRelation_not_mem (w : LabeledPrimeWord ι) (h a b : ℕ)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι)
    (hno : ∀ r, a ≤ r → r < b → ¬TuplePrimeAt w.word (value y) r) :
    y ∉ primeRelationSupport (w.intervalRelation h a b) := by
  intro hy
  obtain ⟨r, har, hrb, hyr⟩ := (w.intervalRelation_support h a b y).mp hy
  exact hno r har hrb ((w.label_iff_occurrence value hinj hprime hw y r).mp hyr)

end LabeledPrimeWord

def comparisonRelation {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h aj ai ri rj : ℕ) :=
  relationAdd (main.intervalRelation h aj ai)
    (relationAdd (wi.intervalRelation h 0 ri) (relationNeg (wj.intervalRelation h 0 rj)))

lemma comparisonRelation_eval {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) :
    primeRelationEval (comparisonRelation main wi wj h aj ai ri rj) (fun j => (value j : ℤ)) =
      intervalDisplacement (wordStepDisplacement h main.word) aj ai +
        wordDisplacement h (wi.word.take ri) - wordDisplacement h (wj.word.take rj) := by
  rw [comparisonRelation, relationAdd_eval, relationAdd_eval, relationNeg_eval,
    main.intervalRelation_eval h aj ai value hm hai,
    wi.intervalRelation_eval h 0 ri value hi hri, wj.intervalRelation_eval h 0 rj value hj hrj]
  simp only [intervalDisplacement, Nat.Ico_zero_eq_range, wordDisplacement_take]
  ring

lemma comparisonRelation_contribution {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) (y : ι) :
    primeRelationContribution (comparisonRelation main wi wj h aj ai ri rj) y
        (fun j => (value j : ℤ)) =
      wordPrimeContribution h main.word (value y) aj ai +
        wordPrimeContribution h wi.word (value y) 0 ri -
        wordPrimeContribution h wj.word (value y) 0 rj := by
  rw [comparisonRelation, relationAdd_contribution, relationAdd_contribution, relationNeg_contribution,
    main.intervalRelation_contribution h aj ai value hinj hprime hm hai y,
    wi.intervalRelation_contribution h 0 ri value hinj hprime hi hri y,
    wj.intervalRelation_contribution h 0 rj value hinj hprime hj hrj y]
  ring

lemma comparisonRelation_not_mem {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value) (y : ι)
    (hmain : ∀ r, aj ≤ r → r < ai → ¬TuplePrimeAt main.word (value y) r)
    (hwi : ∀ r, ¬TuplePrimeAt wi.word (value y) r)
    (hwj : ∀ r, ¬TuplePrimeAt wj.word (value y) r) :
    y ∉ primeRelationSupport (comparisonRelation main wi wj h aj ai ri rj) := by
  rw [comparisonRelation, relationAdd_support, relationAdd_support, relationNeg_support]
  simp only [mem_union, not_or]
  exact ⟨main.intervalRelation_not_mem h aj ai value hinj hprime hm y hmain,
    wi.intervalRelation_not_mem h 0 ri value hinj hprime hi y (fun r _ _ => hwi r),
    wj.intervalRelation_not_mem h 0 rj value hinj hprime hj y (fun r _ _ => hwj r)⟩

lemma comparisonRelation_event {ι : Type*} [DecidableEq ι]
    (main wi wj : LabeledPrimeWord ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (haji : aj ≤ ai) (x : ℤ) (selected control : ι)
    (hwi : PositiveWord h (x + wordDisplacement h (main.word.take ai)) wi.word)
    (hwj : PositiveWord h (x + wordDisplacement h (main.word.take aj)) wj.word)
    (hci : TuplePrimeAt wi.word (value control) ri)
    (hcj : TuplePrimeAt wj.word (value control) rj)
    (hnonzero : ¬(value control : ℤ) ∣
      wordPrimeContribution h main.word (value selected) aj ai +
        wordPrimeContribution h wi.word (value selected) 0 ri -
        wordPrimeContribution h wj.word (value selected) 0 rj) :
    primeRelationEvent (comparisonRelation main wi wj h aj ai ri rj) selected control
      (fun j => (value j : ℤ)) := by
  constructor
  · rw [comparisonRelation_eval main wi wj h aj ai ri rj value hm hi hj hai
      hci.index_lt.le hcj.index_lt.le]
    exact hwi.main_comparison_relation haji hwj hci hcj
  · apply primeRelation_coefficient_nondegenerate
    rw [comparisonRelation_contribution main wi wj h aj ai ri rj value hinj hprime hm hi hj
      hai hci.index_lt.le hcj.index_lt.le selected]
    exact hnonzero

end TwoPointCorrelations
end MWalksWordRelations

section MBoundsComparisonRelationSelection
namespace TwoPointCorrelations

open Finset

theorem select_earlier_comparison_relations {n h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, partner i < i.val)
    (ri rj prime : R → ℕ) (hpos : ∀ i : R, attachment i ≤ position i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : ℤ) ∣
      wordPrimeContribution h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        primeRelationEvent
          (comparisonRelation main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i))
          (mark i) (control i) (fun z => (value z : ℤ))) ∧
      ∀ i j : R, i.val < j.val →
        mark j ∉ primeRelationSupport
          (comparisonRelation main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).occurrence_has_label value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply shared_prime_ne_private (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_gt (hpartner i))
    · exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply comparisonRelation_event main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (hbound i) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive i) (hpositive (partner i))
        (by simpa only [hcontrol i] using hocc i)
        (by simpa only [hcontrol i] using hocc' i)
      rw [earlier_comparison_private_contribution main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hij
    have he := earlier_comparison_excludes_later (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hij (hpos j)
    constructor
    · apply comparisonRelation_not_mem main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.1 ((mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.2.1 ((mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)

theorem select_later_comparison_relations {n h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, i.val < partner i)
    (ri rj prime : R → ℕ) (hpos : ∀ i : R, position i < attachment i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : ℤ) ∣
      wordPrimeContribution h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        primeRelationEvent
          (comparisonRelation main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i))
          (mark i) (control i) (fun z => (value z : ℤ))) ∧
      ∀ i j : R, j.val < i.val →
        mark j ∉ primeRelationSupport
          (comparisonRelation main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).occurrence_has_label value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply shared_prime_ne_private (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_lt (hpartner i))
    · exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply comparisonRelation_event main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (hbound (partner i)) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive (partner i)) (hpositive i)
        (by simpa only [hcontrol i] using hocc' i)
        (by simpa only [hcontrol i] using hocc i)
      rw [later_comparison_private_contribution main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      rw [dvd_neg]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hji
    have he := later_comparison_excludes_earlier (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hji (hpos j)
    constructor
    · apply comparisonRelation_not_mem main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.2.1 ((mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.1 ((mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)

end TwoPointCorrelations
end MBoundsComparisonRelationSelection

section MBoundsInternalRelationSelection
namespace TwoPointCorrelations

open Finset

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

theorem active_relation_with_control (w : LabeledPrimeWord ι) (h : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (hy : ActivePrime h w.word (value y)) :
    ∃ c a b r, c ≠ y ∧ a ≤ b ∧ b ≤ w.word.length ∧
      TuplePrimeAt w.word (value c) r ∧
      primeRelationEvent (w.intervalRelation h a b) y c (fun j => (value j : ℤ)) := by
  obtain ⟨p, a, b, hpy, hab, hb, ⟨r, hpr⟩, hdiv, hnonzero⟩ := hy.distinct_controller
  obtain ⟨c, _, hc⟩ := w.occurrence_has_label value hprime hw p ⟨r, hpr.index_lt⟩ hpr
  refine ⟨c, a, b, r, ?_, hab, hb, ?_, ?_, ?_⟩
  · intro heq
    exact hpy (by simpa only [heq] using hc.symm)
  · simpa only [hc] using hpr
  · rw [w.intervalRelation_eval h a b value hw hb]
    change (value c : ℤ) ∣ _
    simpa only [hc] using hdiv
  · apply primeRelation_coefficient_nondegenerate
    rw [w.intervalRelation_contribution h a b value hinj hprime hw hb y]
    change ¬(value c : ℤ) ∣ _
    simpa only [hc] using hnonzero

end LabeledPrimeWord

theorem select_internal_relations {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq ι] (word : κ → LabeledPrimeWord ι) (h : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (active : κ → ℕ) (hactive : ∀ i, ActivePrime h (word i).word (active i))
    (hfresh : ∀ i j, i < j → active j ∉ wordPrimeSupport (word i).word) :
    ∃ selected control : κ → ι, ∃ left right : κ → ℕ,
      Function.Injective selected ∧
      (∀ i, value (selected i) = active i) ∧
      (∀ i, control i ≠ selected i ∧ left i ≤ right i ∧ right i ≤ (word i).word.length ∧
        primeRelationEvent ((word i).intervalRelation h (left i) (right i))
          (selected i) (control i) (fun j => (value j : ℤ))) ∧
      ∀ i j, i < j →
        selected j ∉ primeRelationSupport ((word i).intervalRelation h (left i) (right i)) ∧
          control i ≠ selected j := by
  classical
  have hsel (i : κ) : ∃ y : ι, value y = active i := by
    have hm := (hactive i).mem_wordPrimeSupport (hsq i)
    obtain ⟨r, hr⟩ := (mem_wordPrimeSupport_iff _ _ (hsq i)).mp hm
    obtain ⟨y, _, hy⟩ := (word i).occurrence_has_label value hprime (hw i) (active i)
      ⟨r, hr.index_lt⟩ hr
    exact ⟨y, hy⟩
  choose selected hselected using hsel
  have hrel (i : κ) := (word i).active_relation_with_control h value hinj hprime (hw i)
    (selected i) (by simpa only [hselected i] using hactive i)
  choose control left right occurrence hc hl hr hocc hevent using hrel
  refine ⟨selected, control, left, right, ?_, hselected,
    (fun i => ⟨hc i, hl i, hr i, hevent i⟩), ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · apply hfresh i j hij'
      rw [← hselected j, ← hij, hselected i]
      exact (hactive i).mem_wordPrimeSupport (hsq i)
    · apply hfresh j i hji'
      rw [← hselected i, hij, hselected j]
      exact (hactive j).mem_wordPrimeSupport (hsq j)
  · intro i j hij
    have hnot : ∀ r, ¬TuplePrimeAt (word i).word (value (selected j)) r := by
      intro r hpr
      apply hfresh i j hij
      rw [← hselected j]
      exact (mem_wordPrimeSupport_iff _ _ (hsq i)).mpr ⟨r, hpr⟩
    refine ⟨(word i).intervalRelation_not_mem h (left i) (right i) value hinj hprime
      (hw i) (selected j) (fun r _ _ => hnot r), ?_⟩
    intro heq
    exact hnot (occurrence i) (by simpa only [← heq] using hocc i)

end TwoPointCorrelations
end MBoundsInternalRelationSelection

section MBoundsRelationReindex
namespace TwoPointCorrelations

open Finset

variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]

omit [DecidableEq ι] in
lemma primeRelationEval_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (x : ι → ℤ) :
    primeRelationEval n x = primeRelationEval m x := by
  unfold primeRelationEval
  rw [← e.sum_comp (fun i => (n i).eval x)]
  exact sum_congr rfl (fun i _ => by rw [hm])

lemma primeRelationCoefficient_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (y : ι) (x : ι → ℤ) :
    primeRelationCoefficient n y x = primeRelationCoefficient m y x := by
  unfold primeRelationCoefficient
  rw [← e.sum_comp (fun i => (n i).coefficientAt y x)]
  exact sum_congr rfl (fun i _ => by rw [hm])

lemma primeRelationSupport_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) :
    primeRelationSupport n = primeRelationSupport m := by
  ext y
  simp only [primeRelationSupport, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, by simpa only [hm] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa only [hm] using hi⟩

lemma primeRelationEvent_reindex (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i)
    (selected control : ι) (x : ι → ℤ) :
    primeRelationEvent n selected control x ↔ primeRelationEvent m selected control x := by
  unfold primeRelationEvent
  rw [primeRelationEval_reindex e m n hm, primeRelationCoefficient_reindex e m n hm]

end TwoPointCorrelations
end MBoundsRelationReindex

section MWalksColumnRankRelations
namespace TwoPointCorrelations

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

noncomputable def integerColumnDeparture (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (z : α) : ℤ :=
  ∑ a ∈ range n, if label a = z then t a else 0

lemma integerColumnDeparture_cast (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (z : α) :
    (integerColumnDeparture label t n z : ℝ) =
      formalDeparture label (fun a => (t a : ℝ)) n z := by
  classical
  simp [integerColumnDeparture, formalDeparture, Pi.basisFun_apply, Pi.single_apply, eq_comm]

lemma integerColumnDeparture_eval (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (value : α → ℤ) :
    (∑ z, integerColumnDeparture label t n z * value z) =
      ∑ a ∈ range n, t a * value (label a) := by
  classical
  simp only [integerColumnDeparture, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul, eq_comm]

noncomputable def columnDifference (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) (z : α) : ℤ :=
  integerColumnDeparture label t (left i) z - integerColumnDeparture label t (right i) z

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_cast (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) :
    (fun z => (columnDifference label t left right i z : ℝ)) =
      formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i) := by
  funext z
  simp only [columnDifference, Int.cast_sub, integerColumnDeparture_cast, Pi.sub_apply]

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_eval (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) (value : α → ℤ) :
    (∑ z, columnDifference label t left right i z * value z) =
      (∑ a ∈ range (left i), t a * value (label a)) -
        ∑ a ∈ range (right i), t a * value (label a) := by
  simp only [columnDifference, sub_mul, sum_sub_distrib, integerColumnDeparture_eval]

omit [Fintype ρ] [DecidableEq ρ] in

theorem column_congruence_of_departure_divisibilities (h : ℕ) (word : List SignedStep)
    (base : ℤ) (label : ℕ → α) (t : ℕ → ℤ) (value : α → ℕ)
    (hstep : ∀ a < word.length, wordStepDisplacement h word a = t a * (value (label a) : ℤ))
    (left right : ρ → ℕ) (control : ρ → α)
    (hleft : ∀ i, left i ≤ word.length) (hright : ∀ i, right i ≤ word.length)
    (hlit : ∀ i, (value (control i) : ℤ) ∣ base + wordDisplacement h (word.take (left i)))
    (hrit : ∀ i, (value (control i) : ℤ) ∣ base + wordDisplacement h (word.take (right i)))
    (i : ρ) :
    (value (control i) : ℤ) ∣ ∑ z, columnDifference label t left right i z * (value z : ℤ) := by
  have heval (n : ℕ) (hn : n ≤ word.length) : wordDisplacement h (word.take n) =
      ∑ a ∈ range n, t a * (value (label a) : ℤ) := by
    rw [wordDisplacement_take]
    exact sum_congr rfl (fun a ha => hstep a ((mem_range.mp ha).trans_le hn))
  have hd := dvd_sub (hlit i) (hrit i)
  rw [add_sub_add_left_eq_sub, heval _ (hleft i), heval _ (hright i)] at hd
  simpa only [columnDifference_eval] using hd

end TwoPointCorrelations
end MWalksColumnRankRelations

section MWalksColumnCoefficientBounds
namespace TwoPointCorrelations

open Finset Matrix

namespace SignedStep

end SignedStep

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

lemma integerColumnDeparture_abs_sum_le (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) :
    (∑ z, |integerColumnDeparture label t n z|) ≤ ∑ a ∈ range n, |t a| := by
  calc
    _ ≤ ∑ z, ∑ a ∈ range n, |if label a = z then t a else 0| := by
      apply sum_le_sum
      intro z _
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp only [apply_ite abs, abs_zero]
      simp [eq_comm]

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_abs_sum_le (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) :
    (∑ z, |columnDifference label t left right i z|) ≤
      (∑ a ∈ range (left i), |t a|) + ∑ a ∈ range (right i), |t a| := by
  calc
    _ ≤ ∑ z, (|integerColumnDeparture label t (left i) z| +
          |integerColumnDeparture label t (right i) z|) := by
      apply sum_le_sum
      intro z _
      simpa only [columnDifference, sub_eq_add_neg, abs_neg] using
        abs_add_le (integerColumnDeparture label t (left i) z)
          (-integerColumnDeparture label t (right i) z)
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (integerColumnDeparture_abs_sum_le label t (left i))
      (integerColumnDeparture_abs_sum_le label t (right i))

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_abs_sum_le_uniform (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (N T : ℕ)
    (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (i : ρ) :
    (∑ z, |columnDifference label t left right i z|) ≤ (2 * N * T : ℕ) := by
  have hprefix (n : ℕ) (hn : n ≤ N) : (∑ a ∈ range n, |t a|) ≤ (N * T : ℕ) := by
    calc
      _ ≤ ∑ _a ∈ range n, (T : ℤ) :=
        sum_le_sum (fun a ha => ht a ((mem_range.mp ha).trans_le hn))
      _ = (n : ℤ) * T := by simp
      _ ≤ (N : ℤ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
      _ = _ := by simp
  have h := (columnDifference_abs_sum_le label t left right i).trans
    (add_le_add (hprefix _ (hl i)) (hprefix _ (hr i)))
  convert h using 1
  push_cast
  ring

omit [DecidableEq ρ] in
lemma abs_primeDifference_le (P : Finset ℕ) (Q : ℕ) (hQ : ∀ p ∈ P, p ≤ Q)
    (w : ρ → α → ℤ) (pivot : ρ → α) (hp : Function.Injective pivot)
    (B : ℕ) (hrow : ∀ i, (∑ z, |w i z|) ≤ (B : ℤ))
    (y z : ρ → P) (i : ρ) :
    |primeDifference P (fun i j => w i (pivot j)) y z i| ≤ (B * Q : ℕ) := by
  have hdelta (j : ρ) : |((y j).val : ℤ) - ((z j).val : ℤ)| ≤ (Q : ℤ) := by
    have hy : ((y j).val : ℤ) ≤ Q := by exact_mod_cast hQ _ (y j).property
    have hz : ((z j).val : ℤ) ≤ Q := by exact_mod_cast hQ _ (z j).property
    have hy0 : (0 : ℤ) ≤ (y j).val := Nat.cast_nonneg _
    have hz0 : (0 : ℤ) ≤ (z j).val := Nat.cast_nonneg _
    exact abs_le.mpr (by constructor <;> omega)
  have hpivot : (∑ j, |w i (pivot j)|) ≤ (B : ℤ) := by
    calc
      _ = ∑ a ∈ univ.image pivot, |w i a| := (sum_image (fun _ _ _ _ h => hp h)).symm
      _ ≤ ∑ a, |w i a| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hrow i
  change |∑ j, w i (pivot j) * (((y j).val : ℤ) - ((z j).val : ℤ))| ≤ _
  calc
    _ ≤ ∑ j, |w i (pivot j) * (((y j).val : ℤ) - ((z j).val : ℤ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w i (pivot j)| * (Q : ℤ) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdelta j) (abs_nonneg _)
    _ = (∑ j, |w i (pivot j)|) * Q := (sum_mul univ _ _).symm
    _ ≤ (B : ℤ) * Q := mul_le_mul_of_nonneg_right hpivot (Nat.cast_nonneg _)
    _ = _ := by simp

omit [DecidableEq ρ] in
lemma primeDifference_natAbs_le (P : Finset ℕ) (Q : ℕ) (hQ : ∀ p ∈ P, p ≤ Q)
    (w : ρ → α → ℤ) (pivot : ρ → α) (hp : Function.Injective pivot)
    (B : ℕ) (hrow : ∀ i, (∑ z, |w i z|) ≤ (B : ℤ))
    (y z : ρ → P) (i : ρ) :
    (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ B * Q := by
  have h := abs_primeDifference_le P Q hQ w pivot hp B hrow y z i
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

end TwoPointCorrelations
end MWalksColumnCoefficientBounds

section MWalksHighRankColumns
namespace TwoPointCorrelations

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem full_coordinate_prime_rank_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣ ∑ z, w i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  classical
  rw [FiniteLaw.probability, independent_average_three control pivot hc hp hdisjoint]
  apply (FiniteLaw.average_mono _ (g := fun _ =>
    Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ)) ?_).trans_eq
      (FiniteLaw.average_const _ _)
  intro base
  let base' : α → ℤ := fun z =>
    if hz : z ∈ outsideCoordinates control pivot then ((base ⟨z, hz⟩).val : ℤ) else 0
  have h := split_coordinate_prime_rank_bound P hP μ w control pivot hc hp hdisjoint
    hdet base' M a ha hatom hsize
  dsimp only at h
  convert h using 1
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext c
  unfold FiniteLaw.probability
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext y
  congr 1
  apply propext
  have heq := coordinateAssignment_integer control pivot hc hp hdisjoint
    (fun p : P => (p.val : ℤ)) base c y
  simp_rw [show ∀ i,
      (coordinateAssignment control pivot hc hp hdisjoint base c y (control i)) = c i from
    fun i => coordinateAssignment_index control pivot hc hp hdisjoint base c y (Sum.inl i)]
  exact Iff.of_eq (congrArg (fun x : α → ℤ =>
    ∀ i, ((c i).val : ℤ) ∣ ∑ z, w i z * x z) heq)

theorem independent_pairs_prime_rank_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim (fun i z => (w i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i))))
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ pivot : ρ → α, Function.Injective pivot →
      (∀ i j, pivot i ≠ control j) → ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣ ∑ z, w i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  obtain ⟨hc, pivot, hp, hd, hdet⟩ := integral_independent_pairs_disjoint_minor w control hind
  exact full_coordinate_prime_rank_bound P hP μ w control pivot hc hp hd hdet M a ha hatom
    (hsize pivot hp hd)

end TwoPointCorrelations
end MWalksHighRankColumns

section MWalksHighRankWordEvents
namespace TwoPointCorrelations

open Finset

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem column_difference_rank_probability
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → ℤ) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (hQ : ∀ p ∈ P, p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣
        ∑ z, columnDifference label t left right i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * N * T * Q) : ℝ))) ^ Fintype.card ρ) := by
  have hind' : LinearIndependent ℝ (Sum.elim
      (fun i z => (columnDifference label t left right i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i))) := by
    have heq : (fun i z => (columnDifference label t left right i z : ℝ)) =
        (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
          formalDeparture label (fun a => (t a : ℝ)) (right i)) := by
      funext i
      exact columnDifference_cast label t left right i
    rw [heq]
    exact hind
  apply independent_pairs_prime_rank_bound P hP μ
    (columnDifference label t left right) control hind' (2 * N * T * Q) a ha hatom
  intro pivot hp _ y z i
  exact primeDifference_natAbs_le P Q hQ (columnDifference label t left right)
    pivot hp (2 * N * T) (columnDifference_abs_sum_le_uniform label t left right N T hl hr ht) y z i

theorem high_rank_column_event_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → ℤ) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (hQ : ∀ p ∈ P, p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (h : ℕ) (word : (α → P) → List SignedStep) (base : (α → P) → ℤ)
    (E : (α → P) → Prop)
    (hstep : ∀ x, E x → ∀ j < (word x).length,
      wordStepDisplacement h (word x) j = t j * ((x (label j)).val : ℤ))
    (hleft : ∀ x, E x → ∀ i, left i ≤ (word x).length)
    (hright : ∀ x, E x → ∀ i, right i ≤ (word x).length)
    (hlit : ∀ x, E x → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h ((word x).take (left i)))
    (hrit : ∀ x, E x → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h ((word x).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * N * T * Q) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hE (x : α → P) (hx : E x) : ∀ i, ((x (control i)).val : ℤ) ∣
      ∑ z, columnDifference label t left right i z * ((x z).val : ℤ) :=
    column_congruence_of_departure_divisibilities h (word x) (base x) label t
      (fun z => (x z).val) (hstep x hx) left right control (hleft x hx) (hright x hx)
      (hlit x hx) (hrit x hx)
  apply le_trans ?_ (column_difference_rank_probability P hP μ label t left right control
    hind N T Q hl hr ht hQ a ha hatom)
  unfold FiniteLaw.probability
  apply FiniteLaw.average_mono
  intro x
  by_cases hx : E x
  · simp [hx, hE x hx]
  · simp only [hx, ite_false]
    split_ifs <;> norm_num

end TwoPointCorrelations
end MWalksHighRankWordEvents

end DyadicChowlaOai007
