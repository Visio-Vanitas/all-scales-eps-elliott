import Conjectures.Erdos.EpsOai007WordwiseTrace.Graph
import Conjectures.Erdos.EpsOai007WordwiseTrace.OriginAverage
import Conjectures.Erdos.EpsOai007WordwiseTrace.WordComparison

namespace EpsOai007Trace

open Finset DyadicChowlaOai007.TwoPointCorrelations
open EpsOai007Trace.Graph (reverseWalk)
open scoped Classical

noncomputable section

def signedStep : Step ≃ SignedStep where
  toFun s := ⟨s.1, s.2.1, s.2.2⟩
  invFun s := (s.forward, s.tuple, s.padding)
  left_inv := by rintro ⟨f, d, q⟩; rfl
  right_inv := by rintro ⟨f, d, q⟩; rfl

@[simp] theorem signedStep_tuple (s : Step) : (signedStep s).tuple = s.2.1 := rfl

@[simp] theorem signedStep_padding (s : Step) : (signedStep s).padding = s.2.2 := rfl

@[simp] theorem signedStep_displacement (G : Graph) (s : Step) :
    (signedStep s).displacement G.h = G.displacement s := rfl

theorem map_reverseWalk (w : List Step) :
    (reverseWalk w).map signedStep = reverseWord (w.map signedStep) := by
  simp only [reverseWalk, reverseWord, List.map_reverse, List.map_map]
  rfl

theorem positiveWord_iff_offsets (h : ℕ) (n : ℤ) (w : List SignedStep) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      w[i].divisor ∣ n + wordDisplacement h (w.take i.val) := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    simp only [positiveWord_cons, ih, List.length_cons, Fin.forall_fin_succ, Fin.val_zero,
      List.take_zero, wordDisplacement_nil, add_zero,
      Fin.val_succ, List.take_succ_cons, wordDisplacement_cons, add_assoc]
    rfl

private theorem tuplePrimeAt_map_iff (w : List Step) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt (w.map signedStep) p i ↔ p.Prime ∧ p ∣ (w[i]'hi).2.1 := by
  have hmi : i < (w.map signedStep).length := by simpa using hi
  simp [TuplePrimeAt, List.getElem?_eq_getElem hmi]

private theorem signed_subword {v : List SignedStep} {w : List Step} (h : v <:+: w.map signedStep) :
    ∃ u, u <:+: w ∧ v = u.map signedStep := by
  refine ⟨v.map signedStep.symm, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using h.map signedStep.symm
  · simp [List.map_map, Function.comp_def]

namespace Graph.Admissible

variable {G : Graph} {A W : ℝ} (H : G.Admissible A W)
include H

theorem pair_primeFactors_subset {j : ℕ} {e : ℕ × ℕ} (he : e ∈ G.binPairs j) :
    e.1.primeFactors ⊆ G.P ∧ e.2.primeFactors ⊆ G.Q :=
  ⟨(H.D_factors (pair_members he).1).2.1, (H.padding_factors (pair_members he).2).2⟩

theorem pair_product_squarefree {j : ℕ} {e : ℕ × ℕ} (he : e ∈ G.binPairs j) :
    Squarefree (e.1 * e.2) := by
  have hd := (H.D_factors (pair_members he).1).1
  have hq := (H.padding_factors (pair_members he).2).1
  have hcop := (Nat.disjoint_primeFactors hd.ne_zero hq.ne_zero).mp
    (H.disjoint_P_Q.mono (H.pair_primeFactors_subset he).1 (H.pair_primeFactors_subset he).2)
  exact (Nat.squarefree_mul hcop).mpr ⟨hd, hq⟩

theorem pair_dvd_period {j : ℕ} {e : ℕ × ℕ} (he : e ∈ G.binPairs j) :
    e.1 * e.2 ∣ padProd (G.P ∪ G.Q) := by
  have hsq := H.pair_product_squarefree he
  have hd := (H.D_factors (pair_members he).1).1
  have hq := (H.padding_factors (pair_members he).2).1
  rw [← Nat.prod_primeFactors_of_squarefree hsq, padProd, Nat.primeFactors_mul hd.ne_zero hq.ne_zero]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (union_subset_union (H.pair_primeFactors_subset he).1 (H.pair_primeFactors_subset he).2)

theorem prime_coprime_h {p : ℕ} (hp : p ∈ G.P ∪ G.Q) : p.Coprime G.h :=
  (Nat.coprime_mul_iff_right.mp (H.coprime p (by simpa only [union_comm] using hp))).2

private theorem intervals_iff {j : ℕ} {w : List Step} (hs : ∀ s ∈ w, s.2 ∈ G.binPairs j) :
    (∀ p ∈ G.P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
      p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ↔ TuplePrimeIntervals (w.map signedStep) := by
  constructor
  · intro h p i j' k hij hjk hk hi hp
    have hkw : k < w.length := by simpa using hk
    have hjw : j' < w.length := lt_of_le_of_lt hjk hkw
    have hiw : i < w.length := lt_of_le_of_lt hij hjw
    have hi' := (tuplePrimeAt_map_iff w p i hiw).mp hi
    have hp' := (tuplePrimeAt_map_iff w p k hkw).mp hp
    have hem := hs w[i] (List.getElem_mem hiw)
    have hpP := (H.pair_primeFactors_subset hem).1
      (Nat.mem_primeFactors.mpr ⟨hi'.1, hi'.2, (H.D_factors (pair_members hem).1).1.ne_zero⟩)
    exact (tuplePrimeAt_map_iff w p j' hjw).mpr ⟨hi'.1, h p hpP ⟨i, hiw⟩ ⟨j', hjw⟩
      ⟨k, hkw⟩ hij hjk hi'.2 hp'.2⟩
  · intro h p hp i j' k hij hjk hi hk
    have hpr := H.P_prime hp
    have hres := h p i.val j'.val k.val hij hjk (by simp)
      ((tuplePrimeAt_map_iff w p i.val i.isLt).mpr ⟨hpr, hi⟩)
      ((tuplePrimeAt_map_iff w p k.val k.isLt).mpr ⟨hpr, hk⟩)
    exact ((tuplePrimeAt_map_iff w p j'.val j'.isLt).mp hres).2

omit H in
private theorem map_wordDisplacement (w : List Step) :
    wordDisplacement G.h (w.map signedStep) = (w.map G.displacement).sum := by
  simp [wordDisplacement, List.map_map, Function.comp_def]

theorem forwardProhibited_iff {j : ℕ} {w : List Step} (hs : ∀ s ∈ w, s.2 ∈ G.binPairs j) :
    G.forwardProhibited w ↔ ForwardProhibited G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ G.binPairs j) (w.map signedStep) := by
  have hmem : ∀ a ∈ w.map signedStep, (a.tuple, a.padding) ∈ G.binPairs j := by
    intro a ha
    obtain ⟨s, hsw, rfl⟩ := List.mem_map.mp ha
    exact hs s hsw
  have hchain : (w.map signedStep).IsChain (fun a b => a.tuple ≠ b.tuple) ↔
      ∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1 := by
    simp [List.isChain_iff_getElem]
  have hdisp (a : ℕ) : wordDisplacement G.h ((w.map signedStep).drop a) =
      ((w.drop a).map G.displacement).sum := by
    rw [← List.map_drop]
    exact map_wordDisplacement (G := G) _
  constructor
  · rintro ⟨hlen, hslen, hc, hi, first, last, hf, hl, p, hp, hn, a, ha, hal, hdvd⟩
    have hpf := Nat.mem_primeFactors.mp hp
    have hhead : (w.map signedStep)[0]? = some (signedStep first) := by
      rw [← List.head?_eq_getElem?]
      simp [hf]
    have hlast : (w.map signedStep)[(w.map signedStep).length - 1]? = some (signedStep last) := by
      rw [← List.getLast?_eq_getElem?]
      simp [hl]
    refine ⟨by simpa using hlen, by simpa using hslen, hmem, hchain.mpr hc, (H.intervals_iff hs).mp hi,
      p, ⟨hpf.1, signedStep first, hhead, hpf.2.1⟩, ?_, a, ha, by simpa using hal, ?_⟩
    · rintro ⟨_, s, he, hdiv⟩
      have hs' : s = signedStep last := Option.some.inj (he.symm.trans hlast)
      exact hn (by simpa only [hs', signedStep_tuple] using hdiv)
    · rwa [hdisp]
  · rintro ⟨hlen, hslen, _, hc, hi, p, ⟨hp, fst, hf, hfd⟩, hn, a, ha, hal, hdiv⟩
    have hlen' : 3 ≤ w.length := by simpa using hlen
    have hlast_lt : w.length - 1 < w.length := by omega
    let first := signedStep.symm fst
    let last := w[w.length - 1]'hlast_lt
    have hf' : w.head? = some first := by
      have hp' := congrArg (Option.map signedStep.symm) hf
      simpa [← List.head?_eq_getElem?, List.head?_map, Option.map_map, Function.comp_def] using hp'
    have hl' : w.getLast? = some last := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]
    have hlast : (w.map signedStep)[(w.map signedStep).length - 1]? = some (signedStep last) := by
      rw [← List.getLast?_eq_getElem?]
      simp [hl']
    have hfirst_mem := List.mem_iff_getElem?.mpr ⟨0, by simpa [List.head?_eq_getElem?] using hf'⟩
    have hd0 := (H.D_factors (pair_members (hs _ hfirst_mem)).1).1.ne_zero
    refine ⟨hlen', by simpa using hslen, hchain.mp hc, (H.intervals_iff hs).mpr hi,
      first, last, hf', hl', p, Nat.mem_primeFactors.mpr ⟨hp, hfd, hd0⟩,
      fun hd => hn ⟨hp, signedStep last, hlast, hd⟩, a, ha, by simpa using hal, ?_⟩
    rw [hdisp] at hdiv
    exact hdiv

omit H in
private theorem supply_of_infix {j : ℕ} {v w : List Step}
    (hs : ∀ s ∈ w, s.2 ∈ G.binPairs j) (hv : v <:+: w) :
    (∀ s ∈ v, s.2 ∈ G.binPairs j) ∧ ∀ s ∈ reverseWalk v, s.2 ∈ G.binPairs j := by
  refine ⟨fun s h => hs s (hv.subset h), ?_⟩
  intro s h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  exact hs u (hv.subset (List.mem_reverse.mp hu))

theorem rare_iff {j : ℕ} {n : ℤ} : G.rare j n ↔
    ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) n := by
  have hpositive (w : List Step) : PositiveWord G.h n (w.map signedStep) ↔
      ∀ i : Fin w.length, ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣
        n + ((w.take i.val).map G.displacement).sum := by
    rw [positiveWord_iff_offsets]
    constructor
    · intro hw i
      have hi : i.val < (w.map signedStep).length := by simp
      have he := hw ⟨i.val, hi⟩
      change ((w.map signedStep)[i.val]'hi).divisor ∣ n +
        wordDisplacement G.h ((w.map signedStep).take i.val) at he
      rw [List.getElem_map, ← List.map_take, map_wordDisplacement] at he
      simpa only [Fin.getElem_fin, SignedStep.divisor, signedStep_tuple, signedStep_padding, Nat.cast_mul, mul_comm] using he
    · intro hw i
      have hi : i.val < w.length := by simpa using i.isLt
      change ((w.map signedStep)[i.val]'i.isLt).divisor ∣ n + wordDisplacement G.h ((w.map signedStep).take i.val)
      rw [List.getElem_map, ← List.map_take, map_wordDisplacement]
      simpa only [Fin.getElem_fin, SignedStep.divisor, signedStep_tuple, signedStep_padding, Nat.cast_mul, mul_comm] using hw ⟨i.val, hi⟩
  constructor
  · rintro ⟨w, hw, hmin, hsites⟩
    have hs (s : Step) (hsw : s ∈ w) : s.2 ∈ G.binPairs j := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsw
      exact (hsites ⟨i, hi⟩).1
    refine ⟨w.map signedStep, (hpositive w).mpr (fun i => (hsites i).2),
      (H.forwardProhibited_iff hs).mp hw, ?_⟩
    intro v hv hvlen hvp
    rcases hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := signed_subword hv
      exact (hmin u hu (by simpa using hvlen)).1
        ((H.forwardProhibited_iff (supply_of_infix hs hu).1).mpr hvp)
    · rw [← map_reverseWalk] at hv
      obtain ⟨u, hu, rfl⟩ := signed_subword hv
      have hrev : reverseWalk u <:+: w := by
        simpa [reverseWalk, List.map_map, Function.comp_def, ← List.map_reverse] using
          hu.reverse.map (fun s : Step => (!s.1, s.2))
      have hrr : reverseWalk (reverseWalk u) = u := by
        simp [reverseWalk, ← List.map_reverse, List.map_map, Function.comp_def]
      have hu' : u.length < w.length := by simpa using hvlen
      have hh := (hmin _ hrev (by simpa [reverseWalk] using hu')).2
      rw [hrr] at hh
      apply hh
      exact (H.forwardProhibited_iff (hrr ▸ (supply_of_infix hs hrev).2)).mpr hvp
  · rintro ⟨v, hp, hvp, hvmin⟩
    let w := v.map signedStep.symm
    have hw : w.map signedStep = v := by simp [w, List.map_map, Function.comp_def]
    rw [← hw] at hp hvp hvmin
    have hs (s : Step) (hu : s ∈ w) : s.2 ∈ G.binPairs j :=
      hvp.2.2.1 _ (List.mem_map.mpr ⟨s, hu, rfl⟩)
    refine ⟨w, (H.forwardProhibited_iff hs).mpr hvp, ?_,
      fun i => ⟨hs w[i] (List.getElem_mem i.isLt), (hpositive w).mp hp i⟩⟩
    intro u hu huLen
    have hus := supply_of_infix hs hu
    refine ⟨fun h => hvmin _ (Or.inl (hu.map signedStep)) (by simpa using huLen)
      ((H.forwardProhibited_iff hus.1).mp h), ?_⟩
    intro h
    have hrev : (reverseWalk u).map signedStep <:+: reverseWord (w.map signedStep) := by
      have hvw : reverseWalk u <:+: reverseWalk w := hu.reverse.map (fun s : Step => (!s.1, s.2))
      simpa only [map_reverseWalk] using hvw.map signedStep
    exact hvmin _ (Or.inr hrev) (by simpa [reverseWalk] using huLen)
      ((H.forwardProhibited_iff hus.2).mp h)

end Graph.Admissible

theorem displacement_scaled (h : ℕ) (a : SignedStep) :
    a.displacement h = (h : ℤ) * a.displacement 1 := by
  unfold SignedStep.displacement
  push_cast
  ring

theorem wordDisplacement_scaled (h : ℕ) (w : List SignedStep) :
    wordDisplacement h w = (h : ℤ) * wordDisplacement 1 w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [wordDisplacement_cons, displacement_scaled h a, ih, mul_add]

namespace Graph

variable (G : Graph)

def period : ℕ := padProd (G.P ∪ G.Q)

theorem padding_dvd_period {q : ℕ} (hq : q ∈ G.paddings) : q ∣ G.period := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
  exact Finset.prod_dvd_prod_of_subset _ _ _ ((mem_powerset.mp hs).trans subset_union_right)

def modelWeight (j h : ℕ) : SignedStep → ℤ → ℝ :=
  maskedSignedIntegerWeight G.paddings actualPaddingCoefficient (G.eligible j)
    (actualPaddingVertex G.Q) (fun d => centeredTuple d.primeFactors) G.L G.K
    (fun _ => actualPaddingDegreeCut G.Q G.L) h
    (fun n => ¬ProhibitedSite h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) n)

namespace Admissible

variable {G} {A W : ℝ} (H : G.Admissible A W)
include H

theorem period_pos : 0 < G.period := by
  apply Finset.prod_pos
  intro p hp
  exact ((mem_union.mp hp).elim H.P_prime fun hq => (H.Q_mem hq).2.1).pos

theorem actualDegree_scaled {n m : ℤ} (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) :
    actualPaddingDegree G.Q n = actualPaddingDegree G.Q m := by
  unfold actualPaddingDegree
  apply congrArg (fun s : Finset ℕ => s.card)
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hp
  have hp' : p ∈ G.P ∪ G.Q := Finset.mem_union_right _ hp
  have hpd : p ∣ G.period := Finset.dvd_prod_of_mem _ hp'
  exact dvd_scaled_iff hpd (H.prime_coprime_h hp') hn

theorem center_scaled {d : ℕ} (hd : d ∈ G.D) {n m : ℤ}
    (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) : centered d n = centered d m := by
  unfold centered
  apply prod_congr rfl
  intro p hp
  have hp' : p ∈ G.P ∪ G.Q := mem_union_left _ ((H.D_factors hd).2.1 hp)
  have hpd : p ∣ G.period := Finset.dvd_prod_of_mem _ hp'
  simp only [dvd_scaled_iff hpd (H.prime_coprime_h hp') hn]

private theorem positiveWord_scaled {j : ℕ} {w : List SignedStep}
    (hs : ∀ a ∈ w, (a.tuple, a.padding) ∈ G.binPairs j) {n m : ℤ}
    (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) :
    PositiveWord G.h n w ↔ PositiveWord 1 m w := by
  induction w generalizing n m with
  | nil => simp
  | cons a w ih =>
    have ha := hs a (List.mem_cons_self ..)
    have hd := H.pair_dvd_period ha
    have hc := H.period_coprime.of_dvd_left hd
    have he : a.divisor ∣ n ↔ a.divisor ∣ m := by
      simpa only [SignedStep.divisor, Nat.cast_mul, mul_comm] using dvd_scaled_iff hd hc hn
    have hnext : Int.ModEq (G.period : ℤ) (n + a.displacement G.h)
        ((G.h : ℤ) * (m + a.displacement 1)) := by
      rw [mul_add, ← displacement_scaled]
      exact hn.add (Int.ModEq.refl _)
    simpa only [positiveWord_cons] using and_congr he
      (ih (fun s h => hs s (List.mem_cons_of_mem _ h)) hnext)

private theorem forwardProhibited_scaled (j : ℕ) (w : List SignedStep) :
    ForwardProhibited G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) w ↔
    ForwardProhibited 1 ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) w := by
  have hc (hs : ∀ a ∈ w, (a.tuple, a.padding) ∈ G.binPairs j)
      (p : ℕ) (hp : TuplePrimeAt w p 0) : IsCoprime (p : ℤ) (G.h : ℤ) := by
    obtain ⟨hp, a, ha, hdiv⟩ := hp
    have hd := hs a (List.mem_iff_getElem?.mpr ⟨0, ha⟩)
    have hpD := Nat.mem_primeFactors.mpr ⟨hp, hdiv, (H.D_factors (pair_members hd).1).1.ne_zero⟩
    exact (H.prime_coprime_h (mem_union_left _ ((H.pair_primeFactors_subset hd).1 hpD))).isCoprime
  constructor
  · rintro ⟨hm, hl, hs, hchain, hin, p, hp, hn, a, ha, hal, hd⟩
    refine ⟨hm, hl, hs, hchain, hin, p, hp, hn, a, ha, hal, ?_⟩
    rw [wordDisplacement_scaled] at hd
    exact (hc hs p hp).dvd_of_dvd_mul_left hd
  · rintro ⟨hm, hl, hs, hchain, hin, p, hp, hn, a, ha, hal, hd⟩
    exact ⟨hm, hl, hs, hchain, hin, p, hp, hn, a, ha, hal,
      (wordDisplacement_scaled _ _).symm ▸ dvd_mul_of_dvd_right hd _⟩

theorem prohibitedSite_scaled (j : ℕ) {n m : ℤ}
    (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) :
    ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) n ↔
    ProhibitedSite 1 ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) m := by
  constructor
  · rintro ⟨w, hw, hp, hmin⟩
    exact ⟨w, (H.positiveWord_scaled hp.2.2.1 hn).mp hw,
      (H.forwardProhibited_scaled j w).mp hp,
      fun u hu hlen hf => hmin u hu hlen ((H.forwardProhibited_scaled j u).mpr hf)⟩
  · rintro ⟨w, hw, hp, hmin⟩
    exact ⟨w, (H.positiveWord_scaled hp.2.2.1 hn).mpr hw,
      (H.forwardProhibited_scaled j w).mpr hp,
      fun u hu hlen hf => hmin u hu hlen ((H.forwardProhibited_scaled j u).mp hf)⟩

theorem modelWeight_scaled {j : ℕ} {a : SignedStep} (ha : (a.tuple, a.padding) ∈ G.binPairs j)
    {n m : ℤ} (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) :
    G.modelWeight j G.h a n = G.modelWeight j 1 a m := by
  have hnat (q : ℕ) (hq : q ∈ G.paddings) := G.padding_dvd_period hq
  have hdvd (q : ℕ) (hq : q ∈ G.paddings) {x y : ℤ}
      (hxy : Int.ModEq (G.period : ℤ) x ((G.h : ℤ) * y)) : (q : ℤ) ∣ x ↔ (q : ℤ) ∣ y :=
    dvd_scaled_iff (hnat q hq) (H.period_coprime.of_dvd_left (hnat q hq)) hxy
  have hvertex {x y : ℤ} (hxy : Int.ModEq (G.period : ℤ) x ((G.h : ℤ) * y)) :
      actualPaddingVertex G.Q x = actualPaddingVertex G.Q y := by
    simp only [actualPaddingVertex, actualPaddingWeight, H.actualDegree_scaled hxy]
  have hkeep {x y : ℤ} (hxy : Int.ModEq (G.period : ℤ) x ((G.h : ℤ) * y)) :
      integerEdgeKeep G.paddings actualPaddingCoefficient (G.eligible j a.tuple)
        (actualPaddingVertex G.Q) G.L G.K (actualPaddingDegreeCut G.Q G.L) x ↔
      integerEdgeKeep G.paddings actualPaddingCoefficient (G.eligible j a.tuple)
        (actualPaddingVertex G.Q) G.L G.K (actualPaddingDegreeCut G.Q G.L) y := by
    unfold integerEdgeKeep paddingDensity
    have hdens : (∑ q ∈ G.paddings, if G.eligible j a.tuple q ∧ (q : ℤ) ∣ x
        then actualPaddingCoefficient q else 0) =
        ∑ q ∈ G.paddings, if G.eligible j a.tuple q ∧ (q : ℤ) ∣ y
        then actualPaddingCoefficient q else 0 := by
      apply sum_congr rfl
      intro q hq
      simp only [hdvd q hq hxy]
    simp only [hdens, hvertex hxy, actualPaddingDegreeCut, H.actualDegree_scaled hxy]
  have hn' : Int.ModEq (G.period : ℤ) (n + a.displacement G.h)
      ((G.h : ℤ) * (m + a.displacement 1)) := by
    rw [mul_add, ← displacement_scaled]
    exact hn.add (Int.ModEq.refl _)
  have hcenter {x y : ℤ} (hxy : Int.ModEq (G.period : ℤ) x ((G.h : ℤ) * y)) :
      centeredTuple a.tuple.primeFactors x = centeredTuple a.tuple.primeFactors y :=
    H.center_scaled (pair_members ha).1 hxy
  have hq : a.padding ∈ G.paddings := (pair_members ha).2
  have hdir {x y x' y' : ℤ} (hx : Int.ModEq (G.period : ℤ) x ((G.h : ℤ) * y))
      (hy : Int.ModEq (G.period : ℤ) x' ((G.h : ℤ) * y'))
      (hxs : x' = x + ((G.h * a.padding * a.tuple : ℕ) : ℤ))
      (hys : y' = y + ((1 * a.padding * a.tuple : ℕ) : ℤ)) :
      directedIntegerEdge G.paddings actualPaddingCoefficient (G.eligible j a.tuple)
        (actualPaddingVertex G.Q) (centeredTuple a.tuple.primeFactors) G.L G.K
        (actualPaddingDegreeCut G.Q G.L) G.h a.tuple a.padding x x' =
      directedIntegerEdge G.paddings actualPaddingCoefficient (G.eligible j a.tuple)
        (actualPaddingVertex G.Q) (centeredTuple a.tuple.primeFactors) G.L G.K
        (actualPaddingDegreeCut G.Q G.L) 1 a.tuple a.padding y y' := by
    simp only [directedIntegerEdge, hq, iff_true_intro hxs, iff_true_intro hys, true_and, hvertex hx, hvertex hy,
      hcenter hx, hkeep hx, hkeep hy, hdvd _ hq hx]
  dsimp only [modelWeight, maskedSignedIntegerWeight, vertexIndicator, signedIntegerWeight]
  simp only [H.prohibitedSite_scaled j hn, H.prohibitedSite_scaled j hn']
  cases hb : a.forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hdir hn' hn (by simp [SignedStep.displacement, hb, Nat.cast_mul])
      (by simp [SignedStep.displacement, hb, Nat.cast_mul])]
    split_ifs <;> rfl
  · simp only [↓reduceIte]
    rw [hdir hn hn' (by simp [SignedStep.displacement, hb, Nat.cast_mul])
      (by simp [SignedStep.displacement, hb, Nat.cast_mul])]
    split_ifs <;> rfl

theorem modelWalk_scaled {j : ℕ} {w : List SignedStep}
    (hs : ∀ a ∈ w, (a.tuple, a.padding) ∈ G.binPairs j) {n m : ℤ}
    (hn : Int.ModEq (G.period : ℤ) n ((G.h : ℤ) * m)) :
    scalarWalkProduct G.h (G.modelWeight j G.h) n w =
    scalarWalkProduct 1 (G.modelWeight j 1) m w := by
  induction w generalizing n m with
  | nil => rfl
  | cons a w ih =>
    have hnext : Int.ModEq (G.period : ℤ) (n + a.displacement G.h)
        ((G.h : ℤ) * (m + a.displacement 1)) := by
      rw [mul_add, ← displacement_scaled]
      exact hn.add (Int.ModEq.refl _)
    simp only [scalarWalkProduct, H.modelWeight_scaled (hs _ (List.mem_cons_self ..)) hn,
      ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) hnext]

end Admissible
end Graph

end

end EpsOai007Trace
