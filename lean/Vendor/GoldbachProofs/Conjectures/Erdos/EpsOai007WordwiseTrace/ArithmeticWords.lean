import Conjectures.Erdos.EpsOai007WordwiseTrace.ModelTrace
import Conjectures.Erdos.EpsOai007WordwiseTrace.WordExpansion

namespace EpsOai007Trace

open Finset DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem primeProduct_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℤ) :
    ((padProd s : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ s, (p : ℤ) ∣ n := by
  unfold padProd
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hP := hs p (mem_insert_self _ _)
    have hS (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hP (hS q hq)).mpr fun he => hp (he ▸ hq)
    rw [prod_insert hp, Nat.cast_mul]
    constructor
    · intro hm q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact (dvd_mul_right (q : ℤ) _).trans hm
      · exact (ih hS).mp ((dvd_mul_left _ (p : ℤ)).trans hm) q hq
    · intro hm
      exact hc.isCoprime.mul_dvd (hm p (mem_insert_self _ _))
        ((ih hS).mpr fun q hq => hm q (mem_insert_of_mem hq))

namespace Graph

variable (G : Graph)

def letter {j : ℕ} : G.Letter j → SignedStep :=
  Sum.elim (fun e => ⟨true, e.val.1, e.val.2⟩) (fun e => ⟨false, e.val.1, e.val.2⟩)

def letterLabel {j : ℕ} : G.Letter j → ↥G.D := Sum.elim G.label G.label

abbrev State := ↥G.D × Fin G.M

abbrev WalkState := ↥G.D × ℤ

def blockEmbed (x : G.State) : G.WalkState := (x.1, (x.2.val : ℤ))

theorem blockEmbed_injective : Function.Injective G.blockEmbed := by
  intro x y h
  have h₁ : x.1 = y.1 := congrArg (fun z : G.WalkState => z.1) h
  have h₂ : (x.2.val : ℤ) = (y.2.val : ℤ) := congrArg (fun z : G.WalkState => z.2) h
  exact Prod.ext h₁ (Fin.ext (by exact_mod_cast h₂))

def next {j : ℕ} (e : G.Letter j) (x : G.WalkState) : G.WalkState :=
  (G.letterLabel e, x.2 + (G.letter e).displacement G.h)

def site (t : ℕ) (x : G.WalkState) : ℤ := (t : ℤ) + x.2 + 1

def stepGate {j : ℕ} (t : ℕ) (e : G.Letter j) (x : G.WalkState) : Prop :=
  x.1 ≠ G.letterLabel e ∧
    Int.ModEq (G.l : ℤ) (G.site t x +
      (if (G.letter e).forward then 0 else (G.letter e).displacement G.h))
      (G.b * (G.letter e).padding * (G.letter e).tuple)

def walkGate {j : ℕ} (t : ℕ) : List (G.Letter j) → G.WalkState → Prop
  | [], _ => True
  | e :: w, x => G.stepGate t e x ∧ walkGate t w (G.next e x)

def physicalWeight (j t : ℕ) (e : G.Letter j) (x : G.WalkState) : ℝ :=
  if G.stepGate t e x then G.modelWeight j G.h (G.letter e) (G.site t x) else 0

theorem letter_mem {j : ℕ} (e : G.Letter j) :
    ((G.letter e).tuple, (G.letter e).padding) ∈ G.binPairs j := by
  cases e with
  | inl s => exact s.property
  | inr s => exact s.property

theorem letter_injective {j : ℕ} : Function.Injective (G.letter (j := j)) := by
  intro e e' he
  cases e <;> cases e' <;> simp only [letter, Sum.elim_inl, Sum.elim_inr, SignedStep.mk.injEq] at he
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext he.2.1 he.2.2))
  · cases he.1
  · cases he.1
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext he.2.1 he.2.2))

theorem letterLabel_val {j : ℕ} (e : G.Letter j) : (G.letterLabel e).val = (G.letter e).tuple := by
  cases e <;> rfl

theorem site_next {j t : ℕ} (e : G.Letter j) (x : G.WalkState) :
    G.site t (G.next e x) = G.site t x + (G.letter e).displacement G.h := by
  unfold site next
  dsimp only
  ring

theorem wordEnd_site {j : ℕ} (w : List (G.Letter j)) (x : G.WalkState) :
    (wordEnd G.next w x).2 = x.2 + wordDisplacement G.h (w.map G.letter) := by
  induction w generalizing x with
  | nil => simp [wordEnd]
  | cons e w ih => simp [wordEnd, ih, next, add_assoc]

theorem wordWeight_scalar {j t : ℕ} (w : List (G.Letter j)) (x : G.WalkState) :
    wordWeight G.next (G.physicalWeight j t) w x =
      if G.walkGate t w x then scalarWalkProduct G.h (G.modelWeight j G.h)
        (G.site t x) (w.map G.letter) else 0 := by
  induction w generalizing x with
  | nil => simp [wordWeight, walkGate, scalarWalkProduct]
  | cons e w ih =>
    rw [wordWeight, physicalWeight, ih, site_next]
    by_cases h₁ : G.stepGate t e x <;> by_cases h₂ : G.walkGate t w (G.next e x) <;>
      simp [walkGate, scalarWalkProduct, h₁, h₂]

theorem walkGate_congr {j t r : ℕ} (ht : Int.ModEq (G.l : ℤ) (t : ℤ) (r : ℤ))
    (w : List (G.Letter j)) (x : G.WalkState) : G.walkGate t w x ↔ G.walkGate r w x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    have hsite : Int.ModEq (G.l : ℤ) (G.site t x) (G.site r x) :=
      (ht.add (Int.ModEq.refl _)).add (Int.ModEq.refl _)
    have he := hsite.add (Int.ModEq.refl (if (G.letter e).forward then 0 else (G.letter e).displacement G.h))
    exact and_congr (and_congr_right fun _ => ⟨fun h => he.symm.trans h, fun h => he.trans h⟩) (ih _)

theorem walkGate_chain {j t : ℕ} {w : List (G.Letter j)} {x : G.WalkState}
    (hw : G.walkGate t w x) : (w.map G.letter).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have haux (w : List (G.Letter j)) (x : G.WalkState) (hw : G.walkGate t w x) :
      (x.1.val :: (w.map G.letter).map SignedStep.tuple).IsChain (· ≠ ·) := by
    induction w generalizing x with
    | nil => simp
    | cons e w ih =>
      have hh := ih (G.next e x) hw.2
      have ht : x.1.val ≠ (G.letter e).tuple := by
        rw [← letterLabel_val]
        exact fun h => hw.1.1 (Subtype.ext h)
      apply List.IsChain.cons_cons ht
      simpa only [next, letterLabel_val] using hh
  have hx : ((w.map G.letter).map SignedStep.tuple).IsChain (fun a b => a ≠ b) :=
    (haux w x hw).tail
  exact (List.isChain_map _).mp hx

namespace Admissible

variable {G} {A W : ℝ} (H : G.Admissible A W)
include H

omit H in
theorem degree_eq_actual (Q : Finset ℕ) (n : ℤ) : actualPaddingDegree Q n = degree Q n := rfl

theorem density_eq_paddingDensity (j d : ℕ) (n : ℤ) :
    G.density j d n = paddingDensity G.paddings actualPaddingCoefficient (G.eligible j d)
      (actualPaddingVertex G.Q) n := by
  have hc (q : Finset ℕ) (hq : q ∈ G.Q.powerset) : ∀ p ∈ q, Nat.Prime p :=
    fun _ hp => (H.Q_mem (mem_powerset.mp hq hp)).2.1
  have hfactors (q : Finset ℕ) (hq : q ∈ G.Q.powerset) : (padProd q).primeFactors = q :=
    Nat.primeFactors_prod (hc q hq)
  have hinj : Set.InjOn padProd (G.Q.powerset : Set (Finset ℕ)) := by
    intro q hq r hr he
    simpa only [hfactors q hq, hfactors r hr] using congrArg Nat.primeFactors he
  unfold Graph.density paddingDensity
  rw [actualPaddingVertex_sq, Graph.paddings, sum_image hinj, sum_div]
  rw [← Finset.sum_coe_sort G.Q.powerset (fun q : Finset ℕ =>
    (if G.eligible j d (padProd q) ∧ (padProd q : ℤ) ∣ n
      then actualPaddingCoefficient (padProd q) else 0) / actualPaddingWeight G.Q n)]
  apply sum_congr rfl
  intro q _
  have he : G.eligible j d (padProd q.val) ∧ ((padProd q.val : ℕ) : ℤ) ∣ n ↔
      (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧
        (j : ℝ) * G.η ≤ Real.log ((padProd q.val * d : ℕ) : ℝ) ∧
          Real.log ((padProd q.val * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * G.η := by
    rw [primeProduct_dvd_iff _ (hc _ q.property), Graph.eligible, Nat.mul_comm d]
    exact and_comm
  simp only [he, actualPaddingCoefficient, hfactors q.val q.property, actualPaddingWeight, degree_eq_actual]
  split_ifs <;> simp

theorem forwardWeight_eq {j d q : ℕ} (he : (d, q) ∈ G.binPairs j) (n : ℤ) :
    G.modelWeight j G.h ⟨true, d, q⟩ n =
      if (q : ℤ) ∣ n ∧ G.keep j d n ∧ G.keep j d (n + (G.h * q * d : ℕ)) then
        G.L * paddingWeight q * centered d n /
          Real.sqrt (G.siteWeight n * G.siteWeight (n + (G.h * q * d : ℕ))) else 0 := by
  let m := n + ((G.h * q * d : ℕ) : ℤ)
  have hm : n + (SignedStep.mk true d q).displacement G.h = m := by
    simp [m, SignedStep.displacement, Nat.cast_mul]
  have hkeep (z : ℤ) : G.keep j d z ↔
      integerEdgeKeep G.paddings actualPaddingCoefficient (G.eligible j d) (actualPaddingVertex G.Q)
        G.L G.K (actualPaddingDegreeCut G.Q G.L) z ∧
      ¬ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) z := by
    unfold Graph.keep integerEdgeKeep
    rw [H.density_eq_paddingDensity, H.rare_iff]
    simp only [actualPaddingDegreeCut, degree_eq_actual]
    tauto
  have hs (z : ℤ) : actualPaddingVertex G.Q z = Real.sqrt (G.siteWeight z) := by
    simp only [actualPaddingVertex, actualPaddingWeight, degree_eq_actual, Graph.siteWeight]
  have hs' : Real.sqrt (G.siteWeight n * G.siteWeight m) =
      actualPaddingVertex G.Q n * actualPaddingVertex G.Q m := by
    rw [hs n, hs m, Real.sqrt_mul (by unfold Graph.siteWeight; positivity)]
  have hq := (pair_members he).2
  have hel := (mem_filter.mp he).2.2
  change _ = if (q : ℤ) ∣ n ∧ G.keep j d n ∧ G.keep j d m then
    G.L * paddingWeight q * centered d n / Real.sqrt (G.siteWeight n * G.siteWeight m) else 0
  simp only [modelWeight, maskedSignedIntegerWeight, signedIntegerWeight, vertexIndicator,
    hm, directedIntegerEdge, hq, hel, ↓reduceIte, true_and, hs', propext (hkeep n), propext (hkeep m)]
  have hm' : m = n + ((G.h * q * d : ℕ) : ℤ) := rfl
  simp only [iff_true_intro hm', true_and]
  by_cases h₁ : ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) n <;>
    by_cases h₂ : ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) m <;>
    simp only [h₁, h₂, centered, centeredTuple, paddingWeight, actualPaddingCoefficient, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, and_true, false_and, and_false]

private theorem forwardEdge_model {j t : ℕ} (e : ↥(G.binPairs j)) (i i' : Fin G.M) :
    G.forwardEdge j t e i i' =
      if t + i'.val + 1 = (t + i.val + 1) + G.h * e.val.2 * e.val.1 ∧
        Int.ModEq (G.l : ℤ) ((t + i.val + 1 : ℕ) : ℤ) (G.b * e.val.2 * e.val.1)
      then (G.modelWeight j G.h ⟨true, e.val.1, e.val.2⟩ (t + i.val + 1 : ℕ) : ℂ) else 0 := by
  let n := t + i.val + 1
  let n' := t + i'.val + 1
  let u := G.h * e.val.2 * e.val.1
  change (if n' = n + u ∧ e.val.2 ∣ n ∧ Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * e.val.2 * e.val.1) ∧
    G.keep j e.val.1 (n : ℤ) ∧ G.keep j e.val.1 (n' : ℤ)
    then ((G.L * paddingWeight e.val.2 * centered e.val.1 (n : ℤ) /
      Real.sqrt (G.siteWeight (n : ℤ) * G.siteWeight (n' : ℤ)) : ℝ) : ℂ) else 0) =
    if n' = n + u ∧ Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * e.val.2 * e.val.1) then
      (G.modelWeight j G.h ⟨true, e.val.1, e.val.2⟩ (n : ℤ) : ℂ) else 0
  by_cases hu : n' = n + u
  · by_cases hc : Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * e.val.2 * e.val.1)
    · simp only [hu, hc, true_and, ↓reduceIte, H.forwardWeight_eq e.property, Int.natCast_dvd_natCast,
        Nat.cast_add, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero]
      split_ifs <;> rfl
    · simp [hu, hc]
  · simp [hu]

set_option maxHeartbeats 1000000 in
theorem letterMatrix_eq {j t : ℕ} (e : G.Letter j) :
    G.letterMatrix j t e = stepMatrix G.blockEmbed G.next (G.physicalWeight j t) e := by
  funext x y
  cases e with
  | inl e =>
    let u := G.h * e.val.2 * e.val.1
    let n := t + x.2.val + 1
    let n' := t + y.2.val + 1
    have hd : (G.letter (Sum.inl e)).displacement G.h = (u : ℤ) := by
      simp [letter, SignedStep.displacement, u, Nat.cast_mul]
    have hg : ((x.2.val : ℤ) + (u : ℤ) = (y.2.val : ℤ)) ↔ n' = n + u := by
      have he : ((x.2.val : ℤ) + (u : ℤ) = (y.2.val : ℤ)) ↔ x.2.val + u = y.2.val := by exact_mod_cast Iff.rfl
      rw [he]
      dsimp [n, n']
      omega
    have he : G.next (Sum.inl e) (G.blockEmbed x) = G.blockEmbed y ↔ y.1 = G.label e ∧ n' = n + u := by
      unfold next blockEmbed
      simp only [Prod.mk.injEq, hd, letterLabel, Sum.elim_inl]
      exact and_congr eq_comm hg
    have hn : G.site t (x.1, (x.2.val : ℤ)) = (n : ℤ) := by simp [site, n]
    simp only [letterMatrix, Sum.elim_inl, nonbacktrackingStep, H.forwardEdge_model, stepMatrix, he]
    change (if x.1 ≠ y.1 ∧ y.1 = G.label e then
      if n' = n + u ∧ Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * e.val.2 * e.val.1)
      then (G.modelWeight j G.h ⟨true, e.val.1, e.val.2⟩ (n : ℤ) : ℂ) else 0 else 0) = _
    simp only [physicalWeight, stepGate, letterLabel, letter, Sum.elim_inl, blockEmbed, hn, ↓reduceIte, add_zero]
    by_cases hl : y.1 = G.label e <;> by_cases hx : x.1 = G.label e <;>
      by_cases hs : n' = n + u <;> by_cases hc : Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * e.val.2 * e.val.1) <;>
      simp [hl, hx, hs, hc]
  | inr e =>
    let u := G.h * e.val.2 * e.val.1
    let n := t + x.2.val + 1
    let n' := t + y.2.val + 1
    have hd : (G.letter (Sum.inr e)).displacement G.h = -(u : ℤ) := by
      simp [letter, SignedStep.displacement, u, Nat.cast_mul]
    have hg : ((x.2.val : ℤ) + -(u : ℤ) = (y.2.val : ℤ)) ↔ n = n' + u := by
      rw [show ((x.2.val : ℤ) + -(u : ℤ) = (y.2.val : ℤ)) ↔
        ((x.2.val : ℤ) = (y.2.val : ℤ) + (u : ℤ)) by omega]
      have he : ((x.2.val : ℤ) = (y.2.val : ℤ) + (u : ℤ)) ↔ x.2.val = y.2.val + u := by exact_mod_cast Iff.rfl
      rw [he]
      dsimp [n, n']
      omega
    have he : G.next (Sum.inr e) (G.blockEmbed x) = G.blockEmbed y ↔ y.1 = G.label e ∧ n = n' + u := by
      unfold next blockEmbed
      simp only [Prod.mk.injEq, hd, letterLabel, Sum.elim_inr]
      exact and_congr eq_comm hg
    have hn : G.site t (x.1, (x.2.val : ℤ)) = (n : ℤ) := by simp [site, n]
    simp only [letterMatrix, Sum.elim_inr, nonbacktrackingStep, Matrix.conjTranspose_apply,
      H.forwardEdge_model, stepMatrix, he]
    change (if x.1 ≠ y.1 ∧ y.1 = G.label e then star
      (if n = n' + u ∧ Int.ModEq (G.l : ℤ) (n' : ℤ) (G.b * e.val.2 * e.val.1)
      then (G.modelWeight j G.h ⟨true, e.val.1, e.val.2⟩ (n' : ℤ) : ℂ) else 0) else 0) = _
    by_cases hs : n = n' + u
    · have hnc : (n : ℤ) = (n' : ℤ) + (u : ℤ) := by exact_mod_cast hs
      have hnc' : (n : ℤ) + -(u : ℤ) = (n' : ℤ) := by omega
      have hf := maskedSignedIntegerWeight_flip G.paddings actualPaddingCoefficient (G.eligible j)
        (actualPaddingVertex G.Q) (fun d => centeredTuple d.primeFactors) G.L G.K
        (fun _ => actualPaddingDegreeCut G.Q G.L) G.h
        (fun n => ¬ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d,q) ∈ G.binPairs j) n)
        (G.letter (Sum.inr e)) (n : ℤ)
      rw [hd, hnc'] at hf
      change G.modelWeight j G.h ⟨true, e.val.1, e.val.2⟩ (n' : ℤ) =
        G.modelWeight j G.h ⟨false, e.val.1, e.val.2⟩ (n : ℤ) at hf
      have hd' : (SignedStep.mk false e.val.1 e.val.2).displacement G.h = -(u : ℤ) := hd
      simp only [physicalWeight, stepGate, letterLabel, letter, Sum.elim_inr, blockEmbed, hn,
        Bool.false_eq_true, ↓reduceIte, hd', hnc', iff_true_intro hs, true_and]
      by_cases hl : y.1 = G.label e <;> by_cases hx : x.1 = G.label e <;>
        by_cases hc : Int.ModEq (G.l : ℤ) (n' : ℤ) (G.b * e.val.2 * e.val.1) <;>
        simp [hl, hx, hc, ← hf]
    · simp [hs]

set_option maxHeartbeats 1200000 in
theorem moment_eq_closedPairSum (j : ℕ) :
    G.moment j = ∑ x : G.State, ∑ w : Fin ⌊G.L⌋₊ → G.Letter j, ∑ v : Fin ⌊G.L⌋₊ → G.Letter j,
      closedPairAverage G.blockEmbed G.next (G.physicalWeight j) ⌊G.T j⌋₊ x (List.ofFn w) (List.ofFn v) := by
  have hprod (t : ℕ) (w : Fin ⌊G.L⌋₊ → G.Letter j) :
      (List.ofFn (fun r => G.letterMatrix j t (w r))).prod =
      ((List.ofFn w).map (stepMatrix G.blockEmbed G.next (G.physicalWeight j t))).prod := by
    rw [List.map_ofFn]
    exact congrArg (fun f => (List.ofFn f).prod) (funext fun r => H.letterMatrix_eq (w r))
  unfold Graph.moment Graph.wordOperator
  dsimp only
  simp_rw [hprod]
  exact wordMoment_eq_closedPairSum G.blockEmbed G.blockEmbed_injective G.next (G.physicalWeight j) _ _

end Admissible
end Graph

end

end EpsOai007Trace
