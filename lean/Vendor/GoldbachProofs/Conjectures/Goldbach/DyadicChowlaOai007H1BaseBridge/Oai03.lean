import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai03: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsCrudeTraceWeights
namespace TwoPointCorrelations

open Finset

lemma crudePaddingWeight_exp_bound (q : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hq : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    crudePaddingWeight q ≤ Real.exp (200 * Real.log L) := by
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have heq : Real.log 4 = 2 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using congrArg Real.log
        (show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num)
    linarith
  have hp : (q.primeFactors.card : ℝ) * Real.log 4 ≤ 200 * Real.log L := by
    calc
      _ ≤ (100 * Real.log L) * Real.log 4 :=
        mul_le_mul_of_nonneg_right hq (Real.log_nonneg (by norm_num))
      _ ≤ (100 * Real.log L) * 2 :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by ring
  unfold crudePaddingWeight
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hp

lemma crudePaddingFactors_exp_bound (R : ℕ) (q : Fin R → ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∏ i, L * crudePaddingWeight (q i)) ≤ Real.exp (201 * R * Real.log L) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hi (i : Fin R) : L * crudePaddingWeight (q i) ≤
      Real.exp (201 * Real.log L) := by
    calc
      _ ≤ L * Real.exp (200 * Real.log L) :=
        mul_le_mul_of_nonneg_left (crudePaddingWeight_exp_bound (q i) L hL (hq i)) hLp.le
      _ = Real.exp (201 * Real.log L) := by
        conv_lhs => lhs; rw [← Real.exp_log hLp]
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (201 * Real.log L) :=
      prod_le_prod₀ (fun _ _ => by unfold crudePaddingWeight; positivity) (fun i _ => hi i)
    _ = Real.exp (201 * R * Real.log L) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring

noncomputable def crudeTraceWeight (R S : ℕ) (q : Fin R → ℕ) (L outer : ℝ) : ℝ :=
  outer * 2 ^ S * ∏ i, L * crudePaddingWeight (q i)

lemma crudeTraceWeight_nonneg (R S : ℕ) (q : Fin R → ℕ) (L outer : ℝ)
    (hL : 0 ≤ L) (houter : 0 ≤ outer) :
    0 ≤ crudeTraceWeight R S q L outer := by
  unfold crudeTraceWeight crudePaddingWeight
  positivity

theorem crudeTraceWeight_exp_bound (R S : ℕ) (q : Fin R → ℕ)
    (L outer Couter Csingle : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : (R : ℝ) ≤ 2 * L) (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hCouter : 0 ≤ Couter)
    (hext : outer ≤ Real.exp (Couter * L))
    (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    crudeTraceWeight R S q L outer ≤
      Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2) := by
  have hpad := crudePaddingFactors_exp_bound R q L hL hq
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have htwo : (2 : ℝ) ^ S ≤ Real.exp (Csingle * L * (Real.log L) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hSpos : 0 ≤ Csingle * L * Real.log L := (Nat.cast_nonneg S).trans hS
    calc
      _ ≤ (S : ℝ) := by nlinarith
      _ ≤ Csingle * L * Real.log L := hS
      _ ≤ Csingle * L * (Real.log L) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hlog hSpos
        nlinarith
  have hext' : outer ≤ Real.exp (Couter * L * (Real.log L) ^ 2) := by
    apply hext.trans
    apply Real.exp_le_exp.mpr
    have ht : 1 ≤ (Real.log L) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ Couter * L by positivity)]
  have hpad' : (∏ i, L * crudePaddingWeight (q i)) ≤
      Real.exp (402 * L * (Real.log L) ^ 2) := by
    apply hpad.trans
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hR (show 0 ≤ 201 * Real.log L by linarith)
    have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 402 * L * Real.log L by positivity)
    nlinarith
  unfold crudeTraceWeight
  calc
    _ ≤ Real.exp (Couter * L * (Real.log L) ^ 2) *
        Real.exp (Csingle * L * (Real.log L) ^ 2) *
        Real.exp (402 * L * (Real.log L) ^ 2) := by
      apply mul_le_mul _ hpad' (by unfold crudePaddingWeight; positivity) (by positivity)
      exact mul_le_mul hext' htwo (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations
end MBoundsCrudeTraceWeights

section MBoundsDepartureWeightBounds
namespace TwoPointCorrelations

open Finset

noncomputable def departureWeight {r : ℕ} (L : ℝ) (u : ℕ → ℝ) (q : Fin r → ℕ)
    (denom cutoff : Fin r → ℝ) : ℝ :=
  ∏ i, (L * u (q i) / denom i) * cutoff i

lemma departureWeight_nonneg {r : ℕ} (L : ℝ) (u : ℕ → ℝ) (q : Fin r → ℕ)
    (denom cutoff : Fin r → ℝ) (hL : 0 ≤ L) (hu : ∀ i, 0 ≤ u (q i))
    (hd : ∀ i, 0 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) :
    0 ≤ departureWeight L u q denom cutoff := by
  apply prod_nonneg
  intro i _
  exact mul_nonneg (div_nonneg (mul_nonneg hL (hu i)) (hd i)) (hc i)

lemma departureWeight_le_crude {r : ℕ} (L : ℝ) (u : ℕ → ℝ) (q : Fin r → ℕ)
    (denom cutoff : Fin r → ℝ) (hL : 0 ≤ L)
    (hu : ∀ i, 0 ≤ u (q i)) (hub : ∀ i, u (q i) ≤ crudePaddingWeight (q i))
    (hd : ∀ i, 1 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) (hcb : ∀ i, cutoff i ≤ 1) :
    departureWeight L u q denom cutoff ≤ ∏ i, L * crudePaddingWeight (q i) := by
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (div_nonneg (mul_nonneg hL (hu i)) (by linarith [hd i])) (hc i)
  · intro i _
    calc
      _ ≤ (L * u (q i) / denom i) * 1 :=
        mul_le_mul_of_nonneg_left (hcb i)
          (div_nonneg (mul_nonneg hL (hu i)) (by linarith [hd i]))
      _ = L * u (q i) / denom i := mul_one _
      _ ≤ L * u (q i) := div_le_self (mul_nonneg hL (hu i)) (hd i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hub i) hL

theorem departureWeight_designation_cost {r m S : ℕ}
    (L outer Couter Csingle : ℝ) (u : ℕ → ℝ) (q : Fin r → ℕ)
    (denom cutoff : Fin r → ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hr : (r : ℝ) ≤ 2 * L)
    (hS : ((m + S : ℕ) : ℝ) ≤ Csingle * L * Real.log L)
    (hCe : 0 ≤ Couter) (he : 0 ≤ outer)
    (hext : outer ≤ Real.exp (Couter * L))
    (hpad : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (hu : ∀ i, 0 ≤ u (q i)) (hub : ∀ i, u (q i) ≤ crudePaddingWeight (q i))
    (hd : ∀ i, 1 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) (hcb : ∀ i, cutoff i ≤ 1) :
    (outer * departureWeight L u q denom cutoff) * 2 ^ (m + S) ≤
      Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2) := by
  apply le_trans _ (crudeTraceWeight_exp_bound r (m + S) q L outer Couter Csingle
    hL hlog hr hS hCe hext hpad)
  calc
    _ ≤ (outer * (∏ i, L * crudePaddingWeight (q i))) * 2 ^ (m + S) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (departureWeight_le_crude L u q denom cutoff (by linarith) hu hub hd hc hcb) he
    _ = crudeTraceWeight r (m + S) q L outer := by
      unfold crudeTraceWeight
      ring

end TwoPointCorrelations
end MBoundsDepartureWeightBounds

section MBoundsLitOccurrenceWeights
namespace TwoPointCorrelations

open Finset

def litReciprocalExponent (lit unlit : ℕ) : ℕ :=
  unlit + if lit = 0 then 0 else 1

def extraReciprocalExponent (lit unlit : ℕ) : ℕ :=
  litReciprocalExponent lit unlit - 1

lemma litReciprocalExponent_pos (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    1 ≤ litReciprocalExponent lit unlit := by
  unfold litReciprocalExponent
  split_ifs <;> omega

lemma unlit_le_twice_extra (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    unlit ≤ 2 * extraReciprocalExponent lit unlit := by
  unfold extraReciprocalExponent litReciprocalExponent
  split_ifs <;> omega

lemma total_unlit_le_twice_extra {ι : Type*} [Fintype ι]
    (lit unlit : ι → ℕ) (hm : ∀ i, 2 ≤ lit i + unlit i) :
    ∑ i, unlit i ≤ 2 * ∑ i, extraReciprocalExponent (lit i) (unlit i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i _ => unlit_le_twice_extra _ _ (hm i))

lemma lit_reciprocal_product_factor {ι : Type*} [Fintype ι]
    (lit unlit : ι → ℕ) (p : ι → ℝ) (hm : ∀ i, 2 ≤ lit i + unlit i) :
    (∏ i, (p i)⁻¹ ^ litReciprocalExponent (lit i) (unlit i)) =
      (∏ i, (p i)⁻¹) * ∏ i, (p i)⁻¹ ^ extraReciprocalExponent (lit i) (unlit i) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have he : litReciprocalExponent (lit i) (unlit i) =
      extraReciprocalExponent (lit i) (unlit i) + 1 := by
    have hp := litReciprocalExponent_pos _ _ (hm i)
    unfold extraReciprocalExponent
    omega
  rw [he, pow_succ, mul_comm]

theorem lit_reciprocal_product_bound {ι : Type*} [Fintype ι]
    (lit unlit : ι → ℕ) (p : ι → ℝ) (H : ℝ)
    (hm : ∀ i, 2 ≤ lit i + unlit i) (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ i, (p i)⁻¹ ^ litReciprocalExponent (lit i) (unlit i)) ≤
      (∏ i, (p i)⁻¹) * H⁻¹ ^ (∑ i, extraReciprocalExponent (lit i) (unlit i)) := by
  rw [lit_reciprocal_product_factor lit unlit p hm, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · apply prod_le_prod₀
    · intro i _
      exact pow_nonneg (inv_nonneg.mpr ((hH.trans_le (hp i)).le)) _
    · intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr ((hH.trans_le (hp i)).le))
        (inv_anti₀ hH (hp i)) _
  · exact prod_nonneg (fun i _ => inv_nonneg.mpr ((hH.trans_le (hp i)).le))

end TwoPointCorrelations
end MBoundsLitOccurrenceWeights

section MBoundsOccurrenceCounts
namespace TwoPointCorrelations

open Finset

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

def labelOccurrences (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)

def litOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (labelOccurrences label i).filter (fun t => lit t = true)

def unlitOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (labelOccurrences label i).filter (fun t => lit t = false)

omit [Fintype ι] in
lemma lit_unlit_count (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (litOccurrences label lit i).card + (unlitOccurrences label lit i).card =
      (labelOccurrences label i).card := by
  have he : unlitOccurrences label lit i =
      (labelOccurrences label i).filter (fun t => ¬lit t = true) := by
    ext t
    simp [unlitOccurrences]
  rw [litOccurrences, he]
  exact card_filter_add_card_filter_not (s := labelOccurrences label i) (fun t => lit t = true)

lemma total_label_occurrences (label : τ → ι) :
    ∑ i, (labelOccurrences label i).card = Fintype.card τ := by
  simpa only [labelOccurrences, mem_univ, filter_true, card_univ] using
    sum_card_fiberwise_eq_card_filter (univ : Finset τ) (univ : Finset ι) label

def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (labelOccurrences label i).card = 1)

def nonsingletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => 2 ≤ (labelOccurrences label i).card)

lemma twice_labels_le_slots_add_singletons (label : τ → ι)
    (hused : ∀ i, 0 < (labelOccurrences label i).card) :
    2 * Fintype.card ι ≤ Fintype.card τ + (singletonLabels label).card := by
  have hlocal (i : ι) : 2 ≤ (labelOccurrences label i).card +
      (if (labelOccurrences label i).card = 1 then 1 else 0) := by
    have hi := hused i
    split_ifs <;> omega
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hlocal i)
  rw [sum_add_distrib, total_label_occurrences] at hs
  have hc : (∑ i : ι, if (labelOccurrences label i).card = 1 then (1 : ℕ) else 0) =
      (singletonLabels label).card := by simp [singletonLabels, sum_boole]
  rw [hc] at hs
  simpa [mul_comm] using hs

lemma actual_unlit_le_twice_extra (label : τ → ι) (lit : τ → Bool) :
    (∑ i : nonsingletonLabels label, (unlitOccurrences label lit i.val).card) ≤
      2 * ∑ i : nonsingletonLabels label,
        extraReciprocalExponent (litOccurrences label lit i.val).card
          (unlitOccurrences label lit i.val).card := by
  apply total_unlit_le_twice_extra
  intro i
  rw [lit_unlit_count]
  exact (mem_filter.mp i.property).2

end TwoPointCorrelations
end MBoundsOccurrenceCounts

section MBoundsLitConsistency
namespace TwoPointCorrelations

open Finset

variable {ι τ A : Type*} [DecidableEq ι] [DecidableEq A]

def LitConsistent (L : Finset τ) (label : τ → ι) (target : τ → A) : Prop :=
  ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u

noncomputable def litForcedTarget (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (i : ι) : A := by
  classical
  exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i

omit [DecidableEq A] in
lemma litForcedTarget_at (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (t : τ) (ht : t ∈ L) :
    litForcedTarget L label target base (label t) = target t := by
  classical
  have hex : ∃ u ∈ L, label u = label t := ⟨t, ht, rfl⟩
  simp only [litForcedTarget, dite_eq_left hex]
  exact hL _ (Classical.choose_spec hex).1 t ht (Classical.choose_spec hex).2

lemma lit_indicator_product (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) =
      ∏ i ∈ L.image label, if x i = litForcedTarget L label target base i then (1 : ℝ) else 0 := by
  classical
  have hall : (∀ t ∈ L, x (label t) = target t) ↔
      ∀ i ∈ L.image label, x i = litForcedTarget L label target base i := by
    constructor
    · intro hx i hi
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      rw [litForcedTarget_at L label target base hL t ht]
      exact hx t ht
    · intro hx t ht
      have hi := hx (label t) (mem_image.mpr ⟨t, ht, rfl⟩)
      rwa [litForcedTarget_at L label target base hL t ht] at hi
  simp only [Finset.prod_boole, hall]

omit [DecidableEq ι] in

lemma lit_indicator_product_eq_zero (L : Finset τ) (label : τ → ι) (target : τ → A)
    (hL : ¬LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) = 0 := by
  classical
  have hno : ¬∀ t ∈ L, x (label t) = target t := by
    intro hx
    apply hL
    intro t ht u hu htu
    exact (hx t ht).symm.trans (htu ▸ hx u hu)
  rw [Finset.prod_boole, ite_eq_right hno]

end TwoPointCorrelations
end MBoundsLitConsistency

section MBoundsPatternHarmonicSum
namespace TwoPointCorrelations

open Finset

variable {ι Λ P : Type*} [Fintype ι] [Fintype Λ] [Fintype P]
  [DecidableEq ι] [DecidableEq Λ] [DecidableEq P]

omit [Fintype ι] [DecidableEq ι] in

lemma representative_weighted_sum (F : Finset (ι → P)) (classify : ι → Λ)
    (rep : Λ → ι) (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hconstant : ∀ w ∈ F, ∀ i, w i = w (rep (classify i))) :
    (∑ w ∈ F, ∏ c, a (w (rep c))) ≤ (∑ p, a p) ^ Fintype.card Λ := by
  classical
  let encode : (ι → P) → (Λ → P) := fun w c => w (rep c)
  have hinj : Set.InjOn encode F := by
    intro w hw z hz he
    funext i
    exact (hconstant w hw i).trans ((congrFun he (classify i)).trans (hconstant z hz i).symm)
  calc
    _ = ∑ z ∈ F.image encode, ∏ c, a (z c) := by
      rw [sum_image hinj]
    _ ≤ ∑ z : Λ → P, ∏ c, a (z c) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      exact prod_nonneg (fun c _ => ha (z c))
    _ = _ := by rw [← Fintype.prod_sum]; simp

omit [DecidableEq ι] in

theorem same_pattern_weighted_sum (F : Finset (ι → P)) (template : ι → P)
    (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    (∑ w ∈ F, ∏ p ∈ univ.image w, a p) ≤
      (∑ p, a p) ^ (univ.image template).card := by
  classical
  let C := univ.image template
  let rep : C → ι := fun c => Classical.choose (mem_image.mp c.property)
  have hrep (c : C) : template (rep c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify : ι → C := fun i => ⟨template i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ι → P) (hw : w ∈ F) (i : ι) :
      w i = w (rep (classify i)) := by
    apply (hpattern w hw i (rep (classify i))).mpr
    exact (hrep (classify i)).symm
  have hweight (w : ι → P) (hw : w ∈ F) :
      (∏ p ∈ univ.image w, a p) = ∏ c : C, a (w (rep c)) := by
    have himage : (univ.image (fun c : C => w (rep c))) = univ.image w := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep c, mem_univ _, rfl⟩
      · intro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify i, mem_univ _, (hconstant w hw i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep c).symm.trans (((hpattern w hw _ _).mp hcd).trans (hrep d))
  calc
    _ = ∑ w ∈ F, ∏ c : C, a (w (rep c)) := sum_congr rfl hweight
    _ ≤ (∑ p, a p) ^ Fintype.card C :=
      representative_weighted_sum F classify rep a ha hconstant
    _ = _ := by rw [Fintype.card_coe]

omit [DecidableEq ι] in

theorem same_pattern_reciprocal_sum (P : Finset ℕ) (F : Finset (ι → P))
    (template : ι → P)
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    (∑ w ∈ F, ∏ p ∈ univ.image w, (p.val : ℝ)⁻¹) ≤
      (primeHarmonicMass P) ^ (univ.image template).card := by
  exact same_pattern_weighted_sum F template (fun p : P => (p.val : ℝ)⁻¹)
    (fun p => by positivity) hpattern

omit [DecidableEq ι] in

theorem covered_pattern_weighted_sum {C : Type*} [Fintype C]
    (F : Finset (ι → P)) (decode : C → ι → ι → Bool)
    (a : P → ℝ) (ha : ∀ p, 0 ≤ a p) (M : ℕ)
    (hV : 1 ≤ ∑ p, a p)
    (hlabels : ∀ w ∈ F, (univ.image w).card ≤ M)
    (hcover : ∀ w ∈ F, ∃ c, ∀ i j, decode c i j = decide (w i = w j)) :
    (∑ w ∈ F, ∏ p ∈ univ.image w, a p) ≤
      (Fintype.card C : ℝ) * (∑ p, a p) ^ M := by
  classical
  let mass (w : ι → P) : ℝ := ∏ p ∈ univ.image w, a p
  let fiber (c : C) := F.filter (fun w => ∀ i j, decode c i j = decide (w i = w j))
  have hmass (w : ι → P) : 0 ≤ mass w := prod_nonneg (fun p _ => ha p)
  have hsum : (∑ w ∈ F, mass w) ≤ ∑ c, ∑ w ∈ fiber c, mass w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c, if ∀ i j, decode c i j = decide (w i = w j) then mass w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := hcover w hw
        calc
          _ = if ∀ i j, decode c i j = decide (w i = w j) then mass w else 0 := by simp [hc]
          _ ≤ _ := single_le_sum (s := (univ : Finset C))
            (f := fun d : C => if ∀ i j, decode d i j = decide (w i = w j) then mass w else 0)
            (fun d _ => ite_nonneg (hmass w) le_rfl) (mem_univ c)
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : C) : (∑ w ∈ fiber c, mass w) ≤ (∑ p, a p) ^ M := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hvF : v ∈ F := (mem_filter.mp hv).1
      have hp : ∀ w ∈ fiber c, ∀ i j, w i = w j ↔ v i = v j := by
        intro w hw i j
        have heq := ((mem_filter.mp hw).2 i j).symm.trans ((mem_filter.mp hv).2 i j)
        exact decide_eq_decide.mp heq
      exact (same_pattern_weighted_sum (fiber c) v a ha hp).trans
        (pow_le_pow_right₀ hV (hlabels v hvF))
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  calc
    _ ≤ _ := hsum
    _ ≤ ∑ _c : C, (∑ p, a p) ^ M := sum_le_sum (fun c _ => hfiber c)
    _ = _ := by simp

end TwoPointCorrelations
end MBoundsPatternHarmonicSum

section MBoundsPatternResampling
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {τ P : Type*} [Fintype τ] [DecidableEq P]

def patternClasses (template : τ → P) : Finset P := univ.image template

def patternCoordinate (template : τ → P) (t : τ) : patternClasses template :=
  ⟨template t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩

noncomputable def patternRepresentative (template : τ → P) (c : patternClasses template) : τ :=
  Classical.choose (mem_image.mp c.property)

lemma patternRepresentative_value (template : τ → P) (c : patternClasses template) :
    template (patternRepresentative template c) = c.val :=
  (Classical.choose_spec (mem_image.mp c.property)).2

noncomputable def patternEncode (template w : τ → P) (c : patternClasses template) : P :=
  w (patternRepresentative template c)

def patternResample (template : τ → P) (a : patternClasses template → P) (t : τ) : P :=
  a (patternCoordinate template t)

lemma patternResample_encode (template w : τ → P)
    (hpattern : ∀ i j, w i = w j ↔ template i = template j) :
    patternResample template (patternEncode template w) = w := by
  funext t
  exact (hpattern _ _).mpr (patternRepresentative_value template (patternCoordinate template t))

lemma patternEncode_injOn (template : τ → P) (F : Finset (τ → P))
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    Set.InjOn (patternEncode template) F := by
  intro w hw v hv he
  calc
    w = patternResample template (patternEncode template w) :=
      (patternResample_encode template w (hpattern w hw)).symm
    _ = patternResample template (patternEncode template v) := congrArg _ he
    _ = v := patternResample_encode template v (hpattern v hv)

lemma patternEncode_weight (template w : τ → P) (a : P → ℝ)
    (hpattern : ∀ i j, w i = w j ↔ template i = template j) :
    (∏ p ∈ univ.image w, a p) = ∏ c : patternClasses template, a (patternEncode template w c) := by
  have hc (t : τ) : w t = patternEncode template w (patternCoordinate template t) := by
    exact (congrFun (patternResample_encode template w hpattern) t).symm
  have he : univ.image (patternEncode template w) = univ.image w := by
    ext p
    constructor
    · rintro hp
      obtain ⟨c, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨patternRepresentative template c, mem_univ _, rfl⟩
    · rintro hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨patternCoordinate template t, mem_univ _, (hc t).symm⟩
  rw [← he, prod_image]
  intro c _ d _ hcd
  apply Subtype.ext
  exact (patternRepresentative_value template c).symm.trans
    (((hpattern _ _).mp hcd).trans (patternRepresentative_value template d))

theorem same_pattern_resampled_sum [Fintype P]
    (template : τ → P) (F : Finset (τ → P)) (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (potential : (τ → P) → ℝ) (hpotential : ∀ w, 0 ≤ potential w)
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    (∑ w ∈ F, (∏ p ∈ univ.image w, a p) * potential w) ≤
      ∑ x : patternClasses template → P,
        (∏ c, a (x c)) * potential (patternResample template x) := by
  calc
    _ = ∑ x ∈ F.image (patternEncode template),
        (∏ c, a (x c)) * potential (patternResample template x) := by
      rw [sum_image (patternEncode_injOn template F hpattern)]
      apply sum_congr rfl
      intro w hw
      rw [patternResample_encode template w (hpattern w hw),
        patternEncode_weight template w a (hpattern w hw)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro x _ _
      exact mul_nonneg (prod_nonneg (fun c _ => ha (x c))) (hpotential _)

end TwoPointCorrelations
end MBoundsPatternResampling

section MBoundsPerfectRows
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]

lemma singleton_slot_count (label : τ → ι) :
    (univ.filter (fun t : τ => label t ∈ singletonLabels label)).card =
      (singletonLabels label).card := by
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset τ) (singletonLabels label) label
  have hs : (∑ i ∈ singletonLabels label, (labelOccurrences label i).card) =
      (singletonLabels label).card := by
    calc
      _ = ∑ _i ∈ singletonLabels label, 1 := by
        apply sum_congr rfl
        intro i hi
        exact (mem_filter.mp hi).2
      _ = _ := by simp
  exact hf.symm.trans hs

omit [Fintype ι] in
lemma unlit_slot_count (label : τ → ι) (lit : τ → Bool) (S : Finset ι) :
    (univ.filter (fun t : τ => label t ∈ S ∧ lit t = false)).card =
      ∑ i ∈ S, (unlitOccurrences label lit i).card := by
  have hf := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun t : τ => lit t = false)) S label
  have he (i : ι) :
      ((univ.filter (fun t : τ => lit t = false)).filter (fun t => label t = i)) =
        unlitOccurrences label lit i := by
    ext t
    simp [unlitOccurrences, labelOccurrences, and_comm]
  simp only [he] at hf
  rw [hf]
  congr 1
  ext t
  simp [and_comm]

variable {n J : ℕ}

def PerfectRow (label : Fin n × Fin J → ι) (lit : Fin n × Fin J → Bool)
    (r : Fin n) : Prop :=
  ∀ j, label (r, j) ∈ nonsingletonLabels label ∧ lit (r, j) = true

theorem imperfect_rows_le_singletons_add_unlit (label : Fin n × Fin J → ι)
    (lit : Fin n × Fin J → Bool) :
    (univ.filter (fun r : Fin n => ¬PerfectRow label lit r)).card ≤
      (singletonLabels label).card +
        ∑ i : nonsingletonLabels label, (unlitOccurrences label lit i.val).card := by
  classical
  let A := univ.filter (fun t : Fin n × Fin J => label t ∈ singletonLabels label)
  let B := univ.filter (fun t : Fin n × Fin J =>
    label t ∈ nonsingletonLabels label ∧ lit t = false)
  have hsub : (univ.filter (fun r : Fin n => ¬PerfectRow label lit r)) ⊆
      A.image Prod.fst ∪ B.image Prod.fst := by
    intro r hr
    have hbad := (mem_filter.mp hr).2
    obtain ⟨j, hj⟩ : ∃ j, ¬(label (r, j) ∈ nonsingletonLabels label ∧ lit (r, j) = true) := by
      simpa only [PerfectRow, not_forall] using hbad
    by_cases hns : label (r, j) ∈ nonsingletonLabels label
    · have hlit : lit (r, j) = false := by
        cases hval : lit (r, j) <;> simp_all
      exact mem_union_right _ (mem_image.mpr ⟨(r, j), mem_filter.mpr ⟨mem_univ _, hns, hlit⟩, rfl⟩)
    · have hpos : 0 < (labelOccurrences label (label (r, j))).card :=
        card_pos.mpr ⟨(r, j), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hlt : ¬2 ≤ (labelOccurrences label (label (r, j))).card := by
        simpa only [nonsingletonLabels, mem_filter, mem_univ, true_and] using hns
      have hsingle : label (r, j) ∈ singletonLabels label :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      exact mem_union_left _ (mem_image.mpr ⟨(r, j), mem_filter.mpr ⟨mem_univ _, hsingle⟩, rfl⟩)
  calc
    _ ≤ (A.image Prod.fst ∪ B.image Prod.fst).card := card_le_card hsub
    _ ≤ (A.image Prod.fst).card + (B.image Prod.fst).card := card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add (card_image_le) (card_image_le)
    _ = _ := by
      rw [show A.card = (singletonLabels label).card from singleton_slot_count label,
        show B.card = ∑ i ∈ nonsingletonLabels label, (unlitOccurrences label lit i).card from
          unlit_slot_count label lit (nonsingletonLabels label), ← sum_coe_sort]

end TwoPointCorrelations
end MBoundsPerfectRows

section MBoundsProgressionFourier
namespace TwoPointCorrelations

open scoped BigOperators

theorem additiveCharacter_add (α β : ℝ) (n : ℕ) :
    additiveCharacter (α + β) n = additiveCharacter α n * additiveCharacter β n := by
  unfold additiveCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem stdAddChar_nat_mul (l : ℕ) [NeZero l] (a : ZMod l) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod l)) = additiveCharacter ((a.val : ℝ) / l) n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold additiveCharacter
  congr 1
  push_cast
  ring

theorem zmod_indicator_fourier (l : ℕ) [NeZero l] (n b : ZMod l) :
    (if n = b then (1 : ℂ) else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (a * (n - b)) := by
  classical
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne l
  by_cases h : n = b
  · simp [h, hlc]
  · simp [h, sub_ne_zero.mpr h]

theorem progression_fourier_identity (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    (∑ n ∈ S, if (n : ZMod l) = b then v n * additiveCharacter α n else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (-(a * b)) *
        ∑ n ∈ S, v n * additiveCharacter (α + (a.val : ℝ) / l) n := by
  classical
  have hi (n : ℕ) :
      (if (n : ZMod l) = b then v n * additiveCharacter α n else 0) =
        (l : ℂ)⁻¹ * ∑ a : ZMod l,
          ZMod.stdAddChar (-(a * b)) * (v n * additiveCharacter (α + (a.val : ℝ) / l) n) := by
    have h := congrArg (fun z : ℂ => z * (v n * additiveCharacter α n))
      (zmod_indicator_fourier l (n : ZMod l) b)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [additiveCharacter_add, ← stdAddChar_nat_mul l a n]
    have hm : a * ((n : ZMod l) - b) = -(a * b) + a * n := by ring
    rw [hm, AddChar.map_add_eq_mul]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

theorem norm_progression_fourier_le (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    ‖∑ n ∈ S, if (n : ZMod l) = b then v n * additiveCharacter α n else 0‖ ≤
      (l : ℝ)⁻¹ * ∑ a : ZMod l,
        ‖∑ n ∈ S, v n * additiveCharacter (α + (a.val : ℝ) / l) n‖ := by
  rw [progression_fourier_identity, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg l))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, le_refl]

end TwoPointCorrelations
end MBoundsProgressionFourier

section MBoundsQuotientLines
namespace TwoPointCorrelations

open Finset Submodule

variable {K ι κ V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem quotient_line_of_nonextendable_pair (v : κ → V) (hv : LinearIndependent K v)
    (x y : V) (hx : (span K (Set.range v)).mkQ x ≠ 0)
    (hmax : ¬LinearIndependent K (Sum.elim v ![y, x])) :
    ∃ c : K, (span K (Set.range v)).mkQ y = c • (span K (Set.range v)).mkQ x := by
  classical
  let D := span K (Set.range v)
  let vlift : κ → D := fun i => ⟨v i, subset_span ⟨i, rfl⟩⟩
  have hvlift : LinearIndependent K vlift := by
    apply LinearIndependent.of_comp D.subtype
    exact hv
  have hq : ¬LinearIndependent K (D.mkQ ∘ ![y, x]) := by
    intro h
    apply hmax
    exact hvlift.sumElim_of_quotient ![y, x] h
  have heq : ∃ c : K, c • D.mkQ x = D.mkQ y := by
    by_contra! hc
    apply hq
    apply linearIndependent_fin2.mpr
    exact ⟨hx, hc⟩
  obtain ⟨c, hc⟩ := heq
  exact ⟨c, hc.symm⟩

theorem quotient_departures_on_line (v : κ → V) (hv : LinearIndependent K v)
    (direction : V) (departure : ι → V) (base : ι)
    (hx : (span K (Set.range v)).mkQ direction ≠ 0)
    (hmax : ∀ i, ¬LinearIndependent K
      (Sum.elim v ![departure i - departure base, direction])) :
    ∀ i, ∃ c : K, (span K (Set.range v)).mkQ (departure i) =
      (span K (Set.range v)).mkQ (departure base) +
        c • (span K (Set.range v)).mkQ direction := by
  intro i
  obtain ⟨c, hc⟩ := quotient_line_of_nonextendable_pair v hv direction
    (departure i - departure base) hx (hmax i)
  refine ⟨c, ?_⟩
  rw [map_sub] at hc
  exact sub_eq_iff_eq_add'.mp hc

theorem exists_coordinate_quotient_basis [Fintype ι] [DecidableEq ι]
    (D : Submodule K (ι → K)) :
    ∃ S : Finset ι, Sᶜ.card = Module.finrank K D ∧
      LinearIndependent K (fun i : S => D.mkQ (Pi.basisFun K ι i)) ∧
      span K (Set.range (fun i : S => D.mkQ (Pi.basisFun K ι i))) = ⊤ := by
  classical
  let v : ι → ((ι → K) ⧸ D) := fun i => D.mkQ (Pi.basisFun K ι i)
  have hv : span K (Set.range v) = ⊤ := by
    change span K (Set.range (D.mkQ ∘ Pi.basisFun K ι)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun K ι).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr D.mkQ_surjective]
  obtain ⟨η, a, ha, hspan, hind⟩ := exists_linearIndependent' K v
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K ((ι → K) ⧸ D) := Module.Basis.mk hind (by rw [hspan, hv])
  let S : Finset ι := univ.image a
  let e : η ≃ S := Equiv.ofBijective (fun j => ⟨a j, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩)
    ⟨fun j k h => ha (congrArg Subtype.val h), by
      intro i
      obtain ⟨j, _, hj⟩ := mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let bs := b.reindex e
  have hbs (i : S) : bs i = v i := by
    rw [show bs = b.reindex e from rfl, Module.Basis.reindex_apply]
    simp only [b, Module.Basis.mk_apply, Function.comp_apply]
    have hi : a (e.symm i) = i := congrArg Subtype.val (e.apply_symm_apply i)
    rw [hi]
  have heq : (bs : S → ((ι → K) ⧸ D)) = (fun i : S => D.mkQ (Pi.basisFun K ι i)) :=
    funext hbs
  have hcard : S.card = Module.finrank K ((ι → K) ⧸ D) := by
    simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis bs).symm
  have hdim := D.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hdim
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [card_compl, hcard]
    omega
  · rw [← heq]
    exact bs.linearIndependent
  · rw [← heq]
    exact bs.span_eq

end TwoPointCorrelations
end MBoundsQuotientLines

section MBoundsMaximalPairs
namespace TwoPointCorrelations

open Finset Submodule

variable {K κ V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ]

def pairFamily (v : κ → Fin 2 → V) (S : Finset κ) : S × Fin 2 → V :=
  fun z => v z.1 z.2

private noncomputable def insertPairEquiv (S : Finset κ) (k : κ) (hk : k ∉ S) :
    (S × Fin 2) ⊕ Fin 2 ≃ ↥(insert k S) × Fin 2 :=
  Equiv.ofBijective
    (Sum.elim (fun z => (⟨z.1, mem_insert_of_mem z.1.property⟩, z.2))
      (fun b => (⟨k, mem_insert_self k S⟩, b))) (by
    constructor
    · intro z w heq
      cases z with
      | inl z =>
        cases w with
        | inl w =>
          apply congrArg Sum.inl
          apply Prod.ext
          · apply Subtype.ext
            exact congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          · exact congrArg (fun a : ↥(insert k S) × Fin 2 => a.2) heq
        | inr b =>
          have hz : (z.1 : κ) = k :=
            congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          exact (hk (hz ▸ z.1.property)).elim
      | inr b =>
        cases w with
        | inl w =>
          have hw : k = (w.1 : κ) :=
            congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          exact (hk (hw ▸ w.1.property)).elim
        | inr c => exact congrArg Sum.inr (congrArg Prod.snd heq)
    · rintro ⟨⟨j, hj⟩, b⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨.inr b, rfl⟩
      · exact ⟨.inl (⟨j, hj⟩, b), rfl⟩)

omit [Fintype κ] in
private theorem independent_insert_pair (v : κ → Fin 2 → V) (S : Finset κ)
    (k : κ) (hk : k ∉ S)
    (h : LinearIndependent K (Sum.elim (pairFamily v S) (v k))) :
    LinearIndependent K (pairFamily v (insert k S)) := by
  apply (linearIndependent_equiv (insertPairEquiv S k hk)).mp
  convert h using 1
  funext z
  cases z <;> rfl

theorem exists_maximal_independent_pairs (v : κ → Fin 2 → V) :
    ∃ S : Finset κ, LinearIndependent K (pairFamily v S) ∧
      Module.finrank K (span K (Set.range (pairFamily v S))) = 2 * S.card ∧
      ∀ k ∉ S, ¬LinearIndependent K (Sum.elim (pairFamily v S) (v k)) := by
  classical
  let good : Finset (Finset κ) := univ.filter (fun S => LinearIndependent K (pairFamily v S))
  have hempty : (∅ : Finset κ) ∈ good := by
    simp only [good, mem_filter, mem_univ, true_and]
    exact linearIndependent_empty_type
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card ⟨∅, hempty⟩
  have hind := (mem_filter.mp hS).2
  refine ⟨S, hind, ?_, ?_⟩
  · rw [finrank_span_eq_card hind, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  · intro k hk hnew
    have hgood : insert k S ∈ good := by
      exact mem_filter.mpr ⟨mem_univ _, independent_insert_pair v S k hk hnew⟩
    have hc := hmax (insert k S) hgood
    rw [card_insert_of_notMem hk] at hc
    omega

theorem exists_maximal_pair_quotient (v : κ → Fin 2 → V) :
    ∃ S : Finset κ, LinearIndependent K (pairFamily v S) ∧
      Module.finrank K (span K (Set.range (pairFamily v S))) = 2 * S.card ∧
      ∀ k, (span K (Set.range (pairFamily v S))).mkQ (v k 1) ≠ 0 →
        ∃ c : K, (span K (Set.range (pairFamily v S))).mkQ (v k 0) =
          c • (span K (Set.range (pairFamily v S))).mkQ (v k 1) := by
  classical
  obtain ⟨S, hS, hdim, hmax⟩ := exists_maximal_independent_pairs (K := K) v
  refine ⟨S, hS, hdim, ?_⟩
  intro k hk
  have hkS : k ∉ S := by
    intro hmem
    apply hk
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact subset_span ⟨(⟨k, hmem⟩, 1), rfl⟩
  have hpair : v k = ![v k 0, v k 1] := by ext b; fin_cases b <;> rfl
  exact quotient_line_of_nonextendable_pair (pairFamily v S) hS (v k 1) (v k 0) hk
    (by simpa only [← hpair] using hmax k hkS)

omit [Fintype κ] [DecidableEq κ] in

theorem independent_pairFamily_mono (v : κ → Fin 2 → V) {S T : Finset κ}
    (hTS : T ⊆ S) (hS : LinearIndependent K (pairFamily v S)) :
    LinearIndependent K (pairFamily v T) := by
  let f : T × Fin 2 → S × Fin 2 := fun z => (⟨z.1, hTS z.1.property⟩, z.2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : S × Fin 2 => (z.1 : κ)) hxy
    · exact congrArg (fun z : S × Fin 2 => z.2) hxy
  exact hS.comp f hf

theorem exists_small_maximal_independent_pairs (v : κ → Fin 2 → V) (r : ℕ)
    (hno : ∀ S : Finset κ, S.card = r → ¬LinearIndependent K (pairFamily v S)) :
    ∃ S : Finset κ, S.card < r ∧ LinearIndependent K (pairFamily v S) ∧
      Module.finrank K (span K (Set.range (pairFamily v S))) = 2 * S.card ∧
      ∀ k ∉ S, ¬LinearIndependent K (Sum.elim (pairFamily v S) (v k)) := by
  obtain ⟨S, hS, hdim, hmax⟩ := exists_maximal_independent_pairs (K := K) v
  refine ⟨S, ?_, hS, hdim, hmax⟩
  by_contra h
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt h)
  exact hno T hcard (independent_pairFamily_mono v hTS hS)

end TwoPointCorrelations
end MBoundsMaximalPairs

section MBoundsReciprocalProgressions
namespace TwoPointCorrelations

open Finset

theorem reciprocal_congruence_sum (S : Finset ℕ) (H N p : ℕ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : 0 < p)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruent : ∀ x ∈ S, ∀ y ∈ S, Nat.ModEq p x y) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := min'_mem S hS
    let R := S.erase a
    let k : ℕ → ℕ := fun x => (x - a) / p
    have hkprod (x : ℕ) (hx : x ∈ R) : p * k x = x - a := by
      exact Nat.mul_div_cancel' ((hcongruent a ha x (mem_erase.mp hx).2).dvd')
    have hkpositive (x : ℕ) (hx : x ∈ R) : 0 < k x := by
      have hax := min'_le S x (mem_erase.mp hx).2
      have hne := (mem_erase.mp hx).1
      have hprod := hkprod x hx
      by_contra hn
      have hz : k x = 0 := by omega
      rw [hz, mul_zero] at hprod
      omega
    have hkupper (x : ℕ) (hx : x ∈ R) : k x ≤ N :=
      (Nat.div_le_self (x - a) p).trans ((Nat.sub_le x a).trans (hupper x (mem_erase.mp hx).2))
    have hkinj : Set.InjOn k R := by
      intro x hx y hy heq
      have hxprod := hkprod x hx
      have hyprod := hkprod y hy
      have hax := min'_le S x (mem_erase.mp hx).2
      have hay := min'_le S y (mem_erase.mp hy).2
      rw [heq] at hxprod
      omega
    have hweight (x : ℕ) (hx : x ∈ R) :
        (x : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := by
      have hprod : (p : ℝ) * (k x : ℝ) ≤ x := by
        exact_mod_cast (show p * k x ≤ x by rw [hkprod x hx]; exact Nat.sub_le _ _)
      have hpos : 0 < (p : ℝ) * (k x : ℝ) := by
        exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast hkpositive x hx)
      simpa only [mul_inv] using ((inv_le_inv₀ (lt_of_lt_of_le hpos hprod) hpos).mpr hprod)
    have hsubset : R.image k ⊆ Icc 1 N := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hkpositive x hx, hkupper x hx⟩
    have hrest : ∑ x ∈ R, (x : ℝ)⁻¹ ≤ (1 + Real.log N) / p := by
      calc
        _ ≤ ∑ x ∈ R, (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := sum_le_sum hweight
        _ = ∑ j ∈ R.image k, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          rw [sum_image hkinj]
        _ ≤ ∑ j ∈ Icc 1 N, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hsubset
          intro j _ _
          positivity
        _ = (p : ℝ)⁻¹ * (harmonic N : ℝ) := by
          simp only [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ (p : ℝ)⁻¹ * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
        _ = (1 + Real.log N) / p := by rw [div_eq_mul_inv]; ring
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
    have hHale : (H : ℝ) ≤ a := by exact_mod_cast hlower a ha
    have hfirst : (a : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hHreal hHale) hHreal).mpr hHale
    calc
      _ = (a : ℝ)⁻¹ + ∑ x ∈ R, (x : ℝ)⁻¹ := by
        rw [← sum_erase_add S (fun x : ℕ => (x : ℝ)⁻¹) ha]
        simp only [R]
        ring
      _ ≤ _ := add_le_add hfirst hrest
  · have hzero : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp only [hzero, sum_empty]
    positivity

lemma congruence_same_residue {p x y : ℕ} (hp : p.Prime) {A B : ℤ}
    (hA : ¬(p : ℤ) ∣ A)
    (hx : (p : ℤ) ∣ A * x + B) (hy : (p : ℤ) ∣ A * y + B) :
    Nat.ModEq p x y := by
  have hprime : Prime (p : ℤ) := Int.prime_ofNat_iff.mpr hp
  have hdiff : (p : ℤ) ∣ A * ((y : ℤ) - x) := by
    convert hy.sub hx using 1
    ring
  exact Nat.modEq_iff_dvd.mpr ((hprime.dvd_mul.mp hdiff).resolve_left hA)

theorem reciprocal_linear_congruence_sum (S : Finset ℕ) (H N p : ℕ) (A B : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hA : ¬(p : ℤ) ∣ A)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruence : ∀ x ∈ S, (p : ℤ) ∣ A * x + B) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  apply reciprocal_congruence_sum S H N p hH hN hp.pos hlower hupper
  intro x hx y hy
  exact congruence_same_residue hp hA (hcongruence x hx) (hcongruence y hy)

end TwoPointCorrelations
end MBoundsReciprocalProgressions

section MBoundsResidueCounts
namespace TwoPointCorrelations

open Finset

def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0

lemma residueCount_add {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]

lemma residueCount_period {D : ℕ} [NeZero D] (A r : ZMod D) :
    residueCount A D r = 1 := by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin D ≃ ZMod D :=
    { toFun := fun i => (i.val : ZMod D)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  change (∑ i : Fin D, (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0)]
  have htest (j : ZMod D) : A + j = r ↔ j = r - A := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp

lemma residueCount_multiple {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, residueCount_add, ih, residueCount_period]

lemma residueCount_short {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : residueCount A N r = if (r - A).val < N then 1 else 0 := by
  unfold residueCount
  have htest (j : ℕ) (hj : j ∈ Finset.range N) :
      A + (j : ZMod D) = r ↔ j = (r - A).val := by
    have hjD : j < D := (Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq : (j : ZMod D) = r - A := by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N, if j = (r - A).val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0 := by simp

theorem residueCount_exact {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := residueCount_add A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, residueCount_multiple] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    residueCount_short A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit

theorem residueCount_discrepancy {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(residueCount A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hrem₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := by positivity
  have hrem₁ : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) / D := div_nonneg hrem₀ hD.le
  have hdiv₁ : ((N % D : ℕ) : ℝ) / D < 1 := (div_lt_one hD).mpr hrem₁
  have hquot : (N : ℝ) / D = (N / D : ℕ) + ((N % D : ℕ) : ℝ) / D := by
    have hN : (N : ℝ) = (D : ℝ) * (N / D : ℕ) + (N % D : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [residueCount_exact, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith

noncomputable def residueProbability {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N

lemma residueCount_sum {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) :
    ∑ r : ZMod D, residueCount A N r = N := by
  unfold residueCount
  rw [Finset.sum_comm]
  simp

lemma residueProbability_sum {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    ∑ r : ZMod D, residueProbability A N r = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [residueProbability, ← Finset.sum_div, ← Nat.cast_sum, residueCount_sum]
  exact div_self hN'

lemma residueProbability_discrepancy {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |residueProbability A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : residueProbability A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold residueProbability
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (residueCount_discrepancy A r N) hN'.le

noncomputable def residueTotalVariation {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) / 2

theorem residueTotalVariation_le {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : residueTotalVariation A N ≤ (D : ℝ) / (2 * N) := by
  unfold residueTotalVariation
  have hsum : (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |residueProbability A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => residueProbability_discrepancy A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert this using 1
  ring

end TwoPointCorrelations
end MBoundsResidueCounts

section MBoundsCRTComparison
open Finset

namespace TwoPointCorrelations

noncomputable def finiteTotalVariation {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2

noncomputable def kernelTransport {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y

lemma kernelTransport_nonneg {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hf : ∀ x, 0 ≤ f x) (y : β) : 0 ≤ kernelTransport K f y :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hf x) (hK x y))

lemma kernelTransport_sum {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (f : α → ℝ) (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, kernelTransport K f y = ∑ x, f x := by
  unfold kernelTransport
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK, mul_one]

theorem finiteTotalVariation_kernel {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (f g : α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hKsum : ∀ x, ∑ y, K x y = 1) :
    finiteTotalVariation (kernelTransport K f) (kernelTransport K g) ≤
      finiteTotalVariation f g := by
  have hpoint (y : β) : |kernelTransport K f y - kernelTransport K g y| ≤
      ∑ x, |f x - g x| * K x y := by
    unfold kernelTransport
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ x, (f x * K x y - g x * K x y)| = |∑ x, (f x - g x) * K x y| := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x, |(f x - g x) * K x y| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_of_nonneg (hK _ _)]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset β)) => hpoint y)
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum, hKsum, mul_one] at hsum
  exact div_le_div_of_nonneg_right hsum (by norm_num)

lemma finite_observable_difference {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * finiteTotalVariation f g := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (f x * u x - g x * u x)| = |∑ x, (f x - g x) * u x| := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, |(f x - g x) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x - g x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2 * finiteTotalVariation f g := by unfold finiteTotalVariation; ring

noncomputable def finiteRandomKernel {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J

lemma finiteRandomKernel_nonneg {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : 0 ≤ finiteRandomKernel F x y := by
  unfold finiteRandomKernel
  positivity

lemma finiteRandomKernel_sum {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] [Nonempty J] (F : α → J → β) (x : α) :
    ∑ y, finiteRandomKernel F x y = 1 := by
  unfold finiteRandomKernel
  rw [← Finset.sum_div, Finset.sum_comm]
  simp

instance modulusProduct_neZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩

noncomputable def crtJointProbability {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  residueProbability A N ((ZMod.prodEquivPi s hcop).symm r)

noncomputable def crtUniform {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)

lemma crtUniform_product {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (r : ∀ i, ZMod (s i)) : crtUniform s r = ∏ i, (1 / (s i : ℝ)) := by
  simp [crtUniform, one_div, Nat.cast_prod, Finset.prod_inv_distrib]

lemma crtJointProbability_eq_count {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    crtJointProbability s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold crtJointProbability residueProbability residueCount
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]

lemma crt_coordinates_add_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (j : ℕ) (i : ι) :
    ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) i =
      ZMod.castHom (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) (ZMod (s i)) A +
        (j : ZMod (s i)) := by
  simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]

lemma crtJointProbability_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    0 ≤ crtJointProbability s hcop A N r := by
  unfold crtJointProbability residueProbability
  positivity

lemma crtJointProbability_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N) :
    ∑ r, crtJointProbability s hcop A N r = 1 := by
  unfold crtJointProbability
  calc
    _ = ∑ z : ZMod (∏ i, s i), residueProbability A N z :=
      (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp (residueProbability A N)
    _ = 1 := residueProbability_sum A N hN

lemma crtJointProbability_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    finiteTotalVariation (crtJointProbability s hcop A N) (crtUniform s) =
      residueTotalVariation A N := by
  unfold finiteTotalVariation crtJointProbability crtUniform residueTotalVariation
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |residueProbability A N z - 1 / (∏ i, s i : ℕ)|)

theorem crt_kernel_totalVariation {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (K : (∀ i, ZMod (s i)) → β → ℝ)
    (hK : ∀ r y, 0 ≤ K r y) (hKsum : ∀ r, ∑ y, K r y = 1) :
    finiteTotalVariation (kernelTransport K (crtJointProbability s hcop A N))
      (kernelTransport K (crtUniform s)) ≤ (∏ i, s i : ℕ) / (2 * (N : ℝ)) := by
  apply (finiteTotalVariation_kernel K _ _ hK hKsum).trans
  rw [crtJointProbability_totalVariation]
  exact residueTotalVariation_le A N hN

theorem crt_random_projection_totalVariation {ι β J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype J] [Nonempty J]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → J → β) :
    finiteTotalVariation
      (kernelTransport (finiteRandomKernel F) (crtJointProbability s hcop A N))
      (kernelTransport (finiteRandomKernel F) (crtUniform s)) ≤
        (∏ i, s i : ℕ) / (2 * (N : ℝ)) :=
  crt_kernel_totalVariation s hcop A N hN _ (finiteRandomKernel_nonneg F)
    (finiteRandomKernel_sum F)

end TwoPointCorrelations
end MBoundsCRTComparison

section MCircuitsBitEncoding
open Finset

namespace TwoPointCorrelations

def jitterPermutation (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)

def jitterCode {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (jitterPermutation s Q (r, j)).1

lemma jitterCode_val {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (jitterCode r j).val = (j.val + Q * r.val) / s := rfl

lemma jitterCode_sum (s Q : ℕ) (F : Fin Q → ℝ) :
    (∑ r : Fin s, ∑ j : Fin Q, F (jitterCode r j)) =
      (s : ℝ) * ∑ k : Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : Fin s × Fin Q,
    (fun y : Fin Q × Fin s => F y.1) (jitterPermutation s Q x)) = _
  rw [(jitterPermutation s Q).sum_comp (fun y : Fin Q × Fin s => F y.1),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

lemma jitterCode_uniform {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) :
    (∑ r : Fin s, (1 / (s : ℝ)) * finiteRandomKernel (@jitterCode s Q) r k) =
      1 / (Q : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold finiteRandomKernel
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [jitterCode_sum s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.card_fin]
  field_simp

def jitterDecode {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩

lemma jitterDecode_code {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
    (r : Fin s) (j : Fin Q) (hj : s ≤ j.val) :
    jitterDecode hs hQ (jitterCode r j) = r := by
  apply Fin.ext
  change s * (jitterCode r j).val / Q = r.val
  rw [jitterCode_val]
  have hmod := Nat.mod_lt (j.val + Q * r.val) hs
  have hsplit := Nat.mod_add_div (j.val + Q * r.val) s
  have hmod0 := Nat.zero_le ((j.val + Q * r.val) % s)
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · have hjQ := j.isLt
    nlinarith

theorem jitterDecode_error {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => jitterDecode hs hQ (jitterCode r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (jitterDecode_code hs hQ r j.val (Nat.le_of_not_gt h))
  let emb : E → Fin s := fun j => ⟨j.val.val, hsmall j⟩
  have hinj : Function.Injective emb := by
    intro j k h
    apply Subtype.ext
    apply Fin.ext
    simpa only [emb] using congrArg (fun z : Fin s => z.val) h
  have hcard : E.card ≤ s := by
    simpa using Fintype.card_le_of_injective emb hinj
  have hsum : (∑ j : Fin Q,
      if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) = (E.card : ℝ) := by
    exact Finset.sum_boole _ _
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  exact_mod_cast hcard

noncomputable def binaryCellEquiv (B : ℕ) : Fin (2 ^ B) ≃ BooleanCube B :=
  Fintype.equivOfCardEq (by simp [BooleanCube])

noncomputable def jitterBits {s B : ℕ} (r : Fin s) (j : Fin (2 ^ B)) : BooleanCube B :=
  binaryCellEquiv B (jitterCode r j)

noncomputable def decodeBits {s B : ℕ} (hs : 0 < s) (x : BooleanCube B) : Fin s :=
  jitterDecode hs (by positivity) ((binaryCellEquiv B).symm x)

@[simp] lemma decode_jitterBits {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
    decodeBits hs (jitterBits r j) = jitterDecode hs (by positivity) (jitterCode r j) := by
  simp [decodeBits, jitterBits]

lemma jitterBits_uniform {s B : ℕ} (hs : 0 < s) (x : BooleanCube B) :
    (∑ r : Fin s, (1 / (s : ℝ)) * finiteRandomKernel (@jitterBits s B) r x) =
      1 / (2 ^ B : ℕ) := by
  have heq (r : Fin s) : finiteRandomKernel (@jitterBits s B) r x =
      finiteRandomKernel (@jitterCode s (2 ^ B)) r ((binaryCellEquiv B).symm x) := by
    unfold finiteRandomKernel
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have heq : jitterBits r j = x ↔ jitterCode r j = (binaryCellEquiv B).symm x := by
      change binaryCellEquiv B (jitterCode r j) = x ↔ _
      exact (binaryCellEquiv B).eq_symm_apply.symm
    simp only [heq]
  simp_rw [heq]
  exact jitterCode_uniform hs (by positivity) _

end TwoPointCorrelations
end MCircuitsBitEncoding

section MCircuitsCircuitEncoding
namespace TwoPointCorrelations.AC0Circuit

open Finset

def substitute {n m : ℕ} (σ : Fin n → Bool → AC0Circuit m) : AC0Circuit n → AC0Circuit m
  | .literal i positive => σ i positive
  | .andGate children => .andGate (fun i => substitute σ (children i))
  | .orGate children => .orGate (fun i => substitute σ (children i))

lemma substitute_eval {n m : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (F : BooleanCube m → BooleanCube n)
    (hσ : ∀ i positive x, (σ i positive).eval x = if positive then F x i else !(F x i))
    (c : AC0Circuit n) (x : BooleanCube m) : (substitute σ c).eval x = c.eval (F x) := by
  induction c with
  | literal i positive => exact hσ i positive x
  | andGate children ih => simp only [substitute, eval, ih]
  | orGate children ih => simp only [substitute, eval, ih]

lemma substitute_depth {n m d : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (hσ : ∀ i positive, (σ i positive).depth ≤ d) (c : AC0Circuit n) :
    (substitute σ c).depth ≤ c.depth + d := by
  induction c with
  | literal i positive => simpa [substitute, depth] using hσ i positive
  | andGate children ih =>
      simp only [substitute, depth]
      have hs : (Finset.univ.sup fun i => (substitute σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega
  | orGate children ih =>
      simp only [substitute, depth]
      have hs : (Finset.univ.sup fun i => (substitute σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega

lemma substitute_size {n m K : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (hK : 1 ≤ K) (hσ : ∀ i positive, (σ i positive).size ≤ K) (c : AC0Circuit n) :
    (substitute σ c).size ≤ K * c.size := by
  induction c with
  | literal i positive => simpa [substitute, size] using hσ i positive
  | andGate children ih =>
      simp only [substitute, size]
      calc
        1 + ∑ i, (substitute σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring
  | orGate children ih =>
      simp only [substitute, size]
      calc
        1 + ∑ i, (substitute σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring

def assignmentTerm {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) : AC0Circuit n :=
  .andGate (fun i => .literal (v i) (z i))

def falseCircuit (n : ℕ) : AC0Circuit n := .orGate (fun i : Fin 0 => Fin.elim0 i)

lemma literal_eval_true {n : ℕ} (i : Fin n) (positive : Bool) (x : BooleanCube n) :
    (.literal i positive : AC0Circuit n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]

lemma assignmentTerm_eval_true {n B : ℕ} (v : Fin B → Fin n)
    (z : BooleanCube B) (x : BooleanCube n) :
    (assignmentTerm v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : AC0Circuit n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (literal_eval_true (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (literal_eval_true (v i) (z i) x).mpr (congrFun h i)

@[simp] lemma falseCircuit_eval (n : ℕ) (x : BooleanCube n) :
    (falseCircuit n).eval x = false := by simp [falseCircuit, eval]

noncomputable def truthTable {n B : ℕ} (v : Fin B → Fin n)
    (F : BooleanCube B → Bool) : AC0Circuit n :=
  .orGate (fun k : Fin (2 ^ B) =>
    if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
    else falseCircuit n)

lemma truthTable_eval {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool)
    (x : BooleanCube n) : (truthTable v F).eval x = F (fun i => x (v i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [truthTable, eval, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with hF
    · have heq := (assignmentTerm_eval_true v (binaryCellEquiv B k) x).mp hk
      rwa [heq]
    · simp only [falseCircuit_eval, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(binaryCellEquiv B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (assignmentTerm_eval_true v _ x).mpr rfl

lemma assignmentTerm_depth {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).depth = 1 := by simp [assignmentTerm, depth]

lemma assignmentTerm_size {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).size = 1 + B := by simp [assignmentTerm, size]

lemma truthTable_depth {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [assignmentTerm_depth, falseCircuit, depth]
  omega

lemma truthTable_size {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).size ≤ 1 + 2 ^ B * (1 + B) := by
  change 1 + (∑ k : Fin (2 ^ B),
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).size) ≤ _
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k : Fin (2 ^ B), (1 + B) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> simp [assignmentTerm_size, falseCircuit, size]
    _ = 2 ^ B * (1 + B) := by simp

noncomputable def encodeInputs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i positive => truthTable (v i)
    (fun z => if positive then F i z else !(F i z))) c

lemma encodeInputs_eval {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) (x : BooleanCube m) :
    (encodeInputs v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply substitute_eval
  intro i positive y
  exact truthTable_eval _ _ y

lemma encodeInputs_depth {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).depth ≤ c.depth + 2 :=
  substitute_depth _ (fun _ _ => truthTable_depth _ _) c

lemma encodeInputs_size {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  substitute_size _ (by omega) (fun _ _ => truthTable_size _ _) c

end TwoPointCorrelations.AC0Circuit
end MCircuitsCircuitEncoding

section MCircuitsCircuitBooleanOps
namespace TwoPointCorrelations.AC0Circuit

open Finset

def negate {n : ℕ} : AC0Circuit n → AC0Circuit n
  | .literal i b => .literal i (!b)
  | .andGate c => .orGate (fun i => negate (c i))
  | .orGate c => .andGate (fun i => negate (c i))

lemma negate_eval {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    c.negate.eval x = true ↔ c.eval x ≠ true := by
  induction c with
  | literal i b => cases b <;> cases hx : x i <;> simp [negate, eval, hx]
  | andGate c ih => simp only [negate, eval, ne_eq, decide_eq_true_eq, ih, not_forall]
  | orGate c ih => simp only [negate, eval, ne_eq, decide_eq_true_eq, ih, not_exists]

lemma negate_depth {n : ℕ} (c : AC0Circuit n) : c.negate.depth = c.depth := by
  induction c with
  | literal i b => rfl
  | andGate c ih => simp only [negate, depth, ih]
  | orGate c ih => simp only [negate, depth, ih]

lemma negate_size {n : ℕ} (c : AC0Circuit n) : c.negate.size = c.size := by
  induction c with
  | literal i b => rfl
  | andGate c ih => simp only [negate, size, ih]
  | orGate c ih => simp only [negate, size, ih]

def relabel {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i b => .literal (f i) b) c

lemma relabel_eval {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) (x : BooleanCube m) :
    (relabel f c).eval x = c.eval (fun i => x (f i)) :=
  substitute_eval _ (fun x i => x (f i)) (fun _ _ _ => rfl) c x

lemma relabel_depth {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).depth ≤ c.depth := by
  simpa only [relabel, Nat.add_zero] using substitute_depth (fun i b => literal (f i) b)
    (d := 0) (fun _ _ => Nat.le_refl 0) c

lemma relabel_size {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).size ≤ c.size := by
  simpa only [relabel, Nat.one_mul] using substitute_size (fun i b => literal (f i) b)
    (K := 1) (by omega) (fun _ _ => Nat.le_refl 1) c

noncomputable def conjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  .andGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))

lemma conjunction_eval {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (conjunction c).eval x = true ↔ ∀ i, (c i).eval x = true := by
  simp only [conjunction, eval, decide_eq_true_eq]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) i)
  · intro h i
    exact h _

lemma conjunction_depth {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (conjunction c).depth ≤ d + 1 := by
  simp only [conjunction, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega

lemma conjunction_size {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : (conjunction c).size = 1 + ∑ i, (c i).size := by
  simp only [conjunction, size]
  congr 1
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (c i).size)

end TwoPointCorrelations.AC0Circuit
end MCircuitsCircuitBooleanOps

section MBoundsCommonResidueLift
namespace TwoPointCorrelations

open Finset

theorem exists_common_integer_residue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ∀ i, ZMod (p i)) :
    ∃ n : ℤ, ∀ i, (n : ZMod (p i)) = r i := by
  let y : ZMod (∏ i, p i) := (ZMod.prodEquivPi p hcop).symm r
  refine ⟨(y.val : ℤ), ?_⟩
  intro i
  calc
    ((y.val : ℤ) : ZMod (p i)) =
        ZMod.prodEquivPi p hcop ((y.val : ℕ) : ZMod (∏ i, p i)) i := by
      simp only [Int.cast_natCast, ZMod.prodEquivPi_apply, map_natCast]
    _ = ZMod.prodEquivPi p hcop y i := by rw [ZMod.natCast_zmod_val]
    _ = r i := congrFun ((ZMod.prodEquivPi p hcop).apply_symm_apply r) i

lemma residue_offset_divisibility {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]

lemma residue_product_divisibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ∀ i, ZMod (p i)) (n offset : ℤ) (hn : ∀ i, (n : ZMod (p i)) = r i)
    (S : Finset ι) :
    ((∏ i ∈ S, p i : ℕ) : ℤ) ∣ n + offset ↔
      ∀ i ∈ S, r i = -(offset : ZMod (p i)) := by
  rw [Nat.cast_prod]
  constructor
  · intro hd i hi
    apply (residue_offset_divisibility (r i) n offset (hn i)).mp
    exact (dvd_prod_of_mem (fun j => (p j : ℤ)) hi).trans hd
  · intro ht
    apply prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (hcop hij).cast (R := ℤ)
    · intro i hi
      exact (residue_offset_divisibility (r i) n offset (hn i)).mpr (ht i hi)

end TwoPointCorrelations
end MBoundsCommonResidueLift

end DyadicChowlaOai007
