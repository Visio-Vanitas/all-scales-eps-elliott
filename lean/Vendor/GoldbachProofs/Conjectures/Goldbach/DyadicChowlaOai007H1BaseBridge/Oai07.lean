import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai07: 23 source units.
-/

namespace DyadicChowlaOai007

section MBoundsPaddingCharacteristic
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingCharacteristicFactor (p : ℕ) (t : ℝ) : ℝ :=
  1 - 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4))

noncomputable def paddingCharacteristic (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ Q, paddingCharacteristicFactor p t

noncomputable def paddingOscillation (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / p

lemma one_sub_cos_bounds (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ 2 := by
  constructor <;> linarith [Real.cos_le_one x, Real.neg_one_le_cos x]

lemma paddingCharacteristicFactor_bounds (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    7 / 15 ≤ paddingCharacteristicFactor p t ∧ paddingCharacteristicFactor p t ≤ 1 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 5 * ((p : ℝ) + 4) := by positivity
  have hb := one_sub_cos_bounds (t * Real.log p)
  unfold paddingCharacteristicFactor
  constructor
  · have hh : 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) ≤ 8 / 15 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith
  · have hh : 0 ≤ 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) :=
      div_nonneg (mul_nonneg (by norm_num) hb.1) hd.le
    linarith

lemma padding_reciprocal_shift (p : ℕ) (hp : 2 ≤ p) (u : ℝ) (hu2 : u ≤ 2) :
    u / p - u / ((p : ℝ) + 4) ≤ 8 / (p : ℝ) ^ 2 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (p : ℝ) ^ 2 * ((p : ℝ) + 4))).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu2 hpr.le]

theorem paddingCharacteristic_nonneg (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    0 ≤ paddingCharacteristic Q t :=
  prod_nonneg (fun p hp => (by linarith [(paddingCharacteristicFactor_bounds p (hQ p hp) t).1]))

theorem paddingCharacteristic_exp_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    paddingCharacteristic Q t ≤ Real.exp (64 / 5) *
      Real.exp (-(8 / 5 : ℝ) * paddingOscillation Q t) := by
  have hfirst : paddingCharacteristic Q t ≤
      Real.exp (-(8 / 5 : ℝ) * ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) := by
    calc
      _ ≤ ∏ p ∈ Q, Real.exp (-(8 / 5 : ℝ) *
          ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4))) := by
        apply prod_le_prod₀
        · intro p hp
          linarith [(paddingCharacteristicFactor_bounds p (hQ p hp) t).1]
        · intro p hp
          have hh := Real.add_one_le_exp (-(8 / 5 : ℝ) *
            ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)))
          unfold paddingCharacteristicFactor
          convert hh using 1
          field_simp
          ring
      _ = _ := by rw [← Real.exp_sum]; congr 1; rw [mul_sum]
  have hdiff : paddingOscillation Q t -
      (∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) ≤ 8 := by
    unfold paddingOscillation
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ Q, 8 / (p : ℝ) ^ 2 := sum_le_sum (fun p hp =>
        padding_reciprocal_shift p (hQ p hp) _
          (one_sub_cos_bounds _).2)
      _ = 8 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 8 := by linarith [reciprocal_square_sum_le_one Q hQ]
  apply hfirst.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem paddingCharacteristic_power_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L C t : ℝ) (hL : 0 ≤ L)
    (hprime : (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ paddingOscillation Q t) :
    paddingCharacteristic Q t ≤ Real.exp ((8 / 5 : ℝ) * C + 64 / 5) *
      (1 + L * |t|) ^ (-6 / 5 : ℝ) := by
  apply (paddingCharacteristic_exp_bound Q hQ t).trans
  have hx : 0 < 1 + L * |t| := by positivity
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end TwoPointCorrelations
end MBoundsPaddingCharacteristic

section MBoundsPaddingDifferenceLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingDifferenceAtom (p : ℕ) (e : Fin 3) : ℝ :=
  if e = 0 then 1 - 8 / (5 * ((p : ℝ) + 4)) else 4 / (5 * ((p : ℝ) + 4))

noncomputable def paddingDifferenceStep (p : ℕ) (e : Fin 3) : ℝ :=
  if e = 0 then 0 else if e = 1 then Real.log p else -Real.log p

noncomputable def paddingStepLaw (p : ℕ) (hp : 2 ≤ p) : FiniteLaw (Fin 3) where
  weight := paddingDifferenceAtom p
  nonneg e := by
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hd : 0 < 5 * ((p : ℝ) + 4) := by positivity
    unfold paddingDifferenceAtom
    split_ifs
    · have hh : 8 / (5 * ((p : ℝ) + 4)) ≤ 1 := (div_le_one hd).mpr (by linarith)
      linarith
    · positivity
  total := by
    rw [Fin.sum_univ_three]
    norm_num [paddingDifferenceAtom]
    ring

noncomputable def paddingDifferenceLaw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Fin 3) :=
  FiniteLaw.independent (fun p : Q => paddingStepLaw p (hQ p p.property))

noncomputable def paddingDifferenceValue (Q : Finset ℕ) (x : Q → Fin 3) : ℝ :=
  ∑ p : Q, paddingDifferenceStep p (x p)

lemma paddingStep_characteristic (p : ℕ) (t : ℝ) :
    (∑ e : Fin 3, (paddingDifferenceAtom p e : ℂ) *
      Complex.exp (((t * paddingDifferenceStep p e : ℝ) : ℂ) * Complex.I)) =
      (paddingCharacteristicFactor p t : ℂ) := by
  rw [Fin.sum_univ_three]
  norm_num only [paddingDifferenceAtom, paddingDifferenceStep, Fin.isValue,
    Fin.zero_eta, ↓reduceIte, Fin.reduceEq, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]
  rw [show t * -Real.log p = -(t * Real.log p) by ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg]
  unfold paddingCharacteristicFactor
  push_cast
  ring

theorem paddingDifference_characteristic (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    (∑ x : Q → Fin 3, ((paddingDifferenceLaw Q hQ).weight x : ℂ) *
      Complex.exp (((t * paddingDifferenceValue Q x : ℝ) : ℂ) * Complex.I)) =
        (paddingCharacteristic Q t : ℂ) := by
  have hexp (x : Q → Fin 3) :
      Complex.exp (((t * paddingDifferenceValue Q x : ℝ) : ℂ) * Complex.I) =
        ∏ p : Q, Complex.exp (((t * paddingDifferenceStep p (x p) : ℝ) : ℂ) * Complex.I) := by
    unfold paddingDifferenceValue
    rw [mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [paddingDifferenceLaw, FiniteLaw.independent, paddingStepLaw,
    Complex.ofReal_prod, hexp, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : Q) (e : Fin 3) =>
    (paddingDifferenceAtom p e : ℂ) *
      Complex.exp (((t * paddingDifferenceStep p e : ℝ) : ℂ) * Complex.I))]
  simp only [paddingStep_characteristic]
  unfold paddingCharacteristic
  rw [Complex.ofReal_prod]
  exact (prod_subtype (p := fun p : ℕ => p ∈ Q) Q (fun _ => Iff.rfl)
    (fun p => (paddingCharacteristicFactor p t : ℂ))).symm

lemma paddingDifference_cosine (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    (paddingDifferenceLaw Q hQ).average (fun x => Real.cos (t * paddingDifferenceValue Q x)) =
      paddingCharacteristic Q t := by
  have hh := congrArg Complex.re (paddingDifference_characteristic Q hQ t)
  simpa [FiniteLaw.average, Complex.mul_re, Complex.exp_re] using hh

end TwoPointCorrelations
end MBoundsPaddingDifferenceLaw

section MBoundsPaddingSelectionLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def booleanLaw (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw Bool where
  weight b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [hq0, sub_nonneg.mpr hq1]
  total := by simp

noncomputable def paddingAvailabilityLaw (p : ℕ) (hp : 2 ≤ p) : FiniteLaw Bool :=
  booleanLaw (5 / ((p : ℝ) + 4)) (by positivity)
    (by
      apply (div_le_one (by positivity)).mpr
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith)

noncomputable def paddingSelectionLaw (a : Bool) : FiniteLaw Bool :=
  booleanLaw (if a then 4 / 5 else 0) (by cases a <;> norm_num)
    (by cases a <;> norm_num)

noncomputable def paddingPairLocal (p : ℕ) (hp : 2 ≤ p) : FiniteLaw (Bool × (Bool × Bool)) :=
  (paddingAvailabilityLaw p hp).dependentProduct
    (fun a => (paddingSelectionLaw a).product (paddingSelectionLaw a))

def paddingPairDifference (x : Bool × (Bool × Bool)) : Fin 3 :=
  if x.2.1 = x.2.2 then 0 else if x.2.1 then 1 else 2

lemma paddingPairLocal_average (p : ℕ) (hp : 2 ≤ p) (F : Fin 3 → ℝ) :
    (paddingPairLocal p hp).average (fun x => F (paddingPairDifference x)) =
      (paddingStepLaw p hp).average F := by
  have hd : (p : ℝ) + 4 ≠ 0 := by positivity
  simp only [FiniteLaw.average, paddingPairLocal, FiniteLaw.dependentProduct,
    paddingAvailabilityLaw, paddingSelectionLaw, booleanLaw, FiniteLaw.product,
    Fintype.sum_prod_type, Fintype.sum_bool, paddingPairDifference,
    paddingStepLaw, paddingDifferenceAtom, Fin.sum_univ_three]
  norm_num
  field_simp
  ring

lemma paddingPairLocal_fiber (p : ℕ) (hp : 2 ≤ p) (e : Fin 3) :
    (paddingPairLocal p hp).probability (fun x => paddingPairDifference x = e) =
      (paddingStepLaw p hp).weight e := by
  have hh := paddingPairLocal_average p hp (fun x => if x = e then 1 else 0)
  simpa [FiniteLaw.probability, FiniteLaw.average] using hh

noncomputable def paddingPairLaw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool × (Bool × Bool)) :=
  FiniteLaw.independent (fun p : Q => paddingPairLocal p (hQ p p.property))

lemma paddingPairLaw_average (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Fin 3) → ℝ) :
    (paddingPairLaw Q hQ).average (fun x => F (fun p => paddingPairDifference (x p))) =
      (paddingDifferenceLaw Q hQ).average F :=
  FiniteLaw.independent_average_map
    (fun p : Q => paddingPairLocal p (hQ p p.property))
    (fun p : Q => paddingStepLaw p (hQ p p.property))
    (fun _ => paddingPairDifference)
    (fun p => paddingPairLocal_fiber p (hQ p p.property)) F

end TwoPointCorrelations
end MBoundsPaddingSelectionLaw

section MCircuitsCircuitBernoulli
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def bernoulliCubeLaw (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (BooleanCube n) :=
  FiniteLaw.independent (fun _ : Fin n => booleanLaw p hp hp1)

lemma bernoulliCubeLaw_pattern (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (z : BooleanCube n) :
    (bernoulliCubeLaw n p hp hp1).average (cubePattern S z) =
      ∏ i ∈ S, (if z i then p else 1 - p) := by
  let F := fun i : Fin n => fun b : Bool =>
    if i ∈ S then (if b = z i then (1 : ℝ) else 0) else 1
  have heq (x : BooleanCube n) : cubePattern S z x = ∏ i, F i (x i) := by
    dsimp only [F]
    rw [Fintype.prod_ite_mem, prod_boole]
    unfold cubePattern
    split_ifs <;> rfl
  have hlocal (i : Fin n) : (booleanLaw p hp hp1).average (F i) =
      if i ∈ S then (if z i then p else 1 - p) else 1 := by
    by_cases hi : i ∈ S
    · cases hz : z i <;> simp [FiniteLaw.average, booleanLaw, F, hi, hz]
    · simp [F, hi]
  have hfun : cubePattern S z = fun x => ∏ i, F i (x i) := funext heq
  rw [hfun]
  change (FiniteLaw.independent (fun _ : Fin n => booleanLaw p hp hp1)).average
    (fun x => ∏ i, F i (x i)) = _
  rw [FiniteLaw.independent_average_product]
  simp_rw [hlocal]
  exact Fintype.prod_ite_mem S _

def singleBitPattern {n : ℕ} (i : Fin n) : BooleanCube n := fun j => decide (j = i)

noncomputable def singleHitScore {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : ℝ :=
  ∑ i ∈ S, cubePattern S (singleBitPattern i) x

lemma bernoulliCubeLaw_singleHitScore (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (bernoulliCubeLaw n p hp hp1).average (singleHitScore S) =
      (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
  have hterm (i : Fin n) (hi : i ∈ S) :
      (bernoulliCubeLaw n p hp hp1).average (cubePattern S (singleBitPattern i)) =
        p * (1 - p) ^ (S.card - 1) := by
    rw [bernoulliCubeLaw_pattern, ← prod_erase_mul _ _ hi]
    have hprod : (∏ j ∈ S.erase i, if singleBitPattern i j then p else 1 - p) =
        (1 - p) ^ (S.card - 1) := by
      have heq : (∏ j ∈ S.erase i, if singleBitPattern i j then p else 1 - p) =
          ∏ _j ∈ S.erase i, (1 - p) := by
        apply prod_congr rfl
        intro j hj
        simp [singleBitPattern, (mem_erase.mp hj).1]
      rw [heq, prod_const, card_erase_of_mem hi]
    rw [hprod]
    simp [singleBitPattern, mul_comm]
  have heq : (bernoulliCubeLaw n p hp hp1).average (singleHitScore S) =
      ∑ i ∈ S, (bernoulliCubeLaw n p hp hp1).average (cubePattern S (singleBitPattern i)) := by
    unfold singleHitScore FiniteLaw.average
    simp only [mul_sum]
    rw [sum_comm]
  rw [heq, sum_congr rfl (fun i hi => hterm i hi)]
  simp [mul_assoc]

lemma single_hit_probability_lower (k : ℕ) (hk : 0 < k) (p : ℝ)
    (hp : 0 ≤ p) (hsmall : (k : ℝ) * p ≤ 1 / 2)
    (hlarge : 1 / 4 ≤ (k : ℝ) * p) :
    1 / 8 ≤ (k : ℝ) * p * (1 - p) ^ (k - 1) := by
  have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpone : p ≤ 1 := by nlinarith
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (k - 1)
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hpow : (1 / 2 : ℝ) ≤ (1 - p) ^ (k - 1) := by
    rw [hkcast] at hbern
    have heq : 1 + -p = 1 - p := by ring
    rw [heq] at hbern
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg k) hp)
  nlinarith

end TwoPointCorrelations
end MCircuitsCircuitBernoulli

section MCircuitsCircuitDyadicSampling
namespace TwoPointCorrelations

lemma exists_dyadic_single_hit (k z : ℕ) (hz : 0 < z) (hzk : z ≤ k) :
    ∃ a : ℕ, a ≤ Nat.log 2 k + 2 ∧
      1 / 8 ≤ (z : ℝ) * (1 / (2 : ℝ) ^ a) *
        (1 - 1 / (2 : ℝ) ^ a) ^ (z - 1) := by
  let l := Nat.log 2 z
  have hlog := Nat.log_mono_right (b := 2) hzk
  refine ⟨l + 2, by dsimp only [l]; omega, ?_⟩
  have hlow : (2 : ℝ) ^ l ≤ z := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hz)
  have hhigh : (z : ℝ) < (2 : ℝ) ^ (l + 1) := by
    exact_mod_cast (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2)
      (Nat.ne_of_gt hz)).mp (Nat.lt_succ_self l)
  have hpow : (2 : ℝ) ^ (l + 2) = 4 * (2 : ℝ) ^ l := by
    rw [pow_add]
    norm_num
    ring
  have hpow' : (2 : ℝ) ^ (l + 2) = 2 * (2 : ℝ) ^ (l + 1) := by
    rw [show l + 2 = (l + 1) + 1 by omega, pow_add]
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (l + 2) := by positivity
  apply single_hit_probability_lower z hz _ (by positivity)
  · rw [mul_one_div, div_le_iff₀ hpos, hpow']
    linarith
  · rw [mul_one_div, le_div_iff₀ hpos, hpow]
    linarith

end TwoPointCorrelations
end MCircuitsCircuitDyadicSampling

section MCircuitsCircuitProbabilisticMethod
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.exists_average_le {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (f : α → ℝ) {a : ℝ} (ha : μ.average f ≤ a) :
    ∃ x, f x ≤ a := by
  by_contra hn
  have hf : ∀ x, a < f x := by simpa only [not_exists, not_le] using hn
  have hpos : ∃ x, 0 < μ.weight x := by
    have ht : 0 < ∑ x, μ.weight x := by rw [μ.total]; norm_num
    simpa only [sum_pos_iff_of_nonneg (fun x _ => μ.nonneg x), mem_univ, true_and] using ht
  obtain ⟨x, hx⟩ := hpos
  have hlt : (∑ y, μ.weight y * a) < ∑ y, μ.weight y * f y := by
    apply sum_lt_sum
    · intro y _
      exact mul_le_mul_of_nonneg_left (hf y).le (μ.nonneg y)
    · exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hf x) hx⟩
  change μ.average (fun _ => a) < μ.average f at hlt
  rw [μ.average_const] at hlt
  exact (not_lt_of_ge ha) hlt

theorem exists_choice_of_pointwise_failure {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (E : α → β → Prop) {ε : ℝ}
    (hE : ∀ x, μ.probability (fun a => E a x) ≤ ε) :
    ∃ a, ν.probability (E a) ≤ ε := by
  apply μ.exists_average_le
  unfold FiniteLaw.probability
  rw [μ.average_comm ν]
  exact (ν.average_mono hE).trans_eq (ν.average_const ε)

end TwoPointCorrelations
end MCircuitsCircuitProbabilisticMethod

section MCircuitsCircuitIsolation
namespace TwoPointCorrelations

open Finset
open scoped Classical

def isolatesOne {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : Prop :=
  ∃ i ∈ S, ∀ j ∈ S, x j = singleBitPattern i j

lemma singleHitScore_eq_indicator {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    singleHitScore S x = if isolatesOne S x then 1 else 0 := by
  by_cases hx : isolatesOne S x
  · rw [ite_eq_left hx]
    obtain ⟨i, hi, hxi⟩ := hx
    unfold singleHitScore
    rw [sum_eq_single i]
    · exact ite_eq_left hxi
    · intro j hj hji
      unfold cubePattern
      apply ite_eq_right
      intro hxj
      have hh := (hxi i hi).symm.trans (hxj i hi)
      simp [singleBitPattern, Ne.symm hji] at hh
    · exact fun h => (h hi).elim
  · rw [ite_eq_right hx]
    unfold singleHitScore
    apply sum_eq_zero
    intro i hi
    unfold cubePattern
    exact ite_eq_right (fun h => hx ⟨i, hi, h⟩)

theorem bernoulliCubeLaw_isolatesOne (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (bernoulliCubeLaw n p hp hp1).probability (isolatesOne S) =
      (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
  unfold FiniteLaw.probability
  have heq : (fun x => if isolatesOne S x then (1 : ℝ) else 0) = singleHitScore S :=
    funext (fun x => (singleHitScore_eq_indicator S x).symm)
  rw [heq]
  exact bernoulliCubeLaw_singleHitScore n p hp hp1 S

theorem FiniteLaw.independent_failure {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (s : ℕ) :
    (FiniteLaw.independent (fun _ : Fin s => μ)).probability
      (fun x => ∀ i, ¬E (x i)) = (1 - μ.probability E) ^ s := by
  calc
    _ = ∏ _i : Fin s, μ.probability (fun x => ¬E x) :=
      FiniteLaw.independent_probability_all (fun _ : Fin s => μ) (fun _ x => ¬E x)
    _ = _ := by
      simp only [μ.probability_complement, prod_const, card_univ, Fintype.card_fin]

theorem FiniteLaw.independent_failure_le {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (s : ℕ)
    (hE : (1 / 8 : ℝ) ≤ μ.probability E) :
    (FiniteLaw.independent (fun _ : Fin s => μ)).probability
      (fun x => ∀ i, ¬E (x i)) ≤ (7 / 8 : ℝ) ^ s := by
  rw [μ.independent_failure]
  apply pow_le_pow_left₀
  · linarith [μ.probability_le_one E]
  · linarith

end TwoPointCorrelations
end MCircuitsCircuitIsolation

section MCircuitsCircuitRandomGate
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {n : ℕ}

lemma WalshDegreeLE.prod {ι : Type*} (I : Finset ι) (F : ι → BooleanCube n → ℝ)
    (d : ℕ) (hF : ∀ i ∈ I, WalshDegreeLE (F i) d) :
    WalshDegreeLE (fun x => ∏ i ∈ I, F i x) (d * I.card) := by
  induction I using Finset.induction_on with
  | empty => simpa using WalshDegreeLE.const (n := n) 1 0
  | @insert i I hi ih =>
    have hFi := hF i (mem_insert_self i I)
    have hI := ih (fun j hj => hF j (mem_insert_of_mem hj))
    have hh := hFi.mul hI
    have heq : (fun x => ∏ j ∈ insert i I, F j x) =
        fun x => F i x * ∏ j ∈ I, F j x := by
      funext x
      exact prod_insert hi
    rw [heq]
    convert hh using 1
    simp only [card_insert_of_notMem hi]
    ring

noncomputable def andGateFactor {k : ℕ} (S : Finset (Fin k)) (u : Fin k → ℝ) : ℝ :=
  1 - ∑ i ∈ S, (1 - u i)

noncomputable def andGatePolynomial {k r : ℕ}
    (S : Fin r → Finset (Fin k)) (u : Fin k → ℝ) : ℝ :=
  ∏ j, andGateFactor (S j) u

lemma WalshDegreeLE.andGateFactor {k : ℕ} (S : Finset (Fin k))
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ)
    (hP : ∀ i ∈ S, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun x => TwoPointCorrelations.andGateFactor S (fun i => P i x)) d := by
  have hsum := WalshDegreeLE.sum S (fun i x => 1 - P i x)
    (fun i hi => (WalshDegreeLE.const (n := n) 1 d).sub (hP i hi))
  exact (WalshDegreeLE.const (n := n) 1 d).sub hsum

lemma WalshDegreeLE.andGatePolynomial {k r : ℕ} (S : Fin r → Finset (Fin k))
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ)
    (hP : ∀ i, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun x => TwoPointCorrelations.andGatePolynomial S (fun i => P i x))
      (d * r) := by
  have hh := WalshDegreeLE.prod univ
    (fun j x => TwoPointCorrelations.andGateFactor (S j) (fun i => P i x)) d
      (fun j _ => WalshDegreeLE.andGateFactor (S j) P d (fun i _ => hP i))
  change WalshDegreeLE (fun x => ∏ j : Fin r,
    TwoPointCorrelations.andGateFactor (S j) (fun i => P i x)) (d * r)
  simpa only [card_univ, Fintype.card_fin] using hh

lemma andGateFactor_all_true {k : ℕ} (S : Finset (Fin k))
    (b : Fin k → Bool) (hb : ∀ i ∈ S, b i = true) :
    andGateFactor S (fun i => if b i then 1 else 0) = 1 := by
  unfold andGateFactor
  have hz : (∑ i ∈ S, (1 - (if b i then (1 : ℝ) else 0))) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [hb i hi]
  rw [hz, sub_zero]

lemma andGateFactor_one_false {k : ℕ} (S : Finset (Fin k))
    (b : Fin k → Bool) (hb : (S.filter (fun i => b i = false)).card = 1) :
    andGateFactor S (fun i => if b i then 1 else 0) = 0 := by
  unfold andGateFactor
  have heq : (∑ i ∈ S, (1 - (if b i then (1 : ℝ) else 0))) =
      ((S.filter (fun i => b i = false)).card : ℝ) := by
    calc
      _ = ∑ i ∈ S, (if b i = false then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro i _
        cases b i <;> norm_num
      _ = _ := by simp
  rw [heq, hb]
  norm_num

lemma andGatePolynomial_all_true {k r : ℕ} (S : Fin r → Finset (Fin k))
    (b : Fin k → Bool) (hb : ∀ i, b i = true) :
    andGatePolynomial S (fun i => if b i then 1 else 0) = 1 := by
  unfold andGatePolynomial
  have hf : ∀ j, andGateFactor (S j) (fun i => if b i then 1 else 0) = 1 :=
    fun j => andGateFactor_all_true (S j) b (fun i _ => hb i)
  simp only [hf, prod_const_one]

lemma andGatePolynomial_isolated_false {k r : ℕ} (S : Fin r → Finset (Fin k))
    (b : Fin k → Bool) (hb : ∃ j, ((S j).filter (fun i => b i = false)).card = 1) :
    andGatePolynomial S (fun i => if b i then 1 else 0) = 0 := by
  obtain ⟨j, hj⟩ := hb
  unfold andGatePolynomial
  exact prod_eq_zero (mem_univ j) (andGateFactor_one_false (S j) b hj)

end TwoPointCorrelations
end MCircuitsCircuitRandomGate

section MCircuitsCircuitRestrictionLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def restrictionBitLaw (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (Option Bool) where
  weight b := match b with | none => p | some _ => (1 - p) / 2
  nonneg b := by cases b <;> dsimp <;> positivity
  total := by simp [Fintype.sum_option]; ring

noncomputable def restrictionLaw (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (PartialAssignment n) :=
  FiniteLaw.independent (fun _ : Fin n => restrictionBitLaw p hp hp1)

theorem restrictionLaw_assign_weight {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (ρ : PartialAssignment n) (S : Finset (Fin n)) (hS : S ⊆ ρ.free)
    (x : BooleanCube n) :
    (restrictionLaw n p hp hp1.le).weight ρ =
      (2 * p / (1 - p)) ^ S.card *
        (restrictionLaw n p hp hp1.le).weight (ρ.assign S x) := by
  have hn : 1 - p ≠ 0 := by linarith
  have hpoint (i : Fin n) :
      (restrictionBitLaw p hp hp1.le).weight (ρ i) =
        (if i ∈ S then 2 * p / (1 - p) else 1) *
          (restrictionBitLaw p hp hp1.le).weight (ρ.assign S x i) := by
    by_cases hi : i ∈ S
    · have hρ := (mem_filter.mp (hS hi)).2
      simp only [restrictionBitLaw, PartialAssignment.assign, hi, hρ, ite_true]
      field_simp
    · simp [PartialAssignment.assign, hi]
  change (∏ i, (restrictionBitLaw p hp hp1.le).weight (ρ i)) = _
  simp_rw [hpoint]
  rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
  rfl

theorem FiniteLaw.probability_le_of_encoding {α β : Type*}
    [Fintype α] [Fintype β] (μ : FiniteLaw α) (E : α → Prop)
    (encode : α → α × β) (r : ℝ) (hr : 0 ≤ r)
    (hinj : ∀ x, E x → ∀ y, E y → encode x = encode y → x = y)
    (hweight : ∀ x, E x → μ.weight x ≤ r * μ.weight (encode x).1) :
    μ.probability E ≤ Fintype.card β * r := by
  calc
    μ.probability E = ∑ x ∈ (univ : Finset α).filter E, μ.weight x := by
      simp [FiniteLaw.probability, FiniteLaw.average, sum_filter, mul_ite]
    _ ≤ ∑ y : α × β, r * μ.weight y.1 := by
      apply sum_le_sum_of_injOn encode
      · intro x hx y hy h
        exact hinj x (mem_filter.mp hx).2 y (mem_filter.mp hy).2 h
      · exact fun _ _ => mem_univ _
      · exact fun x hx => hweight x (mem_filter.mp hx).2
      · exact fun y _ _ => mul_nonneg hr (μ.nonneg y.1)
    _ = Fintype.card β * r := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, μ.total]
      ring

end TwoPointCorrelations
end MCircuitsCircuitRestrictionLaw

section MCircuitsCircuitSamplingGrid
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def dyadicCubeLaw (n a : ℕ) : FiniteLaw (BooleanCube n) :=
  bernoulliCubeLaw n (1 / (2 : ℝ) ^ a) (by positivity)
    (by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
      simpa only [div_one] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow)

abbrev GateSamplingChoices (n k s : ℕ) := Fin (Nat.log 2 k + 3) → Fin s → BooleanCube n

noncomputable def gateSamplingLaw (n k s : ℕ) : FiniteLaw (GateSamplingChoices n k s) :=
  FiniteLaw.independent (fun a : Fin (Nat.log 2 k + 3) =>
    FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n a.val))

theorem gateSamplingLaw_failure (n k s : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (hSk : S.card ≤ k) :
    (gateSamplingLaw n k s).probability
      (fun x => ∀ a i, ¬isolatesOne S (x a i)) ≤ (7 / 8 : ℝ) ^ s := by
  obtain ⟨a, ha, hhit⟩ := exists_dyadic_single_hit k S.card hS.card_pos hSk
  let a₀ : Fin (Nat.log 2 k + 3) := ⟨a, by omega⟩
  have hsingle : (1 / 8 : ℝ) ≤ (dyadicCubeLaw n a).probability (isolatesOne S) := by
    simpa only [dyadicCubeLaw, bernoulliCubeLaw_isolatesOne] using hhit
  calc
    _ = ∏ b : Fin (Nat.log 2 k + 3),
      (FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n b.val)).probability
        (fun x => ∀ i, ¬isolatesOne S (x i)) :=
      FiniteLaw.independent_probability_all _ _
    (∏ b : Fin (Nat.log 2 k + 3),
      (FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n b.val)).probability
        (fun x => ∀ i, ¬isolatesOne S (x i))) ≤
        ∏ b : Fin (Nat.log 2 k + 3), if b = a₀ then (7 / 8 : ℝ) ^ s else 1 := by
      apply prod_le_prod₀
      · intro b _
        exact FiniteLaw.probability_nonneg _ _
      · intro b _
        by_cases hb : b = a₀
        · subst b
          rw [ite_eq_left rfl]
          exact (dyadicCubeLaw n a).independent_failure_le (isolatesOne S) s hsingle
        · rw [ite_eq_right hb]
          exact FiniteLaw.probability_le_one _ _
    _ = (7 / 8 : ℝ) ^ s := by simp

end TwoPointCorrelations
end MCircuitsCircuitSamplingGrid

section MCircuitsCircuitGateFailure
namespace TwoPointCorrelations

open Finset
open scoped Classical

def sampledCoordinates {k : ℕ} (x : BooleanCube k) : Finset (Fin k) :=
  univ.filter (fun i => x i = true)

def falseCoordinates {k : ℕ} (b : Fin k → Bool) : Finset (Fin k) :=
  univ.filter (fun i => b i = false)

noncomputable def sampledAndPolynomial {k s : ℕ}
    (x : GateSamplingChoices k k s) (u : Fin k → ℝ) : ℝ :=
  ∏ a, ∏ i, andGateFactor (sampledCoordinates (x a i)) u

noncomputable def boolAndValue {k : ℕ} (b : Fin k → Bool) : ℝ :=
  if ∀ i, b i = true then 1 else 0

lemma sampledAndPolynomial_degree {n k s : ℕ} (x : GateSamplingChoices k k s)
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ) (hP : ∀ i, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun y => sampledAndPolynomial x (fun i => P i y))
      (d * s * (Nat.log 2 k + 3)) := by
  have hinner (a : Fin (Nat.log 2 k + 3)) :
      WalshDegreeLE (fun y => ∏ i : Fin s,
        andGateFactor (sampledCoordinates (x a i)) (fun j => P j y)) (d * s) := by
    have hh := WalshDegreeLE.prod univ
      (fun i y => andGateFactor (sampledCoordinates (x a i)) (fun j => P j y)) d
        (fun i _ => WalshDegreeLE.andGateFactor _ P d (fun j _ => hP j))
    simpa only [card_univ, Fintype.card_fin] using hh
  have hh := WalshDegreeLE.prod univ
    (fun a y => ∏ i : Fin s,
      andGateFactor (sampledCoordinates (x a i)) (fun j => P j y)) (d * s)
      (fun a _ => hinner a)
  change WalshDegreeLE (fun y => ∏ a, ∏ i : Fin s,
    andGateFactor (sampledCoordinates (x a i)) (fun j => P j y)) _
  simpa only [card_univ, Fintype.card_fin] using hh

lemma isolatesOne_card {k : ℕ} {S : Finset (Fin k)} {x : BooleanCube k}
    (h : isolatesOne S x) : (S.filter (fun i => x i = true)).card = 1 := by
  obtain ⟨i, hi, hx⟩ := h
  have heq : S.filter (fun j => x j = true) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hj, htrue⟩
      have hh := hx j hj
      rw [htrue] at hh
      simpa [singleBitPattern] using hh.symm
    · intro hj
      subst j
      exact ⟨hi, by simpa [singleBitPattern] using hx i hi⟩
  rw [heq, card_singleton]

lemma sampled_false_card {k : ℕ} (b : Fin k → Bool) (x : BooleanCube k)
    (h : isolatesOne (falseCoordinates b) x) :
    ((sampledCoordinates x).filter (fun i => b i = false)).card = 1 := by
  have heq : (sampledCoordinates x).filter (fun i => b i = false) =
      (falseCoordinates b).filter (fun i => x i = true) := by
    ext i
    simp only [sampledCoordinates, falseCoordinates, mem_filter, mem_univ, true_and]
    tauto
  rw [heq]
  exact isolatesOne_card h

lemma sampledAndPolynomial_all_true {k s : ℕ} (x : GateSamplingChoices k k s)
    (b : Fin k → Bool) (hb : ∀ i, b i = true) :
    sampledAndPolynomial x (fun i => if b i then 1 else 0) = 1 := by
  unfold sampledAndPolynomial
  have hh (a : Fin (Nat.log 2 k + 3)) (i : Fin s) :
      andGateFactor (sampledCoordinates (x a i)) (fun j => if b j then 1 else 0) = 1 :=
    andGateFactor_all_true _ b (fun j _ => hb j)
  simp only [hh, prod_const_one]

lemma sampledAndPolynomial_isolated {k s : ℕ} (x : GateSamplingChoices k k s)
    (b : Fin k → Bool) (h : ∃ a i, isolatesOne (falseCoordinates b) (x a i)) :
    sampledAndPolynomial x (fun i => if b i then 1 else 0) = 0 := by
  obtain ⟨a, i, hi⟩ := h
  unfold sampledAndPolynomial
  apply prod_eq_zero (mem_univ a)
  apply prod_eq_zero (mem_univ i)
  exact andGateFactor_one_false _ b (sampled_false_card b (x a i) hi)

lemma sampledAndPolynomial_failure {k s : ℕ} (x : GateSamplingChoices k k s)
    (b : Fin k → Bool)
    (h : sampledAndPolynomial x (fun i => if b i then 1 else 0) ≠ boolAndValue b) :
    ∀ a i, ¬isolatesOne (falseCoordinates b) (x a i) := by
  have hn : ¬∀ i, b i = true := by
    intro hb
    apply h
    rw [sampledAndPolynomial_all_true x b hb]
    exact (ite_eq_left hb).symm
  intro a i hi
  apply h
  rw [sampledAndPolynomial_isolated x b ⟨a, i, hi⟩]
  exact (ite_eq_right hn).symm

end TwoPointCorrelations
end MCircuitsCircuitGateFailure

section MCircuitsCircuitGateApproximation
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_mono {α : Type*} [Fintype α]
    (μ : FiniteLaw α) {E F : α → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  unfold FiniteLaw.probability
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp [he, h x he]
  · simp [he]
    split_ifs <;> norm_num

theorem gate_pointwise_failure (k s : ℕ) (b : Fin k → Bool) :
    (gateSamplingLaw k k s).probability (fun x =>
      sampledAndPolynomial x (fun i => if b i then 1 else 0) ≠ boolAndValue b) ≤
        (7 / 8 : ℝ) ^ s := by
  by_cases hb : ∀ i, b i = true
  · have he (x : GateSamplingChoices k k s) :
        sampledAndPolynomial x (fun i => if b i then 1 else 0) = boolAndValue b := by
      rw [sampledAndPolynomial_all_true x b hb]
      unfold boolAndValue
      rw [ite_eq_left hb]
    have hz : (gateSamplingLaw k k s).probability (fun x =>
        sampledAndPolynomial x (fun i => if b i then 1 else 0) ≠ boolAndValue b) = 0 := by
      unfold FiniteLaw.probability
      simp only [he, ne_eq, not_true_eq_false, ite_false]
      exact FiniteLaw.average_const _ 0
    rw [hz]
    positivity
  · have hnonempty : (falseCoordinates b).Nonempty := by
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨i, ?_⟩
      simp only [falseCoordinates, mem_filter, mem_univ, true_and]
      cases hbi : b i <;> simp_all
    have hcard : (falseCoordinates b).card ≤ k := by
      exact (card_le_card (filter_subset _ _)).trans_eq (card_fin k)
    exact ((gateSamplingLaw k k s).probability_mono
      (fun x hx => sampledAndPolynomial_failure x b hx)).trans
        (gateSamplingLaw_failure k k s (falseCoordinates b) hnonempty hcard)

theorem exists_and_gate_approximation {α : Type*} [Fintype α]
    (ν : FiniteLaw α) (k s : ℕ) (b : α → Fin k → Bool) :
    ∃ x : GateSamplingChoices k k s,
      ν.probability (fun y =>
        sampledAndPolynomial x (fun i => if b y i then 1 else 0) ≠ boolAndValue (b y)) ≤
          (7 / 8 : ℝ) ^ s := by
  exact exists_choice_of_pointwise_failure (gateSamplingLaw k k s) ν _
    (fun y => gate_pointwise_failure k s (b y))

end TwoPointCorrelations
end MCircuitsCircuitGateApproximation

section MCircuitsCircuitIsolationEvent
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def certificateDisjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  (conjunction (fun i => (c i).negate)).negate

lemma certificateDisjunction_eval {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (certificateDisjunction c).eval x = true ↔ ∃ i, (c i).eval x = true := by
  rw [certificateDisjunction, negate_eval]
  simp only [ne_eq, conjunction_eval, negate_eval, not_forall, not_not]

lemma certificateDisjunction_depth {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (certificateDisjunction c).depth ≤ d + 1 := by
  simp only [certificateDisjunction, negate_depth]
  exact conjunction_depth _ (fun i => by simpa only [negate_depth] using hc i)

lemma certificateDisjunction_size {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : (certificateDisjunction c).size = 1 + ∑ i, (c i).size := by
  simp only [certificateDisjunction, negate_size, conjunction_size]

noncomputable def uniqueFalseTerm {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) : AC0Circuit n :=
  conjunction (fun j : S => if j = i then (c j).negate else c j)

lemma uniqueFalseTerm_eval {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) (x : BooleanCube n) :
    (uniqueFalseTerm c S i).eval x = true ↔
      (c i).eval x = false ∧ ∀ j : S, j ≠ i → (c j).eval x = true := by
  rw [uniqueFalseTerm, conjunction_eval]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · have hi := h i
      apply Bool.eq_false_iff.mpr
      simpa only [ite_true, negate_eval] using hi
    · simpa only [ite_eq_right hj] using h j
  · rintro ⟨hi, h⟩ j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, negate_eval, hi]
      decide
    · simpa only [ite_eq_right hj] using h j hj

noncomputable def uniqueFalseCircuit {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) : AC0Circuit n :=
  certificateDisjunction (fun i : S => uniqueFalseTerm c S i)

lemma uniqueFalseCircuit_eval {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (x : BooleanCube n) :
    (uniqueFalseCircuit c S).eval x = true ↔
      ∃ i : S, (c i).eval x = false ∧ ∀ j : S, j ≠ i → (c j).eval x = true := by
  simp only [uniqueFalseCircuit, certificateDisjunction_eval, uniqueFalseTerm_eval]

lemma uniqueFalseTerm_depth {n k d : ℕ} (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (S : Finset (Fin k)) (i : S) :
    (uniqueFalseTerm c S i).depth ≤ d + 1 := by
  apply conjunction_depth
  intro j
  split_ifs <;> simpa only [negate_depth] using hc j

lemma uniqueFalseCircuit_depth {n k d : ℕ} (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (S : Finset (Fin k)) :
    (uniqueFalseCircuit c S).depth ≤ d + 2 := by
  exact certificateDisjunction_depth _ (uniqueFalseTerm_depth c hc S)

lemma uniqueFalseTerm_size {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) :
    (uniqueFalseTerm c S i).size = 1 + ∑ j : S, (c j).size := by
  rw [uniqueFalseTerm, conjunction_size]
  congr 1
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp only [negate_size]

lemma uniqueFalseCircuit_size {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) :
    (uniqueFalseCircuit c S).size = 1 + S.card * (1 + ∑ j : S, (c j).size) := by
  simp only [uniqueFalseCircuit, certificateDisjunction_size, uniqueFalseTerm_size, sum_const,
    card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]

lemma uniqueFalseCircuit_size_le {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) :
    (uniqueFalseCircuit c S).size ≤ 1 + k * (1 + ∑ j, (c j).size) := by
  rw [uniqueFalseCircuit_size]
  have hcard : S.card ≤ k := (card_le_card (subset_univ S)).trans_eq (card_fin k)
  have hsum : ∑ j : S, (c j).size ≤ ∑ j, (c j).size := by
    calc
      _ = ∑ j ∈ S, (c j).size := sum_coe_sort S (fun j => (c j).size)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  exact Nat.add_le_add_left (Nat.mul_le_mul hcard (Nat.add_le_add_left hsum 1)) 1

end AC0Circuit

end TwoPointCorrelations
end MCircuitsCircuitIsolationEvent

section MCircuitsCircuitMixedLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def cubeDensityLaw {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) : FiniteLaw (BooleanCube n) where
  weight x := g x / Fintype.card (BooleanCube n)
  nonneg x := div_nonneg (hg x) (Nat.cast_nonneg _)
  total := by simpa only [← sum_div, cubeAverage] using hmean

lemma cubeDensityLaw_average {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (f : BooleanCube n → ℝ) :
    (cubeDensityLaw g hg hmean).average f = cubeAverage (fun x => g x * f x) := by
  unfold FiniteLaw.average cubeDensityLaw cubeAverage
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  ring

lemma half_uniform_density_mean {n : ℕ} (g : BooleanCube n → ℝ)
    (hmean : cubeAverage g = 1) :
    cubeAverage (fun x => (g x + 1) / 2) = 1 := by
  have heq : (fun x => (g x + 1) / 2) = fun x => (1 / 2 : ℝ) * (g x + 1) := by
    funext x
    ring
  rw [heq, cubeAverage_mul_const, cubeAverage_add, hmean, cubeAverage_const]
  norm_num

noncomputable def mixedCubeLaw {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) : FiniteLaw (BooleanCube n) :=
  cubeDensityLaw (fun x => (g x + 1) / 2) (fun x => by have hx := hg x; positivity)
    (half_uniform_density_mean g hmean)

lemma mixedCubeLaw_probability {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (E : BooleanCube n → Prop) :
    (mixedCubeLaw g hg hmean).probability E =
      ((cubeDensityLaw g hg hmean).probability E +
        cubeAverage (fun x => if E x then (1 : ℝ) else 0)) / 2 := by
  unfold mixedCubeLaw FiniteLaw.probability
  rw [cubeDensityLaw_average, cubeDensityLaw_average]
  have heq : (fun x => (g x + 1) / 2 * (if E x then (1 : ℝ) else 0)) =
      fun x => (1 / 2 : ℝ) *
        (g x * (if E x then (1 : ℝ) else 0) + (if E x then (1 : ℝ) else 0)) := by
    funext x
    ring
  rw [heq, cubeAverage_mul_const, cubeAverage_add]
  ring

theorem mixedCubeLaw_exception_bounds {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (E : BooleanCube n → Prop)
    {δ : ℝ} (hE : (mixedCubeLaw g hg hmean).probability E ≤ δ) :
    (cubeDensityLaw g hg hmean).probability E ≤ 2 * δ ∧
      cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ 2 * δ := by
  rw [mixedCubeLaw_probability] at hE
  have hμ := (cubeDensityLaw g hg hmean).probability_nonneg E
  have hU : 0 ≤ cubeAverage (fun x => if E x then (1 : ℝ) else 0) := by
    calc
      0 = cubeAverage (fun _ : BooleanCube n => (0 : ℝ)) := by simp
      _ ≤ _ := cubeAverage_mono (fun x => by split_ifs <;> norm_num)
  constructor <;> linarith

end TwoPointCorrelations
end MCircuitsCircuitMixedLaw

section MCircuitsCircuitRestrictionDistribution
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.independent_average_pair {n : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] (μ : Fin n → FiniteLaw α) (ν : Fin n → FiniteLaw β)
    (f : (Fin n → α) → (Fin n → β) → ℝ) :
    (independent (fun i => (μ i).product (ν i))).average
      (fun z => f (fun i => (z i).1) (fun i => (z i).2)) =
      (independent μ).average (fun x => (independent ν).average (f x)) := by
  let e : (Fin n → α × β) ≃ ((Fin n → α) × (Fin n → β)) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ z : (Fin n → α) × (Fin n → β),
        (independent (fun i => (μ i).product (ν i))).weight (fun i => (z.1 i, z.2 i)) *
          f z.1 z.2 := by
      exact (e.symm.sum_comp (fun z =>
        (independent (fun i => (μ i).product (ν i))).weight z *
          f (fun i => (z i).1) (fun i => (z i).2))).symm
    _ = _ := by
      simp only [average, independent, product, prod_mul_distrib, Fintype.sum_prod_type,
        mul_sum, mul_assoc]

lemma bernoulli_half_average {n : ℕ} (f : BooleanCube n → ℝ) :
    (bernoulliCubeLaw n (1 / 2) (by norm_num) (by norm_num)).average f = cubeAverage f := by
  have hw (x : BooleanCube n) :
      (bernoulliCubeLaw n (1 / 2) (by norm_num) (by norm_num)).weight x =
        (1 / 2 : ℝ) ^ n := by
    norm_num [bernoulliCubeLaw, FiniteLaw.independent, booleanLaw, one_div]
    simp only [one_div, inv_pow]
  simp only [FiniteLaw.average, hw, ← mul_sum]
  simp [cubeAverage, BooleanCube, div_eq_mul_inv, mul_comm]

def partialAssignmentOfMask {n : ℕ} (mask y : BooleanCube n) : PartialAssignment n :=
  fun i => if mask i then none else some (y i)

lemma partialAssignmentOfMask_apply {n : ℕ} (mask y x : BooleanCube n) :
    (partialAssignmentOfMask mask y).apply x = restrictCube (sampledCoordinates mask) y x := by
  funext i
  cases hi : mask i <;> simp [partialAssignmentOfMask, PartialAssignment.apply,
    restrictCube, sampledCoordinates, hi]

lemma restriction_pair_atom (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : Option Bool) :
    ((booleanLaw p hp hp1).product (booleanLaw (1 / 2) (by norm_num) (by norm_num))).probability
      (fun b => (if b.1 then none else some b.2) = z) =
        (restrictionBitLaw p hp hp1).weight z := by
  cases z with
  | none => simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
      booleanLaw, restrictionBitLaw, Fintype.sum_prod_type]; ring
  | some b => cases b <;>
      simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
        booleanLaw, restrictionBitLaw, Fintype.sum_prod_type] <;> ring

theorem restrictionLaw_average {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : PartialAssignment n → ℝ) :
    (restrictionLaw n p hp hp1).average f =
      (bernoulliCubeLaw n p hp hp1).average (fun mask =>
        cubeAverage (fun y => f (partialAssignmentOfMask mask y))) := by
  have hm := FiniteLaw.independent_average_map
    (fun _ : Fin n => (booleanLaw p hp hp1).product
      (booleanLaw (1 / 2) (by norm_num) (by norm_num)))
    (fun _ : Fin n => restrictionBitLaw p hp hp1)
    (fun _ b => if b.1 then none else some b.2)
    (fun _ z => restriction_pair_atom p hp hp1 z) f
  unfold restrictionLaw
  rw [← hm]
  change (FiniteLaw.independent (fun _ : Fin n => (booleanLaw p hp hp1).product
    (booleanLaw (1 / 2) (by norm_num) (by norm_num)))).average
      (fun z => f (partialAssignmentOfMask (fun i => (z i).1) (fun i => (z i).2))) = _
  refine (FiniteLaw.independent_average_pair (fun _ : Fin n => booleanLaw p hp hp1)
    (fun _ : Fin n => booleanLaw (1 / 2) (by norm_num) (by norm_num))
    (fun mask y => f (partialAssignmentOfMask mask y))).trans ?_
  apply congrArg (bernoulliCubeLaw n p hp hp1).average
  funext mask
  exact bernoulli_half_average _

end TwoPointCorrelations
end MCircuitsCircuitRestrictionDistribution

section MCircuitsCircuitRestrictionComposition
namespace TwoPointCorrelations

open Finset
open scoped Classical

def composeRestrictionBit (r s : Option Bool) : Option Bool :=
  match r with | none => s | some b => some b

def composeRestriction {n : ℕ} (ρ τ : PartialAssignment n) : PartialAssignment n :=
  fun i => composeRestrictionBit (ρ i) (τ i)

lemma composeRestriction_apply {n : ℕ} (ρ τ : PartialAssignment n) (x : BooleanCube n) :
    (composeRestriction ρ τ).apply x = ρ.apply (τ.apply x) := by
  funext i
  cases hρ : ρ i <;> simp [composeRestriction, composeRestrictionBit, PartialAssignment.apply, hρ]

lemma restriction_compose_atom (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (z : Option Bool) :
    ((restrictionBitLaw p hp hp1).product (restrictionBitLaw q hq hq1)).probability
      (fun b => composeRestrictionBit b.1 b.2 = z) =
      (restrictionBitLaw (p * q) (mul_nonneg hp hq) (by nlinarith)).weight z := by
  cases z with
  | none =>
    simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
      restrictionBitLaw, Fintype.sum_prod_type, Fintype.sum_option, composeRestrictionBit]
  | some b =>
    cases b <;>
      simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
        restrictionBitLaw, Fintype.sum_prod_type, Fintype.sum_option, composeRestrictionBit] <;>
      ring

theorem restrictionLaw_compose {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (f : PartialAssignment n → ℝ) :
    (restrictionLaw n p hp hp1).average (fun ρ =>
      (restrictionLaw n q hq hq1).average (fun τ => f (composeRestriction ρ τ))) =
        (restrictionLaw n (p * q) (mul_nonneg hp hq) (by nlinarith)).average f := by
  have hm := FiniteLaw.independent_average_map
    (fun _ : Fin n => (restrictionBitLaw p hp hp1).product (restrictionBitLaw q hq hq1))
    (fun _ : Fin n => restrictionBitLaw (p * q) (mul_nonneg hp hq) (by nlinarith))
    (fun _ b => composeRestrictionBit b.1 b.2)
    (fun _ z => restriction_compose_atom p q hp hp1 hq hq1 z) f
  have hpair := FiniteLaw.independent_average_pair
    (fun _ : Fin n => restrictionBitLaw p hp hp1)
    (fun _ : Fin n => restrictionBitLaw q hq hq1)
    (fun ρ τ => f (composeRestriction ρ τ))
  exact hpair.symm.trans hm

end TwoPointCorrelations
end MCircuitsCircuitRestrictionComposition

section MCircuitsCircuitSampleNorm
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma andGateFactor_abs_le {k : ℕ} (S : Finset (Fin k)) (u : Fin k → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    |andGateFactor S u| ≤ 1 + (k : ℝ) * (1 + B) := by
  have hcard : (S.card : ℝ) ≤ k := by
    exact_mod_cast (card_le_card (subset_univ S)).trans_eq (card_fin k)
  calc
    _ ≤ |(1 : ℝ)| + |∑ i ∈ S, (1 - u i)| := abs_sub _ _
    _ ≤ 1 + ∑ i ∈ S, |1 - u i| := by
      simpa only [abs_one] using add_le_add (le_refl (1 : ℝ))
        (abs_sum_le_sum_abs (fun i => 1 - u i) S)
    _ ≤ 1 + ∑ _i ∈ S, (1 + B) := by
      apply add_le_add (le_refl (1 : ℝ))
      apply sum_le_sum
      intro i _
      exact (abs_sub _ _).trans
        (by simpa only [abs_one] using (add_le_add (le_refl (1 : ℝ)) (hu i)))
    _ = 1 + (S.card : ℝ) * (1 + B) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (le_refl (1 : ℝ))
      (mul_le_mul_of_nonneg_right hcard (by positivity))

lemma sampledAndPolynomial_abs_le {k s : ℕ} (sample : GateSamplingChoices k k s)
    (u : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    |sampledAndPolynomial sample u| ≤
      (1 + (k : ℝ) * (1 + B)) ^ (s * (Nat.log 2 k + 3)) := by
  calc
    _ = ∏ a : Fin (Nat.log 2 k + 3), ∏ j : Fin s,
        |andGateFactor (sampledCoordinates (sample a j)) u| := by
      simp only [sampledAndPolynomial, abs_prod]
    _ ≤ ∏ _a : Fin (Nat.log 2 k + 3), ∏ _j : Fin s,
        (1 + (k : ℝ) * (1 + B)) := by
      apply prod_le_prod₀
      · intro a _
        exact prod_nonneg (fun _ _ => abs_nonneg _)
      · intro a _
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun j _ => andGateFactor_abs_le _ u hB hu)
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

end TwoPointCorrelations
end MCircuitsCircuitSampleNorm

section MCircuitsCircuitSamplingException
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma isolatesOne_false_iff {k : ℕ} (b mask : BooleanCube k) :
    isolatesOne (falseCoordinates b) mask ↔
      ∃ i : sampledCoordinates mask, b i = false ∧
        ∀ j : sampledCoordinates mask, j ≠ i → b j = true := by
  constructor
  · rintro ⟨i, hi, hm⟩
    have hbi : b i = false := (mem_filter.mp hi).2
    have hmi : mask i = true := by simpa [singleBitPattern] using hm i hi
    let v : sampledCoordinates mask := ⟨i, by simp [sampledCoordinates, hmi]⟩
    refine ⟨v, hbi, ?_⟩
    intro j hji
    have hval : j.val ≠ i := fun h => hji (Subtype.ext h)
    have hmj : mask j = true := (mem_filter.mp j.property).2
    cases hb : b j
    · have hj : j.val ∈ falseCoordinates b := by simp [falseCoordinates, hb]
      have ht := hm j hj
      simp [singleBitPattern, hval, hmj] at ht
    · rfl
  · rintro ⟨i, hbi, hj⟩
    refine ⟨i, by simp [falseCoordinates, hbi], ?_⟩
    intro j hjfalse
    have hbj : b j = false := (mem_filter.mp hjfalse).2
    by_cases hji : j = i.val
    · subst j
      have hmi : mask i = true := (mem_filter.mp i.property).2
      simpa [singleBitPattern] using hmi
    · have hmj : mask j = false := by
        cases hmask : mask j
        · rfl
        · let v : sampledCoordinates mask := ⟨j, by simp [sampledCoordinates, hmask]⟩
          have hne : v ≠ i := fun h => hji (congrArg Subtype.val h)
          have htrue := hj v hne
          rw [show b v = false from hbj] at htrue
          contradiction
      simp [singleBitPattern, hji, hmj]

namespace AC0Circuit

noncomputable def gateSamplingException {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c : Fin k → AC0Circuit n) : AC0Circuit n :=
  conjunction (fun flag : Bool => if flag then
    (certificateDisjunction (fun j : Fin (Nat.log 2 k + 3) × Fin s =>
      uniqueFalseCircuit c (sampledCoordinates (sample j.1 j.2)))).negate
    else (andGate c).negate)

lemma gateSamplingException_eval {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c : Fin k → AC0Circuit n)
    (x : BooleanCube n) :
    (gateSamplingException sample c).eval x = true ↔
      (¬∀ i, (c i).eval x = true) ∧
        ∀ a j, ¬isolatesOne (falseCoordinates (fun i => (c i).eval x)) (sample a j) := by
  simp only [gateSamplingException, conjunction_eval, Bool.forall_bool, Bool.false_eq_true,
    ite_false, ite_true, negate_eval, ne_eq, certificateDisjunction_eval, uniqueFalseCircuit_eval,
    eval, decide_eq_true_eq, not_exists, Prod.forall, isolatesOne_false_iff]

lemma gateSamplingException_depth {n k s d : ℕ}
    (sample : GateSamplingChoices k k s) (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) :
    (gateSamplingException sample c).depth ≤ d + 4 := by
  apply conjunction_depth
  intro flag
  cases flag
  · simp only [Bool.false_eq_true, ite_false, negate_depth, depth]
    have h := Finset.sup_le (fun i (_ : i ∈ univ) => hc i)
    omega
  · simp only [ite_true, negate_depth]
    apply certificateDisjunction_depth
    intro j
    exact uniqueFalseCircuit_depth c hc _

lemma gateSamplingException_size {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c : Fin k → AC0Circuit n) :
    (gateSamplingException sample c).size ≤
      3 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) := by
  rw [gateSamplingException, conjunction_size]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, negate_size,
    certificateDisjunction_size, size]
  have hsum : (∑ j : Fin (Nat.log 2 k + 3) × Fin s,
      (uniqueFalseCircuit c (sampledCoordinates (sample j.1 j.2))).size) ≤
        s * (Nat.log 2 k + 3) * (1 + k * (1 + ∑ i, (c i).size)) := by
    calc
      _ ≤ ∑ _j : Fin (Nat.log 2 k + 3) × Fin s,
          (1 + k * (1 + ∑ i, (c i).size)) :=
        sum_le_sum (fun j _ => uniqueFalseCircuit_size_le c _)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]; ring
  omega

end AC0Circuit

lemma sampledAndPolynomial_error_detected {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c : Fin k → AC0Circuit n)
    (x : BooleanCube n)
    (h : sampledAndPolynomial sample (fun i => (c i).indicator x) ≠
      (AC0Circuit.andGate c).indicator x) :
    (AC0Circuit.gateSamplingException sample c).eval x = true := by
  rw [AC0Circuit.gateSamplingException_eval]
  have hb : sampledAndPolynomial sample (fun i => if (c i).eval x then 1 else 0) ≠
      boolAndValue (fun i => (c i).eval x) := by
    simpa only [AC0Circuit.indicator, AC0Circuit.eval, decide_eq_true_eq, boolAndValue] using h
  refine ⟨?_, sampledAndPolynomial_failure sample _ hb⟩
  intro hall
  apply hb
  rw [sampledAndPolynomial_all_true sample _ hall]
  exact (ite_eq_left hall).symm

lemma gateSamplingException_pointwise_probability {n k : ℕ} (s : ℕ)
    (c : Fin k → AC0Circuit n) (x : BooleanCube n) :
    (gateSamplingLaw k k s).probability
      (fun sample => (AC0Circuit.gateSamplingException sample c).eval x = true) ≤
        (7 / 8 : ℝ) ^ s := by
  by_cases hall : ∀ i, (c i).eval x = true
  · have hz : (gateSamplingLaw k k s).probability
        (fun sample => (AC0Circuit.gateSamplingException sample c).eval x = true) = 0 := by
      have he (sample : GateSamplingChoices k k s) :
          ¬(AC0Circuit.gateSamplingException sample c).eval x = true := by
        intro h
        exact ((AC0Circuit.gateSamplingException_eval sample c x).mp h).1 hall
      unfold FiniteLaw.probability
      simp only [ite_eq_right (he _)]
      exact FiniteLaw.average_const (gateSamplingLaw k k s) 0
    rw [hz]
    positivity
  · have hnonempty : (falseCoordinates (fun i => (c i).eval x)).Nonempty := by
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨i, ?_⟩
      cases hb : (c i).eval x <;> simp_all [falseCoordinates]
    have hcard : (falseCoordinates (fun i => (c i).eval x)).card ≤ k := by
      exact (card_le_card (filter_subset _ _)).trans_eq (card_fin k)
    apply le_trans ((gateSamplingLaw k k s).probability_mono ?_)
      (gateSamplingLaw_failure k k s _ hnonempty hcard)
    intro sample hsample
    exact (AC0Circuit.gateSamplingException_eval sample c x).mp hsample |>.2

theorem exists_gateSamplingException_small {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n) :
    ∃ sample : GateSamplingChoices k k s,
      ν.probability (fun x => (AC0Circuit.gateSamplingException sample c).eval x = true) ≤
        (7 / 8 : ℝ) ^ s := by
  exact exists_choice_of_pointwise_failure (gateSamplingLaw k k s) ν _
    (gateSamplingException_pointwise_probability s c)

end TwoPointCorrelations
end MCircuitsCircuitSamplingException

section MCircuitsCircuitWalkImage
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace DNFQueryBlock

lemma image_eq_outside {n : ℕ} (ρ : PartialAssignment n) (bs : List (DNFQueryBlock n))
    (i : Fin n) (hi : i ∉ support bs) : image ρ bs i = ρ i := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    have hb : i ∉ b.queried := fun hb => hi (mem_union_left _ hb)
    have ht : i ∉ support bs := fun ht => hi (mem_union_right _ ht)
    rw [image, ih _ ht]
    simp [PartialAssignment.assign, hb]

lemma image_extends {n : ℕ} (ρ : PartialAssignment n) (bs : List (DNFQueryBlock n))
    (h : support bs ⊆ ρ.free) : ρ.Extends (image ρ bs) := by
  intro i b hb
  have hi : i ∉ support bs := by
    intro hi
    have hn := (mem_filter.mp (h hi)).2
    rw [hb] at hn
    cases hn
  rw [image_eq_outside ρ bs i hi, hb]

lemma image_free {n : ℕ} (ρ : PartialAssignment n) (bs : List (DNFQueryBlock n)) :
    (image ρ bs).free = ρ.free \ support bs := by
  induction bs generalizing ρ with
  | nil => simp [image, support]
  | cons b bs ih =>
    rw [image, ih, PartialAssignment.free_assign, support]
    ext i
    simp only [mem_sdiff, mem_union]
    tauto

lemma image_assign_comm {n : ℕ} (ρ : PartialAssignment n) (bs : List (DNFQueryBlock n))
    (S : Finset (Fin n)) (hS : Disjoint S (support bs)) (x : BooleanCube n) :
    image (ρ.assign S x) bs = (image ρ bs).assign S x := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    have hh := disjoint_union_right.mp hS
    rw [image, PartialAssignment.assign_comm ρ S b.queried hh.1, ih _ hh.2]
    rfl

lemma image_eq_assign {n : ℕ} (ρ : PartialAssignment n) (bs : List (DNFQueryBlock n)) :
    image ρ bs = ρ.assign (support bs) (fun i => (image ρ bs i).getD false) := by
  funext i
  by_cases hi : i ∈ support bs
  · have hn : image ρ bs i ≠ none := by
      intro hn
      have hf : i ∈ (image ρ bs).free := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [image_free] at hf
      exact (mem_sdiff.mp hf).2 hi
    cases hb : image ρ bs i with
    | none => exact False.elim (hn hb)
    | some b => simp [PartialAssignment.assign, hi, hb]
  · simp [PartialAssignment.assign, hi, image_eq_outside ρ bs i hi]

lemma image_compatible {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n)
    (bs : List (DNFQueryBlock n)) (hS : Disjoint C.support (support bs))
    (hC : C.Compatible ρ) : C.Compatible (image ρ bs) := by
  intro i hi
  have hn : i ∉ support bs := fun hs => Finset.disjoint_left.mp hS hi hs
  rw [image_eq_outside ρ bs i hn]
  exact hC i hi

end DNFQueryBlock

namespace CanonicalDNFWalk

lemma image_extends {n : ℕ} {F : List (CubeTerm n)} {ρ : PartialAssignment n}
    {bs : List (DNFQueryBlock n)} (h : CanonicalDNFWalk F ρ bs) :
    ρ.Extends (DNFQueryBlock.image ρ bs) :=
  DNFQueryBlock.image_extends ρ bs h.support_subset_free

lemma step_image_compatible {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : PartialAssignment n} {bs : List (DNFQueryBlock n)}
    (x : BooleanCube n) (hC : C.Compatible ρ)
    (h : CanonicalDNFWalk F (ρ.assign (C.live ρ) x) bs) :
    C.Compatible (DNFQueryBlock.image ρ (⟨C, C.live ρ, x⟩ :: bs)) := by
  have hd : Disjoint C.support (DNFQueryBlock.support bs) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact Finset.disjoint_left.mp (C.live_update_disjoint ρ x) hi
      (h.support_subset_free ht)
  apply DNFQueryBlock.image_compatible C _ bs hd
  intro i hi
  exact Or.inr (C.satisfied_assign_value ρ hC i hi)

lemma step_image_restore {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : PartialAssignment n} {bs : List (DNFQueryBlock n)}
    (x : BooleanCube n) (h : CanonicalDNFWalk F (ρ.assign (C.live ρ) x) bs) :
    (DNFQueryBlock.image ρ (⟨C, C.live ρ, x⟩ :: bs)).assign (C.live ρ) x =
      DNFQueryBlock.image (ρ.assign (C.live ρ) x) bs := by
  change (DNFQueryBlock.image (ρ.assign (C.live ρ) C.value) bs).assign (C.live ρ) x = _
  rw [← DNFQueryBlock.image_assign_comm _ bs _ (head_disjoint_tail x h)]
  congr 1
  funext i
  by_cases hi : i ∈ C.live ρ <;> simp [PartialAssignment.assign, hi]

theorem image_weight {n : ℕ} {F : List (CubeTerm n)} {ρ : PartialAssignment n}
    {bs : List (DNFQueryBlock n)} (h : CanonicalDNFWalk F ρ bs)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    (restrictionLaw n p hp hp1.le).weight ρ =
      (2 * p / (1 - p)) ^ DNFQueryBlock.length bs *
        (restrictionLaw n p hp hp1.le).weight (DNFQueryBlock.image ρ bs) := by
  have hw := restrictionLaw_assign_weight p hp hp1 ρ (DNFQueryBlock.support bs)
    h.support_subset_free (fun i => (DNFQueryBlock.image ρ bs i).getD false)
  rw [← DNFQueryBlock.image_eq_assign, ← h.length_eq_card_support] at hw
  exact hw

end CanonicalDNFWalk

end TwoPointCorrelations
end MCircuitsCircuitWalkImage

section MCircuitsCircuitWalkCode
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace DNFQueryBlock

lemma codes_cons {n : ℕ} (b : DNFQueryBlock n) (bs : List (DNFQueryBlock n)) :
    codes (b :: bs) = b.literalCode.map some ++ none :: codes bs := by
  simp [codes, code, List.append_assoc]

lemma codes_eq_nil_iff {n : ℕ} (bs : List (DNFQueryBlock n)) : codes bs = [] ↔ bs = [] := by
  cases bs with
  | nil => simp [codes]
  | cons b bs => simp [codes_cons]

end DNFQueryBlock

namespace CanonicalDNFWalk

lemma codes_length_le {n : ℕ} {F : List (CubeTerm n)} {ρ : PartialAssignment n}
    {bs : List (DNFQueryBlock n)} (h : CanonicalDNFWalk F ρ bs) :
    (DNFQueryBlock.codes bs).length ≤ 2 * DNFQueryBlock.length bs := by
  induction h with
  | nil => simp [DNFQueryBlock.codes, DNFQueryBlock.length]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ hne _ ih =>
    have hc : 1 ≤ (C.live ρ).card := card_pos.mpr hne
    simp only [DNFQueryBlock.codes_cons, List.length_append, List.length_map,
      List.length_cons, DNFQueryBlock.literalCode, Finset.length_sort,
      DNFQueryBlock.length]
    omega

lemma code_positions_le {n w : ℕ} {F : List (CubeTerm n)} {ρ : PartialAssignment n}
    {bs : List (DNFQueryBlock n)} (h : CanonicalDNFWalk F ρ bs)
    (hF : ∀ C ∈ F, C.support.card ≤ w) :
    ∀ z ∈ DNFQueryBlock.codes bs, ∀ a b, z = some (a, b) → a ≤ w := by
  induction h with
  | nil => simp [DNFQueryBlock.codes]
  | @skip C F ρ bs _ _ ih =>
    exact ih (fun D hD => hF D (List.mem_cons_of_mem C hD))
  | @step C F ρ bs x _ _ _ ih =>
    intro z hz a b hza
    rw [DNFQueryBlock.codes_cons] at hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hz
      obtain ⟨i, hi, hiq⟩ := List.mem_map.mp hq
      have hp : (C.slot i, x i) = (a, b) := Option.some.inj
        ((congrArg some hiq).trans (hqz.trans hza))
      have hslot : C.slot i = a := congrArg Prod.fst hp
      rw [← hslot]
      exact (C.slot_le i).trans (hF C (by simp))
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz] at hza
        cases hza
      · exact ih (fun D hD => hF D (List.mem_cons_of_mem C hD)) z hz a b hza

theorem image_code_injective {n : ℕ} {F : List (CubeTerm n)}
    {ρ τ : PartialAssignment n} {bs cs : List (DNFQueryBlock n)}
    (hρ : CanonicalDNFWalk F ρ bs) (hτ : CanonicalDNFWalk F τ cs)
    (hi : DNFQueryBlock.image ρ bs = DNFQueryBlock.image τ cs)
    (hc : DNFQueryBlock.codes bs = DNFQueryBlock.codes cs) : ρ = τ := by
  induction F generalizing ρ τ bs cs with
  | nil =>
    cases hρ
    cases hτ
    exact hi
  | cons C F ih =>
    by_cases hb : bs = []
    · subst bs
      have hc' : cs = [] := (DNFQueryBlock.codes_eq_nil_iff cs).mp hc.symm
      subst cs
      exact hi
    by_cases hd : cs = []
    · subst cs
      have hb' : bs = [] := (DNFQueryBlock.codes_eq_nil_iff bs).mp hc
      exact False.elim (hb hb')
    cases hρ with
    | nil => exact False.elim (hb rfl)
    | skip hC hρ =>
      cases hτ with
      | nil => exact False.elim (hd rfl)
      | skip hD hτ => exact ih hρ hτ hi hc
      | step y hD hne hτ =>
        have hbad := C.incompatible_mono hC hρ.image_extends
        apply False.elim
        apply hbad
        rw [hi]
        exact step_image_compatible y hD hτ
    | @step _ _ _ bs x hC hne hρ =>
      cases hτ with
      | nil => exact False.elim (hd rfl)
      | skip hD hτ =>
        have hbad := C.incompatible_mono hD hτ.image_extends
        apply False.elim
        apply hbad
        rw [← hi]
        exact step_image_compatible x hC hρ
      | @step _ _ _ cs y hD hne' hτ =>
        rw [DNFQueryBlock.codes_cons, DNFQueryBlock.codes_cons] at hc
        obtain ⟨hlit, hrest⟩ := separated_option_lists_injective _ _ _ _ hc
        obtain ⟨hS, hxy⟩ := DNFQueryBlock.literalCode_injective C (C.live ρ) (C.live τ)
          (filter_subset _ _) (filter_subset _ _) x y hlit
        have hr := congrArg (fun σ : PartialAssignment n => σ.assign (C.live ρ) x) hi
        rw [step_image_restore x hρ] at hr
        have hright :
            (DNFQueryBlock.image τ (⟨C, C.live τ, y⟩ :: cs)).assign (C.live ρ) x =
              DNFQueryBlock.image (τ.assign (C.live τ) y) cs := by
          rw [PartialAssignment.assign_congr_on _ _ x y hxy, hS]
          exact step_image_restore y hτ
        rw [hright] at hr
        have hnext := ih hρ hτ hr hrest
        apply PartialAssignment.assign_injective_of_free ρ τ (C.live ρ)
          (C.live_subset_free ρ) (by rw [hS]; exact C.live_subset_free τ) x y
        simpa only [hS] using hnext

end CanonicalDNFWalk

end TwoPointCorrelations
end MCircuitsCircuitWalkCode

section MCircuitsCircuitSwitchingMass
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem canonicalWalk_probability {n w h : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    (restrictionLaw n p hp hp1.le).probability
        (fun ρ => ∃ bs, CanonicalDNFWalk F ρ bs ∧ DNFQueryBlock.length bs = h) ≤
      ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) ^ h * (2 * p / (1 - p)) ^ h := by
  let E := fun ρ : PartialAssignment n =>
    ∃ bs, CanonicalDNFWalk F ρ bs ∧ DNFQueryBlock.length bs = h
  let pick (ρ : PartialAssignment n) (he : E ρ) := Classical.choose he
  have hpick (ρ : PartialAssignment n) (he : E ρ) :
      CanonicalDNFWalk F ρ (pick ρ he) ∧ DNFQueryBlock.length (pick ρ he) = h :=
    Classical.choose_spec he
  let code (ρ : PartialAssignment n) (he : E ρ) : BoundedRestrictionCode w (2 * h) :=
    packRestrictionCode w (2 * h) (DNFQueryBlock.codes (pick ρ he))
      (by rw [← (hpick ρ he).2]; exact (hpick ρ he).1.codes_length_le)
      ((hpick ρ he).1.code_positions_le hF)
  let empty : BoundedRestrictionCode w (2 * h) :=
    ⟨⟨0, Nat.succ_pos _⟩, Fin.elim0⟩
  let encode (ρ : PartialAssignment n) : PartialAssignment n × BoundedRestrictionCode w (2 * h) :=
    if he : E ρ then (DNFQueryBlock.image ρ (pick ρ he), code ρ he) else (ρ, empty)
  have hinj : ∀ ρ, E ρ → ∀ τ, E τ → encode ρ = encode τ → ρ = τ := by
    intro ρ hρ τ hτ heq
    have heq' : (DNFQueryBlock.image ρ (pick ρ hρ), code ρ hρ) =
        (DNFQueryBlock.image τ (pick τ hτ), code τ hτ) := by
      simpa only [encode, dite_eq_left hρ, dite_eq_left hτ] using heq
    have hc := congrArg (fun z : PartialAssignment n × BoundedRestrictionCode w (2 * h) =>
      readRestrictionCode z.2) heq'
    simp only [code, read_packRestrictionCode] at hc
    exact (hpick ρ hρ).1.image_code_injective (hpick τ hτ).1 (congrArg Prod.fst heq') hc
  have hr : 0 ≤ (2 * p / (1 - p)) ^ h := by positivity
  have hw : ∀ ρ, E ρ → (restrictionLaw n p hp hp1.le).weight ρ ≤
      (2 * p / (1 - p)) ^ h * (restrictionLaw n p hp hp1.le).weight (encode ρ).1 := by
    intro ρ he
    have heq := (hpick ρ he).1.image_weight p hp hp1
    rw [(hpick ρ he).2] at heq
    simpa only [encode, dite_eq_left he] using heq.le
  have hprob := (restrictionLaw n p hp hp1.le).probability_le_of_encoding E encode
    ((2 * p / (1 - p)) ^ h) hr hinj hw
  apply hprob.trans
  apply mul_le_mul_of_nonneg_right _ hr
  exact_mod_cast boundedRestrictionCode_card_queries w h

end TwoPointCorrelations
end MCircuitsCircuitSwitchingMass

section MBoundsBernoulliTail
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_lt_exp_bound {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (Z : A → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    μ.probability (fun x => a < Z x) ≤
      Real.exp (-t * a) * μ.average (fun x => Real.exp (t * Z x)) := by
  calc
    _ ≤ μ.average (fun x => Real.exp (t * Z x) * Real.exp (-t * a)) := by
      apply μ.average_mono
      intro x
      by_cases hx : a < Z x
      · rw [ite_eq_left hx, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith
      · rw [ite_eq_right hx]
        positivity
    _ = _ := by rw [μ.average_mul_const]; ring

noncomputable def booleanCount {ι : Type*} [Fintype ι] (a : ι → Bool) : ℝ :=
  ∑ i, if a i then 1 else 0

lemma booleanCount_eq_card {ι : Type*} [Fintype ι] (a : ι → Bool) :
    booleanCount a = ((univ.filter (fun i => a i = true)).card : ℝ) := by
  exact sum_boole (fun i => a i = true) univ

lemma booleanLaw_exp_average (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (booleanLaw q hq0 hq1).average (fun b => Real.exp (t * (if b then 1 else 0))) =
      1 + q * (Real.exp t - 1) := by
  simp [FiniteLaw.average, booleanLaw]
  ring

lemma independent_boolean_exp_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (t : ℝ) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => Real.exp (t * booleanCount a)) =
        ∏ i, (1 + q i * (Real.exp t - 1)) := by
  have he (a : ι → Bool) : Real.exp (t * booleanCount a) =
      ∏ i, Real.exp (t * (if a i then 1 else 0)) := by
    rw [booleanCount, mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [FiniteLaw.independent_average_product
    (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
    (fun _ b => Real.exp (t * (if b then 1 else 0)))]
  simp only [booleanLaw_exp_average]

lemma independent_boolean_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (t M : ℝ) (ht : 0 ≤ t) (hM : (∑ i, q i) ≤ M) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => Real.exp (t * booleanCount a)) ≤ Real.exp ((Real.exp t - 1) * M) := by
  rw [independent_boolean_exp_average]
  have hu : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  calc
    _ ≤ ∏ i, Real.exp (q i * (Real.exp t - 1)) := by
      apply prod_le_prod₀
      · intro i _
        exact add_nonneg zero_le_one (mul_nonneg (hq0 i) hu)
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (q i * (Real.exp t - 1))
    _ = Real.exp ((∑ i, q i) * (Real.exp t - 1)) := by
      rw [sum_mul, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem independent_boolean_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (t M a : ℝ) (ht : 0 ≤ t) (hM : (∑ i, q i) ≤ M) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => a < booleanCount b) ≤
        Real.exp ((Real.exp t - 1) * M - t * a) := by
  apply (FiniteLaw.probability_lt_exp_bound _ _ a t ht).trans
  calc
    _ ≤ Real.exp (-t * a) * Real.exp ((Real.exp t - 1) * M) :=
      mul_le_mul_of_nonneg_left (independent_boolean_exp_bound q hq0 hq1 t M ht hM)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MBoundsBernoulliTail

section MBoundsPaddingPairSampling
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingAvailableLaw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => paddingAvailabilityLaw p (hQ p p.property))

noncomputable def paddingDivisorLaw (Q : Finset ℕ) (a : Q → Bool) :
    FiniteLaw (Q → Bool) := FiniteLaw.independent (fun p => paddingSelectionLaw (a p))

noncomputable def paddingLog (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∑ p : Q, if b p then Real.log p else 0

def paddingTripleEquiv (Q : Finset ℕ) :
    (Q → Bool × (Bool × Bool)) ≃ ((Q → Bool) × ((Q → Bool) × (Q → Bool))) where
  toFun x := (fun p => (x p).1, fun p => (x p).2.1, fun p => (x p).2.2)
  invFun y p := (y.1 p, y.2.1 p, y.2.2 p)
  left_inv x := by funext p; rfl
  right_inv y := by rfl

lemma paddingPairLaw_weight (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (a b c : Q → Bool) :
    (paddingPairLaw Q hQ).weight (fun p => (a p, b p, c p)) =
      (paddingAvailableLaw Q hQ).weight a *
        (paddingDivisorLaw Q a).weight b * (paddingDivisorLaw Q a).weight c := by
  simp only [paddingPairLaw, paddingPairLocal, paddingAvailableLaw, paddingDivisorLaw,
    FiniteLaw.independent, FiniteLaw.dependentProduct, FiniteLaw.product]
  rw [prod_mul_distrib, prod_mul_distrib]
  ring

lemma paddingPairLaw_average_nested (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Bool) → (Q → Bool) → (Q → Bool) → ℝ) :
    (paddingPairLaw Q hQ).average
        (fun x => F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2)) =
      (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).average (fun c => F a b c))) := by
  calc
    _ = ∑ y : (Q → Bool) × ((Q → Bool) × (Q → Bool)),
        (paddingPairLaw Q hQ).weight (fun p => (y.1 p, y.2.1 p, y.2.2 p)) *
          F y.1 y.2.1 y.2.2 := by
      exact ((paddingTripleEquiv Q).symm.sum_comp
        (fun x => (paddingPairLaw Q hQ).weight x *
          F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, paddingPairLaw_weight, FiniteLaw.average, mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring

lemma paddingPairDifference_value (Q : Finset ℕ) (x : Q → Bool × (Bool × Bool)) :
    paddingDifferenceValue Q (fun p => paddingPairDifference (x p)) =
      paddingLog Q (fun p => (x p).2.1) - paddingLog Q (fun p => (x p).2.2) := by
  unfold paddingDifferenceValue paddingLog
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  cases hb : (x p).2.1 <;> cases hc : (x p).2.2 <;>
    simp [paddingPairDifference, paddingDifferenceStep, hb, hc]

theorem padding_pair_difference_average (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : ℝ → ℝ) :
    (paddingAvailableLaw Q hQ).average (fun a =>
      (paddingDivisorLaw Q a).average (fun b =>
        (paddingDivisorLaw Q a).average (fun c => F (paddingLog Q b - paddingLog Q c)))) =
      (paddingDifferenceLaw Q hQ).average (fun x => F (paddingDifferenceValue Q x)) := by
  rw [← paddingPairLaw_average_nested]
  simpa only [paddingPairDifference_value] using
    paddingPairLaw_average Q hQ (fun x => F (paddingDifferenceValue Q x))

end TwoPointCorrelations
end MBoundsPaddingPairSampling

end DyadicChowlaOai007
