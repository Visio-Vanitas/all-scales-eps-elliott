import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai08: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsPaddingTilt
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingOriginalPrimeLaw (p : ℕ) (hp : 2 ≤ p) : FiniteLaw Bool :=
  booleanLaw (1 / (p : ℝ)) (by positivity) (by
    apply (div_le_one (by exact_mod_cast (by omega : 0 < p))).mpr
    exact_mod_cast (by omega : 1 ≤ p))

noncomputable def paddingOriginalLaw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => paddingOriginalPrimeLaw p (hQ p p.property))

noncomputable def paddingTiltWeight (Q : Finset ℕ) (a : Q → Bool) : ℝ :=
  ∏ p : Q, if a p then 5 else 1

noncomputable def paddingTiltNormalizer (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))

lemma paddingTiltWeight_pos (Q : Finset ℕ) (a : Q → Bool) : 0 < paddingTiltWeight Q a := by
  apply prod_pos
  intro p _
  cases a p <;> norm_num

lemma paddingTiltNormalizer_pos (Q : Finset ℕ) : 0 < paddingTiltNormalizer Q := by
  apply prod_pos
  intro p _
  positivity

lemma padding_prime_tilt (p : ℕ) (hp : 2 ≤ p) (a : Bool) :
    (paddingOriginalPrimeLaw p hp).weight a * (if a then 5 else 1) =
      (paddingAvailabilityLaw p hp).weight a * (1 + 4 / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp4 : (p : ℝ) + 4 ≠ 0 := by positivity
  cases a <;> simp only [paddingOriginalPrimeLaw, paddingAvailabilityLaw, booleanLaw,
    Bool.false_eq_true, ↓reduceIte]
  all_goals field_simp <;> ring

lemma padding_tilt_weight (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (a : Q → Bool) :
    (paddingOriginalLaw Q hQ).weight a * paddingTiltWeight Q a =
      (paddingAvailableLaw Q hQ).weight a * paddingTiltNormalizer Q := by
  simp only [paddingOriginalLaw, paddingAvailableLaw, FiniteLaw.independent,
    paddingTiltWeight, paddingTiltNormalizer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact padding_prime_tilt p (hQ p p.property) (a p)

lemma padding_tilt_average (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Bool) → ℝ) :
    (paddingOriginalLaw Q hQ).average (fun a => paddingTiltWeight Q a * F a) =
      paddingTiltNormalizer Q * (paddingAvailableLaw Q hQ).average F := by
  simp only [FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, padding_tilt_weight]
  ring

lemma padding_tilt_total (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (paddingOriginalLaw Q hQ).average (paddingTiltWeight Q) = paddingTiltNormalizer Q := by
  simpa using padding_tilt_average Q hQ (fun _ => 1)

noncomputable def paddingDivisorCoefficient (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∏ p : Q, if b p then 4 else 1

def PaddingSelectionSupported (Q : Finset ℕ) (a b : Q → Bool) : Prop :=
  ∀ p, b p = true → a p = true

lemma padding_selection_atom (a b : Bool) :
    (paddingSelectionLaw a).weight b * (if a then 5 else 1) =
      if b then (if a then 4 else 0) else 1 := by
  cases a <;> cases b <;> norm_num [paddingSelectionLaw, booleanLaw]

lemma padding_divisor_weight (Q : Finset ℕ) (a b : Q → Bool) :
    (paddingDivisorLaw Q a).weight b * paddingTiltWeight Q a =
      if PaddingSelectionSupported Q a b then paddingDivisorCoefficient Q b else 0 := by
  simp only [paddingDivisorLaw, FiniteLaw.independent, paddingTiltWeight,
    ← prod_mul_distrib, padding_selection_atom]
  by_cases hs : PaddingSelectionSupported Q a b
  · rw [ite_eq_left hs]
    unfold paddingDivisorCoefficient
    apply prod_congr rfl
    intro p _
    cases hb : b p
    · simp
    · simp [hs p hb]
  · rw [ite_eq_right hs]
    change ¬ ∀ p : Q, b p = true → a p = true at hs
    push Not at hs
    obtain ⟨p, hb, ha⟩ := hs
    apply prod_eq_zero (mem_univ p)
    simp [hb, ha]

lemma paddingDivisorLaw_weight_eq (Q : Finset ℕ) (a b : Q → Bool) :
    (paddingDivisorLaw Q a).weight b =
      if PaddingSelectionSupported Q a b then
        paddingDivisorCoefficient Q b / paddingTiltWeight Q a else 0 := by
  have hw := paddingTiltWeight_pos Q a
  have hh := padding_divisor_weight Q a b
  by_cases hs : PaddingSelectionSupported Q a b
  · rw [ite_eq_left hs] at hh ⊢
    exact (eq_div_iff hw.ne').mpr hh
  · rw [ite_eq_right hs] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_right hw.ne'

end TwoPointCorrelations
end MBoundsPaddingTilt

section MBoundsPositivePrimeTilt
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def positiveCenterWeight (q : ι → ℝ) (S : Finset ι)
    (a : ι → Bool) : ℝ :=
  ∏ i, if i ∈ S then (if a i then 1 else 0) + q i else 1

noncomputable def positiveCenterNormalizer (q : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i, if i ∈ S then 2 * q i else 1

noncomputable def positiveCenterParameter (q : ι → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then (1 + q i) / 2 else q i

omit [Fintype ι] in
lemma positiveCenterParameter_nonneg (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, 0 ≤ q i) (i : ι) : 0 ≤ positiveCenterParameter q S i := by
  unfold positiveCenterParameter
  split_ifs
  · exact div_nonneg (add_nonneg zero_le_one (hq i)) (by norm_num)
  · exact hq i

omit [Fintype ι] in
lemma positiveCenterParameter_le_one (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, q i ≤ 1) (i : ι) : positiveCenterParameter q S i ≤ 1 := by
  unfold positiveCenterParameter
  split_ifs
  · linarith [hq i]
  · exact hq i

noncomputable def positiveCenterLaw (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : FiniteLaw (ι → Bool) :=
  FiniteLaw.independent (fun i => booleanLaw (positiveCenterParameter q S i)
    (positiveCenterParameter_nonneg q S hq0 i) (positiveCenterParameter_le_one q S hq1 i))

lemma positiveCenterWeight_eq (q : ι → ℝ) (S : Finset ι) (a : ι → Bool) :
    positiveCenterWeight q S a = ∏ i ∈ S, ((if a i then 1 else 0) + q i) := by
  simp only [positiveCenterWeight, ← prod_filter, filter_mem_eq_inter, univ_inter]

lemma positiveCenterNormalizer_eq (q : ι → ℝ) (S : Finset ι) :
    positiveCenterNormalizer q S = ∏ i ∈ S, 2 * q i := by
  simp only [positiveCenterNormalizer, ← prod_filter, filter_mem_eq_inter, univ_inter]

lemma positiveCenterNormalizer_nonneg (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, 0 ≤ q i) : 0 ≤ positiveCenterNormalizer q S := by
  unfold positiveCenterNormalizer
  apply prod_nonneg
  intro i _
  split_ifs
  · exact mul_nonneg (by norm_num) (hq i)
  · exact zero_le_one

lemma positive_center_tilt_weight (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (a : ι → Bool) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).weight a *
        positiveCenterWeight q S a =
      (positiveCenterLaw q S hq0 hq1).weight a * positiveCenterNormalizer q S := by
  simp only [FiniteLaw.independent, positiveCenterLaw, positiveCenterWeight,
    positiveCenterNormalizer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> cases a i <;>
    simp [positiveCenterParameter, hi, booleanLaw] <;> ring

lemma positive_center_tilt_average (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (F : (ι → Bool) → ℝ) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
        (fun a => positiveCenterWeight q S a * F a) =
      positiveCenterNormalizer q S * (positiveCenterLaw q S hq0 hq1).average F := by
  simp only [FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, positive_center_tilt_weight]
  ring

lemma positive_center_tilt_total (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
        (positiveCenterWeight q S) = positiveCenterNormalizer q S := by
  simpa only [mul_one, FiniteLaw.average_const] using
    positive_center_tilt_average q S hq0 hq1 (fun _ => 1)

lemma positiveCenterParameter_sum_le (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) :
    (∑ i, positiveCenterParameter q S i) ≤ (S.card : ℝ) + ∑ i, q i := by
  calc
    _ ≤ ∑ i, ((if i ∈ S then (1 : ℝ) else 0) + q i) := by
      apply sum_le_sum
      intro i _
      unfold positiveCenterParameter
      by_cases hi : i ∈ S
      · simp only [hi, ite_true]
        linarith [hq0 i]
      · simp only [hi, ite_false, zero_add, le_refl]
    _ = _ := by simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,
      univ_inter]

theorem positive_center_degree_tail (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (W : ℝ) (hW : 10 ≤ W) (hmass : (∑ i, q i) ≤ 2 * W * S.card) :
    (positiveCenterLaw q S hq0 hq1).probability
      (fun a => 6 * W * S.card < booleanCount a) ≤ Real.exp (-2 * W * S.card) := by
  have hJ : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hM : (∑ i, positiveCenterParameter q S i) ≤
      (S.card : ℝ) + 2 * W * S.card :=
    (positiveCenterParameter_sum_le q S hq0).trans (add_le_add le_rfl hmass)
  have hb := independent_boolean_tail (positiveCenterParameter q S)
    (positiveCenterParameter_nonneg q S hq0) (positiveCenterParameter_le_one q S hq1)
    1 ((S.card : ℝ) + 2 * W * S.card) (6 * W * S.card) (by norm_num) hM
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have he : Real.exp 1 - 1 ≤ (7 / 4 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hW0 : 0 ≤ W := by linarith
  have hM0 : 0 ≤ (S.card : ℝ) + 2 * W * S.card := add_nonneg hJ (mul_nonneg (mul_nonneg (by norm_num) hW0) hJ)
  have heM := mul_le_mul_of_nonneg_right he hM0
  nlinarith [mul_nonneg (sub_nonneg.mpr hW) hJ]

theorem positive_center_weighted_degree_tail (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (W : ℝ) (hW : 10 ≤ W) (hmass : (∑ i, q i) ≤ 2 * W * S.card) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => positiveCenterWeight q S a *
        if 6 * W * S.card < booleanCount a then 1 else 0) ≤
      positiveCenterNormalizer q S * Real.exp (-2 * W * S.card) := by
  rw [positive_center_tilt_average]
  exact mul_le_mul_of_nonneg_left (positive_center_degree_tail q S hq0 hq1 W hW hmass)
    (positiveCenterNormalizer_nonneg q S hq0)

end TwoPointCorrelations
end MBoundsPositivePrimeTilt

section MBoundsPrimePartialSummation
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def partialCoefficientSum (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n

theorem centered_partial_summation (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (partialCoefficientSum c b - α * b) -
      f a * (partialCoefficientSum c a - α * a) -
      ∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * partialCoefficientSum c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * partialCoefficientSum c b - f a * partialCoefficientSum c a -
      ∫ t in a..b, deriv f t * partialCoefficientSum c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)) =
      (∫ t in a..b, deriv f t * partialCoefficientSum c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts

theorem modFive_centered_partial_summation (one : Bool) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * modFiveLogWeight one n) -
        modFiveDensity one * (∫ t in a..b, f t) =
      f b * (modFiveTheta one b - modFiveDensity one * b) -
      f a * (modFiveTheta one a - modFiveDensity one * a) -
      ∫ t in a..b, deriv f t * (modFiveTheta one t - modFiveDensity one * t) :=
  centered_partial_summation (modFiveLogWeight one) (modFiveDensity one) a b ha hab f hf hdf

end TwoPointCorrelations
end MBoundsPrimePartialSummation

section MBoundsRoughSieveProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

def avoidsPrimeSet (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬p ∣ n

def fourFormsAvoidPrimeSet (P : Finset ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  avoidsPrimeSet P x.1 ∧ avoidsPrimeSet P x.2.1 ∧ avoidsPrimeSet P x.2.2 ∧
    ∀ p ∈ P, ¬(p : ℤ) ∣ (x.1 : ℤ) + x.2.1 - x.2.2

lemma primeSet_pairwise_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))

lemma avoidsPrimeSet_iff_residues (P : Finset ℕ) (n : ℕ) :
    avoidsPrimeSet P n ↔ ∀ p : P, (n : ZMod (p : ℕ)) ≠ 0 := by
  simp only [avoidsPrimeSet, Subtype.forall, ne_eq, ZMod.natCast_eq_zero_iff]

lemma fourFormsAvoidPrimeSet_iff_residues (P : Finset ℕ)
    [∀ p : P, NeZero (p : ℕ)] (x : ℕ × ℕ × ℕ) :
    fourFormsAvoidPrimeSet P x ↔ ∀ p : P,
      ¬fourFormBad ((x.1 : ZMod (p : ℕ)), (x.2.1 : ZMod (p : ℕ)),
        (x.2.2 : ZMod (p : ℕ))) := by
  have hlast (p : P) :
      ((x.1 : ZMod (p : ℕ)) + (x.2.1 : ZMod (p : ℕ)) - (x.2.2 : ZMod (p : ℕ)) = 0) ↔
      (p : ℤ) ∣ (x.1 : ℤ) + x.2.1 - x.2.2 := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using
      ZMod.intCast_zmod_eq_zero_iff_dvd ((x.1 : ℤ) + x.2.1 - x.2.2) (p : ℕ)
  simp only [fourFormsAvoidPrimeSet, avoidsPrimeSet_iff_residues,
    fourFormBad, not_or, hlast, forall_and, Subtype.forall]

theorem rough_interval_probability (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A N : ℕ) [NeZero N] (r : ℕ) (L C Y : ℝ) (hL : 1 ≤ L) (hY : 0 ≤ Y)
    (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log L)
    (hr : 220 * Real.log L ≤ (2 * r + 1 : ℕ)) :
    (uniformFiniteLaw (Fin N)).probability (fun j => avoidsPrimeSet P (A + j.val)) ≤
      Real.exp C * L ^ (-99 / 100 : ℝ) + L ^ (-100 : ℝ) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_interval_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => avoidsPrimeSet P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, avoidsPrimeSet_iff_residues]
  simp only [he, oneFormBadDensity, Fintype.card_coe] at hh
  have hsum : (∑ p : P, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))]
    exact hupper
  have ht := elementarySymmetric_log_tail (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) L hL hsum hr
  have hp := oneForm_product_scale P (fun p hp => (hP p hp).two_le)
    L C (zero_lt_one.trans_le hL) hlower
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  exact hh.trans (by gcongr)

theorem rough_cube_probability (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N] (r : ℕ) (L C Y : ℝ)
    (hL : 1 ≤ L) (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L)
    (hr : 220 * Real.log L ≤ (2 * r + 1 : ℕ)) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability (fun j =>
      fourFormsAvoidPrimeSet P (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) + L ^ (-100 : ℝ) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_cube_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ => fourFormBad) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N × Fin N × Fin N =>
      fourFormBad (((A.1 + j.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.1 + j.2.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (p : ℕ)))) =
      (fun j => fourFormsAvoidPrimeSet P
        (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, fourFormsAvoidPrimeSet_iff_residues]
  change _ ≤ (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) +
    elementarySymmetric univ (fun p : P => fourFormBadDensity (p : ℕ)) (2 * r + 1) + _ at hh
  rw [he] at hh
  simp only [Fintype.card_coe] at hh
  have hsum : (∑ p : P, fourFormBadDensity (p : ℕ)) ≤ 5 * Real.log L := by
    calc
      _ ≤ ∑ p : P, 4 / (p : ℝ) :=
        sum_le_sum (fun p _ => (fourFormBadDensity_bounds (p : ℕ)).2)
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
        rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
          (fun p => 4 / (p : ℝ))]
        simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      _ ≤ _ := by linarith
  have ht := elementarySymmetric_log_tail (univ : Finset P)
    (fun p => fourFormBadDensity (p : ℕ)) (fun p _ => fourFormBadDensity_nonneg _)
    (2 * r + 1) L hL hsum hr
  have hp := fourForm_product_scale P (fun p hp => (hP p hp).two_le)
    L C (zero_lt_one.trans_le hL) hlower
  exact hh.trans (by gcongr)

end TwoPointCorrelations
end MBoundsRoughSieveProbability

section MBoundsRoughCutoffProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem rough_interval_probability_cutoff (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A N : ℕ) [NeZero N] (r : ℕ) (B C X Y : ℝ) (hB : 1 ≤ B) (hX : 0 < X)
    (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : Real.log X - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log B)
    (hr : 220 * Real.log B ≤ (2 * r + 1 : ℕ)) :
    (uniformFiniteLaw (Fin N)).probability (fun j => avoidsPrimeSet P (A + j.val)) ≤
      Real.exp C / X + B ^ (-100 : ℝ) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_interval_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => avoidsPrimeSet P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, avoidsPrimeSet_iff_residues]
  simp only [he, oneFormBadDensity, Fintype.card_coe] at hh
  have hsum : (∑ p : P, 1 / (p : ℝ)) ≤ 5 * Real.log B := by
    rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))]
    exact hupper
  have ht := elementarySymmetric_log_tail (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) B hB hsum hr
  have hp : (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp C / X := by
    apply (oneForm_product_bound P (fun p hp => (hP p hp).two_le)).trans
    calc
      _ ≤ Real.exp (C - Real.log X) := Real.exp_le_exp.mpr (by linarith only [hlower])
      _ = _ := by rw [Real.exp_sub, Real.exp_log hX]
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  exact hh.trans (by gcongr)

theorem rough_cube_probability_cutoff (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N] (r : ℕ) (B C X Y : ℝ)
    (hB : 1 ≤ B) (hX : 0 < X) (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : Real.log X - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log B)
    (hr : 220 * Real.log B ≤ (2 * r + 1 : ℕ)) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability (fun j =>
      fourFormsAvoidPrimeSet P (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) ≤
      Real.exp (4 * C + 6) / X ^ 4 + B ^ (-100 : ℝ) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_cube_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ => fourFormBad) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N × Fin N × Fin N =>
      fourFormBad (((A.1 + j.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.1 + j.2.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (p : ℕ)))) =
      (fun j => fourFormsAvoidPrimeSet P
        (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, fourFormsAvoidPrimeSet_iff_residues]
  change _ ≤ (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) +
    elementarySymmetric univ (fun p : P => fourFormBadDensity (p : ℕ)) (2 * r + 1) + _ at hh
  rw [he] at hh
  simp only [Fintype.card_coe] at hh
  have hsum : (∑ p : P, fourFormBadDensity (p : ℕ)) ≤ 5 * Real.log B := by
    calc
      _ ≤ ∑ p : P, 4 / (p : ℝ) :=
        sum_le_sum (fun p _ => (fourFormBadDensity_bounds (p : ℕ)).2)
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
        rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
          (fun p => 4 / (p : ℝ))]
        simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      _ ≤ _ := by linarith
  have ht := elementarySymmetric_log_tail (univ : Finset P)
    (fun p => fourFormBadDensity (p : ℕ)) (fun p _ => fourFormBadDensity_nonneg _)
    (2 * r + 1) B hB hsum hr
  have hp : (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp (4 * C + 6) / X ^ 4 := by
    apply (fourForm_product_bound P (fun p hp => (hP p hp).two_le)).trans
    calc
      _ = Real.exp (6 - 4 * ∑ p ∈ P, 1 / (p : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (4 * C + 6 - 4 * Real.log X) :=
        Real.exp_le_exp.mpr (by linarith only [hlower])
      _ = _ := by
        rw [Real.exp_sub]
        have he : Real.exp (4 * Real.log X) = X ^ 4 := by
          calc
            _ = (Real.exp (Real.log X)) ^ (4 : ℕ) := Real.exp_nat_mul (Real.log X) 4
            _ = _ := by rw [Real.exp_log hX]
        rw [he]
  exact hh.trans (by gcongr)

end TwoPointCorrelations
end MBoundsRoughCutoffProbability

section MBoundsRoughSieveCounts
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma uniformFiniteLaw_probability {α : Type*} [Fintype α] [Nonempty α]
    (E : α → Prop) : (uniformFiniteLaw α).probability E =
      ((univ.filter E).card : ℝ) / Fintype.card α := by
  simp only [FiniteLaw.probability, FiniteLaw.average, uniformFiniteLaw, ← mul_sum,
    sum_boole]
  ring

noncomputable def roughIntervalSamples (P : Finset ℕ) (A N : ℕ) : Finset (Fin N) :=
  univ.filter (fun j => avoidsPrimeSet P (A + j.val))

noncomputable def roughCubeSamples (P : Finset ℕ) (A : ℕ × ℕ × ℕ) (N : ℕ) :
    Finset (Fin N × Fin N × Fin N) :=
  univ.filter (fun j => fourFormsAvoidPrimeSet P
    (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val))

lemma roughIntervalSamples_probability (P : Finset ℕ) (A N : ℕ) [NeZero N] :
    (roughIntervalSamples P A N).card = (N : ℝ) *
      (uniformFiniteLaw (Fin N)).probability (fun j => avoidsPrimeSet P (A + j.val)) := by
  rw [uniformFiniteLaw_probability]
  simp only [Fintype.card_fin, roughIntervalSamples]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN]

lemma roughCubeSamples_probability (P : Finset ℕ) (A : ℕ × ℕ × ℕ) (N : ℕ)
    [NeZero N] :
    (roughCubeSamples P A N).card = (N : ℝ) ^ 3 *
      (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
        (fun j => fourFormsAvoidPrimeSet P
          (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) := by
  rw [uniformFiniteLaw_probability]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, roughCubeSamples]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN]

theorem rough_subset_card_le (P Z : Finset ℕ) (A N : ℕ)
    (hZ : ∀ z ∈ Z, A ≤ z ∧ z < A + N ∧ avoidsPrimeSet P z) :
    Z.card ≤ (roughIntervalSamples P A N).card := by
  let offset (z : Z) : Fin N := ⟨(z : ℕ) - A, by
    have hz := hZ z z.property
    omega⟩
  let f : Z → roughIntervalSamples P A N := fun z => ⟨offset z, by
    have hz := hZ z z.property
    simp only [roughIntervalSamples, mem_filter, mem_univ, true_and]
    change avoidsPrimeSet P (A + ((z : ℕ) - A))
    rw [Nat.add_sub_of_le hz.1]
    exact hz.2.2⟩
  have hf : Function.Injective f := by
    intro z w he
    have hv := congrArg (fun t : roughIntervalSamples P A N => (t : Fin N).val) he
    have hz := hZ z z.property
    have hw := hZ w w.property
    apply Subtype.ext
    change (z : ℕ) - A = (w : ℕ) - A at hv
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

noncomputable def additiveQuadruples (Z : Finset ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)

lemma mem_additiveQuadruples {Z : Finset ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)}
    (hq : q ∈ additiveQuadruples Z) :
    q.1.1 ∈ Z ∧ q.1.2 ∈ Z ∧ q.2.1 ∈ Z ∧ q.2.2 ∈ Z ∧
      q.1.1 + q.1.2 = q.2.1 + q.2.2 := by
  simpa only [additiveQuadruples, mem_filter, mem_product, and_assoc] using hq

theorem rough_additiveQuadruples_card_le (P Z : Finset ℕ) (A N : ℕ)
    (hZ : ∀ z ∈ Z, A ≤ z ∧ z < A + N ∧ avoidsPrimeSet P z) :
    (additiveQuadruples Z).card ≤ (roughCubeSamples P (A, A, A) N).card := by
  let Q := additiveQuadruples Z
  have hq (q : Q) := mem_additiveQuadruples q.property
  let off (z : ℕ) (hz : z ∈ Z) : Fin N := ⟨z - A, by have := hZ z hz; omega⟩
  let f : Q → roughCubeSamples P (A, A, A) N := fun q =>
    ⟨(off q.val.1.1 (hq q).1, off q.val.1.2 (hq q).2.1,
        off q.val.2.1 (hq q).2.2.1), by
      have h₁ := hZ q.val.1.1 (hq q).1
      have h₂ := hZ q.val.1.2 (hq q).2.1
      have h₃ := hZ q.val.2.1 (hq q).2.2.1
      have h₄ := hZ q.val.2.2 (hq q).2.2.2.1
      simp only [roughCubeSamples, mem_filter, mem_univ, true_and]
      change fourFormsAvoidPrimeSet P
        (A + (q.val.1.1 - A), A + (q.val.1.2 - A), A + (q.val.2.1 - A))
      rw [Nat.add_sub_of_le h₁.1, Nat.add_sub_of_le h₂.1, Nat.add_sub_of_le h₃.1]
      refine ⟨h₁.2.2, h₂.2.2, h₃.2.2, ?_⟩
      intro p hp hd
      have he : (q.val.1.1 : ℤ) + q.val.1.2 - q.val.2.1 = q.val.2.2 := by
        have := (hq q).2.2.2.2
        omega
      rw [he] at hd
      exact h₄.2.2 p hp (Int.natCast_dvd_natCast.mp hd)⟩
  have hf : Function.Injective f := by
    intro q r he
    have he₁ := congrArg (fun t : roughCubeSamples P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).1).val) he
    have he₂ := congrArg (fun t : roughCubeSamples P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).2.1).val) he
    have he₃ := congrArg (fun t : roughCubeSamples P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).2.2).val) he
    change q.val.1.1 - A = r.val.1.1 - A at he₁
    change q.val.1.2 - A = r.val.1.2 - A at he₂
    change q.val.2.1 - A = r.val.2.1 - A at he₃
    have hq₁ := (hZ q.val.1.1 (hq q).1).1
    have hq₂ := (hZ q.val.1.2 (hq q).2.1).1
    have hq₃ := (hZ q.val.2.1 (hq q).2.2.1).1
    have hr₁ := (hZ r.val.1.1 (hq r).1).1
    have hr₂ := (hZ r.val.1.2 (hq r).2.1).1
    have hr₃ := (hZ r.val.2.1 (hq r).2.2.1).1
    have hqe := (hq q).2.2.2.2
    have hre := (hq r).2.2.2.2
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext <;> omega
    · apply Prod.ext <;> omega
  simpa only [Q, Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem roughFourier_bounds_of_sieve (P Z : Finset ℕ) (D h : ℕ) [NeZero D]
    (hh : 0 < h) (L U V : ℝ)
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧ avoidsPrimeSet P z)
    (h₁ : (uniformFiniteLaw (Fin D)).probability
      (fun j => avoidsPrimeSet P (D + j.val)) ≤ U * L ^ (-99 / 100 : ℝ))
    (h₄ : (uniformFiniteLaw (Fin D × Fin D × Fin D)).probability
      (fun j => fourFormsAvoidPrimeSet P
        (D + j.1.val, D + j.2.1.val, D + j.2.2.val)) ≤ V * L ^ (-99 / 25 : ℝ)) :
    (∀ θ, ‖roughFourierPolynomial Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ)) ∧
      (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * L ^ (-99 / 25 : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hzr (z : ℕ) (hz : z ∈ Z) : (D : ℝ) ≤ z := by exact_mod_cast (hZ z hz).1
  have hc : (Z.card : ℝ) ≤ (D : ℝ) * (U * L ^ (-99 / 100 : ℝ)) := by
    calc
      _ ≤ ((roughIntervalSamples P D D).card : ℝ) := by
        exact_mod_cast rough_subset_card_le P Z D D hZ
      _ = _ := roughIntervalSamples_probability P D D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hD.le
  have hq : ((additiveQuadruples Z).card : ℝ) ≤
      (D : ℝ) ^ 3 * (V * L ^ (-99 / 25 : ℝ)) := by
    calc
      _ ≤ ((roughCubeSamples P (D, D, D) D).card : ℝ) := by
        exact_mod_cast rough_additiveQuadruples_card_le P Z D D hZ
      _ = _ := roughCubeSamples_probability P (D, D, D) D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  constructor
  · intro θ
    apply (norm_roughFourierPolynomial_le Z h (D : ℝ) hD hzr θ).trans
    exact (div_le_iff₀ hD).mpr (by nlinarith only [hc])
  · calc
      _ ≤ ((additiveQuadruples Z).card : ℝ) * ((D : ℝ)⁻¹) ^ 4 :=
        roughFourierPolynomial_fourth_moment_le Z h hh (D : ℝ) hD hzr
      _ ≤ ((D : ℝ) ^ 3 * (V * L ^ (-99 / 25 : ℝ))) * ((D : ℝ)⁻¹) ^ 4 :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by field_simp

end TwoPointCorrelations
end MBoundsRoughSieveCounts

section MBoundsSieveScale
namespace TwoPointCorrelations

open Filter

theorem eventually_sieve_boundary_exponent (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (K * L ^ (99 / 100 : ℝ) * Real.log L - L ^ (199 / 200 : ℝ)) ≤
        L ^ (-100 : ℝ) := by
  have hden : 0 < K + 100 := by linarith
  have hs := (isLittleO_log_rpow_atTop
    (show 0 < (1 / 200 : ℝ) by norm_num)).bound (show 0 < 1 / (K + 100) by positivity)
  filter_upwards [eventually_ge_atTop 1, hs] with L hL hsL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hsL
  have hc : Real.log L * (K + 100) ≤ L ^ (1 / 200 : ℝ) := by
    apply (le_div_iff₀ hden).mp
    convert hsL using 1
    ring
  have hm := mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg hLp.le (99 / 100 : ℝ))
  have he : L ^ (1 / 200 : ℝ) * L ^ (99 / 100 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hm
  have hx : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlogx : 100 * Real.log L ≤ 100 * L ^ (99 / 100 : ℝ) * Real.log L := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ 100 * Real.log L by positivity)
    nlinarith only [hh]
  rw [Real.rpow_def_of_pos hLp (-100 : ℝ)]
  apply Real.exp_le_exp.mpr
  nlinarith

end TwoPointCorrelations
end MBoundsSieveScale

section MBoundsSieveBoundaryScale
namespace TwoPointCorrelations

open Filter

lemma sieve_boundary_numerator (X T C C₀ B : ℝ) (R : ℕ)
    (hX : 1 ≤ X) (hT : 1 ≤ T) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hBexp : B ≤ Real.exp (3 * X)) (hR : (R : ℝ) ≤ C * T) :
    C₀ * (R + 1 : ℕ) * B ^ R ≤ Real.exp ((C₀ + 4 * C) * X * T) := by
  have hXT : 1 ≤ X * T := by nlinarith
  have hpow : B ^ R ≤ Real.exp ((R : ℝ) * (3 * X)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB hBexp R
  have hRexp : (R + 1 : ℕ) ≤ Real.exp (R : ℝ) := by
    exact_mod_cast Real.add_one_le_exp (R : ℝ)
  have hCexp : C₀ ≤ Real.exp C₀ := by linarith [Real.add_one_le_exp C₀]
  calc
    _ ≤ Real.exp C₀ * Real.exp (R : ℝ) * Real.exp ((R : ℝ) * (3 * X)) := by
      gcongr
    _ = Real.exp (C₀ + (R : ℝ) + (R : ℝ) * (3 * X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₀ : C₀ ≤ C₀ * (X * T) := by nlinarith
      have h₁ : (R : ℝ) ≤ C * X * T := by
        have hh := mul_le_mul_of_nonneg_left hX (mul_nonneg hC (by linarith : 0 ≤ T))
        nlinarith
      have h₂ := mul_le_mul_of_nonneg_right hR (show 0 ≤ 3 * X by linarith)
      nlinarith

lemma sieve_base_le_exp (X Y n : ℝ) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (_hn : 0 ≤ n) (hnY : n ≤ Y) (hYexp : Y ≤ Real.exp X) :
    n * Y + 1 ≤ Real.exp (3 * X) := by
  have he : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have he₂ : 1 ≤ Real.exp (2 * X) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp X * Real.exp X + 1 := by
      gcongr
      exact hnY.trans hYexp
    _ = Real.exp (2 * X) + 1 := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * X) * Real.exp X := by nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_sieve_boundary_cost (C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y n : ℝ) (N R : ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      (R : ℝ) ≤ C * Real.log L →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      C₀ / (N : ℝ) * (R + 1 : ℕ) * (n * Y + 1) ^ R ≤ L ^ (-100 : ℝ) := by
  have hK : 0 ≤ C₀ + 4 * C + 1 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_sieve_boundary_exponent (C₀ + 4 * C + 1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hXT : 1 ≤ L ^ (99 / 100 : ℝ) * Real.log L := by nlinarith
  have hnum := sieve_boundary_numerator (L ^ (99 / 100 : ℝ)) (Real.log L) C C₀
    (n * Y + 1) R hX hlog hC hC₀ (by positivity)
    (sieve_base_le_exp _ _ _ hX hY hn hnY hYexp) hR
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hdiv : (1 / (N : ℝ)) ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) by positivity)
    have hc : (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) *
        ((1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ))) = 1 := by
      calc
        _ = Real.exp (-(L ^ (199 / 200 : ℝ))) *
            Real.exp (L ^ (199 / 200 : ℝ)) := by ring
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hc] at hh
    nlinarith only [hh]
  calc
    _ = (C₀ * (R + 1 : ℕ) * (n * Y + 1) ^ R) * (1 / (N : ℝ)) := by ring
    _ ≤ Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
        (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) := by gcongr
    _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
        Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
          Real.exp (-(L ^ (199 / 200 : ℝ))) := by
      have he : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) := by
        linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ) * Real.log L)]
      calc
        _ = 2 * (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
            Real.exp (-(L ^ (199 / 200 : ℝ)))) := by ring
        _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
            (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
              Real.exp (-(L ^ (199 / 200 : ℝ)))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = Real.exp ((C₀ + 4 * C + 1) * L ^ (99 / 100 : ℝ) * Real.log L -
        L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := hsmall

end TwoPointCorrelations
end MBoundsSieveBoundaryScale

section MBoundsQualitativeSieveParameters
namespace TwoPointCorrelations

open Filter

noncomputable def qualitativeSieveHalfOrder (B : ℝ) : ℕ := ⌈500 * Real.log B⌉₊

noncomputable def qualitativeSieveLogCutoff (B : ℝ) : ℝ :=
  B ^ (9999 / 10000 : ℝ) / (100 * (2 * qualitativeSieveHalfOrder B + 1 : ℕ))

lemma qualitativeSieveLogCutoff_le_power (B : ℝ) (hB : 0 ≤ B) :
    qualitativeSieveLogCutoff B ≤ B ^ (9999 / 10000 : ℝ) := by
  apply div_le_self (Real.rpow_nonneg hB _)
  have hr : (0 : ℝ) ≤ qualitativeSieveHalfOrder B := Nat.cast_nonneg _
  push_cast
  nlinarith only [hr]

structure QualitativeSieveParameters (B : ℝ) : Prop where
  log_one : 1 ≤ Real.log B
  nextOrder_large : 220 * Real.log B ≤ (2 * qualitativeSieveHalfOrder B + 1 : ℕ)
  order_small : (2 * qualitativeSieveHalfOrder B : ℕ) ≤ 1002 * Real.log B
  cutoff_one : 1 ≤ qualitativeSieveLogCutoff B
  cutoff_le : qualitativeSieveLogCutoff B ≤ B
  cutoff_cost : qualitativeSieveLogCutoff B * Real.log B ≤
    B ^ (9999 / 10000 : ℝ) / 100000
  inverse_cutoff : 1 / qualitativeSieveLogCutoff B ≤
    100300 * Real.log B / B ^ (9999 / 10000 : ℝ)

theorem eventually_qualitativeSieveParameters :
    ∀ᶠ B : ℝ in atTop, QualitativeSieveParameters B := by
  have hs := (isLittleO_log_rpow_atTop
    (show 0 < (9999 / 10000 : ℝ) by norm_num)).bound
      (show 0 < (1 / 100300 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (Real.exp 1), hs] with B hB hsB
  have hB₁ : 1 ≤ B := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB
  have hBp : 0 < B := zero_lt_one.trans_le hB₁
  have ht : 1 ≤ Real.log B := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hB
  have hBa : 0 < B ^ (9999 / 10000 : ℝ) := Real.rpow_pos_of_pos hBp _
  have ht₀ : 0 ≤ Real.log B := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg ht₀, Real.norm_eq_abs, abs_of_pos hBa] at hsB
  have hdom : 100300 * Real.log B ≤ B ^ (9999 / 10000 : ℝ) := by linarith
  let r := qualitativeSieveHalfOrder B
  have hrlo : 500 * Real.log B ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 500 * Real.log B + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJlo : 1000 * Real.log B ≤ (2 * r + 1 : ℕ) := by push_cast; linarith
  have hJhi : (2 * r + 1 : ℕ) ≤ 1003 * Real.log B := by push_cast; linarith
  have hden : 0 < (100 : ℝ) * (2 * r + 1 : ℕ) := by positivity
  have hden₁ : 1 ≤ (100 : ℝ) * (2 * r + 1 : ℕ) := by
    have hr₀ : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    push_cast
    nlinarith only [hr₀]
  have hX₁ : 1 ≤ qualitativeSieveLogCutoff B := by
    change 1 ≤ B ^ (9999 / 10000 : ℝ) / (100 * (2 * r + 1 : ℕ))
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hJhi, hdom]
  refine ⟨ht, ?_, ?_, hX₁, ?_, ?_, ?_⟩
  · change 220 * Real.log B ≤ (2 * r + 1 : ℕ)
    linarith
  · change (2 * r : ℕ) ≤ 1002 * Real.log B
    push_cast
    linarith
  · calc
      qualitativeSieveLogCutoff B ≤ B ^ (9999 / 10000 : ℝ) :=
        div_le_self hBa.le hden₁
      _ ≤ B := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB₁
          (show (9999 / 10000 : ℝ) ≤ 1 by norm_num)
  · have htdiv : Real.log B / (100 * (2 * r + 1 : ℕ)) ≤ (1 / 100000 : ℝ) := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hJlo]
    calc
      qualitativeSieveLogCutoff B * Real.log B =
          B ^ (9999 / 10000 : ℝ) * (Real.log B / (100 * (2 * r + 1 : ℕ))) := by
        unfold qualitativeSieveLogCutoff
        dsimp [r]
        ring
      _ ≤ B ^ (9999 / 10000 : ℝ) * (1 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_left htdiv hBa.le
      _ = _ := by ring
  · calc
      1 / qualitativeSieveLogCutoff B =
          (100 * (2 * r + 1 : ℕ)) / B ^ (9999 / 10000 : ℝ) := by
        unfold qualitativeSieveLogCutoff
        dsimp [r]
        field_simp [hBa.ne', hden.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hJhi]) hBa.le

end TwoPointCorrelations
end MBoundsQualitativeSieveParameters

section MBoundsQualitativePrimeScale
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def qualitativeSievePrimes (B : ℝ) : Finset ℕ :=
  sievePrimesUpTo (Real.exp (qualitativeSieveLogCutoff B))

def HasNoPrimeFactorBelow (R : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (p : ℝ) < R → ¬p ∣ n

lemma qualitativeSieveLogCutoff_lt_power (B : ℝ) (hB : 0 < B) :
    qualitativeSieveLogCutoff B < B ^ (9999 / 10000 : ℝ) := by
  apply div_lt_self (Real.rpow_pos_of_pos hB _)
  have hr : (0 : ℝ) ≤ qualitativeSieveHalfOrder B := Nat.cast_nonneg _
  push_cast
  nlinarith only [hr]

lemma HasNoPrimeFactorBelow.qualitativeSieve {B : ℝ} (hB : 0 < B) {n : ℕ}
    (hn : HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) n) :
    avoidsPrimeSet (qualitativeSievePrimes B) n := by
  intro p hp
  apply hn p (sievePrimesUpTo_prime _ p hp)
  exact (sievePrimesUpTo_le _ (Real.exp_pos _).le p hp).trans_lt
    (Real.exp_lt_exp.mpr (qualitativeSieveLogCutoff_lt_power B hB))

theorem PrimeReciprocalInput.qualitative_scale (hM : PrimeReciprocalInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℝ in atTop,
      |(∑ p ∈ qualitativeSievePrimes B, 1 / (p : ℝ)) -
        Real.log (qualitativeSieveLogCutoff B)| ≤ C ∧
      (∑ p ∈ qualitativeSievePrimes B, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log B := by
  obtain ⟨C, hC⟩ := hM
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_qualitativeSieveParameters,
    eventually_ge_atTop (Real.exp (4 * C + 1))] with B hpar hB
  have hX : 0 < qualitativeSieveLogCutoff B := zero_lt_one.trans_le hpar.cutoff_one
  have hy : 2 ≤ Real.exp (qualitativeSieveLogCutoff B) := by
    linarith [Real.add_one_le_exp (qualitativeSieveLogCutoff B), hpar.cutoff_one]
  have hm := hC (Real.exp (qualitativeSieveLogCutoff B)) hy
  rw [Real.log_exp] at hm
  refine ⟨hm, ?_⟩
  have hlogC : 4 * C + 1 ≤ Real.log B := by
    rw [← Real.log_exp (4 * C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hB
  have hlogX := Real.log_le_log hX hpar.cutoff_le
  have hu := (abs_le.mp hm).2
  change (∑ p ∈ qualitativeSievePrimes B, 1 / (p : ℝ)) -
    Real.log (qualitativeSieveLogCutoff B) ≤ C at hu
  linarith

end TwoPointCorrelations
end MBoundsQualitativePrimeScale

section MBoundsQualitativeShiftScale
namespace TwoPointCorrelations

open Filter

lemma eventually_qualitative_frequency_gap :
    ∀ᶠ B : ℝ in atTop,
      (Real.log B / B ^ (9999 / 10000 : ℝ)) ^ (6 : ℕ) ≤
        (B ^ (-10001 / 10000 : ℝ)) ^ (5 : ℕ) := by
  have hs := (isLittleO_log_rpow_atTop
    (show 0 < (1 / 10 : ℝ) by norm_num)).bound (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1, hs] with B hB hb
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hBp _), one_mul] at hb
  have hq : Real.log B / B ^ (9999 / 10000 : ℝ) ≤ B ^ (-8999 / 10000 : ℝ) := by
    calc
      _ ≤ B ^ (1 / 10 : ℝ) / B ^ (9999 / 10000 : ℝ) :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by rw [← Real.rpow_sub hBp]; norm_num
  calc
    _ ≤ (B ^ (-8999 / 10000 : ℝ)) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hq 6
    _ = B ^ (-26997 / 5000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBp.le]
      norm_num
    _ ≤ B ^ (-10001 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBp.le]
      norm_num

lemma eventually_qualitative_interval_lower :
    ∀ᶠ B : ℝ in atTop, ∀ D : ℕ,
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D → 10 ≤ D := by
  have hh := ((Real.tendsto_exp_atTop.comp
    (tendsto_rpow_atTop (show 0 < (9999 / 10000 : ℝ) by norm_num))).const_mul_atTop
      (show 0 < (1 / 2 : ℝ) by norm_num)).eventually (eventually_ge_atTop 10)
  filter_upwards [hh] with B hb
  intro D hD
  exact_mod_cast hb.trans hD

lemma eventually_fixed_interval_endpoint (D : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, 0 < Y ∧ (D : ℝ) / Y ≤ η := by
  have hb : ∀ᶠ Y : ℕ in atTop, (D : ℝ) / η ≤ Y :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hb, eventually_ge_atTop 1] with Y hy hY
  refine ⟨by omega, ?_⟩
  have hYr : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  apply (div_le_iff₀ hYr).mpr
  have ht := (div_le_iff₀ hη).mp hy
  nlinarith only [ht]

end TwoPointCorrelations
end MBoundsQualitativeShiftScale

section MBoundsQualitativeSieveBoundary
namespace TwoPointCorrelations

lemma qualitative_sieve_boundary_cost (B : ℝ) (hpar : QualitativeSieveParameters B)
    (hB : 0 < B) (C₀ Y n : ℝ) (N : ℕ)
    (hC₀ : 0 ≤ C₀) (hC₃ : C₀ ≤ 3) (hY : 0 ≤ Y) (hn : 0 ≤ n)
    (hnY : n ≤ Y) (hYexp : Y ≤ Real.exp (qualitativeSieveLogCutoff B))
    (hN : (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ N) :
    C₀ / (N : ℝ) * (2 * qualitativeSieveHalfOrder B + 1 : ℕ) *
      (n * Y + 1) ^ (2 * qualitativeSieveHalfOrder B) ≤ B ^ (-100 : ℝ) := by
  let X := qualitativeSieveLogCutoff B
  let A := B ^ (9999 / 10000 : ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos hB _
  have hXT : 1 ≤ X * Real.log B := by
    nlinarith only [hpar.cutoff_one, hpar.log_one]
  have hdom : 100000 * Real.log B ≤ A := by
    have hh := mul_le_mul_of_nonneg_right hpar.cutoff_one
      (show 0 ≤ Real.log B by linarith [hpar.log_one])
    nlinarith only [hh, hpar.cutoff_cost]
  have hA₄ : 4 ≤ A := by linarith [hpar.log_one]
  have hnum := sieve_boundary_numerator X (Real.log B) 1002 C₀ (n * Y + 1)
    (2 * qualitativeSieveHalfOrder B) hpar.cutoff_one hpar.log_one (by norm_num)
    hC₀ (by positivity) (sieve_base_le_exp X Y n hpar.cutoff_one hY hn hnY hYexp)
    hpar.order_small
  have hnumexp : Real.exp ((C₀ + 4 * 1002) * X * Real.log B) ≤ Real.exp (A / 4) := by
    apply Real.exp_le_exp.mpr
    have hcost : X * Real.log B ≤ A / 100000 := hpar.cutoff_cost
    have hXT₀ : 0 ≤ X * Real.log B := by linarith
    nlinarith only [hC₃, hC₀, hcost, hXT₀, hA]
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hdiv : 1 / (N : ℝ) ≤ 2 * Real.exp (-A) := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * Real.exp (-A) by positivity)
    have hc : (2 * Real.exp (-A)) * ((1 / 2 : ℝ) * Real.exp A) = 1 := by
      calc
        _ = Real.exp (-A) * Real.exp A := by ring
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    change (2 * Real.exp (-A)) * ((1 / 2 : ℝ) * Real.exp A) ≤ _ at hh
    rw [hc] at hh
    nlinarith only [hh]
  have he : 2 ≤ Real.exp (A / 4) := by
    linarith [Real.add_one_le_exp (A / 4)]
  calc
    _ = (C₀ * (2 * qualitativeSieveHalfOrder B + 1 : ℕ) *
        (n * Y + 1) ^ (2 * qualitativeSieveHalfOrder B)) * (1 / (N : ℝ)) := by ring
    _ ≤ Real.exp (A / 4) * (2 * Real.exp (-A)) := by
      exact mul_le_mul (hnum.trans hnumexp) hdiv (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (A / 4) * (Real.exp (A / 4) * Real.exp (-A)) := by gcongr
    _ = Real.exp (-A / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-100 * Real.log B) := Real.exp_le_exp.mpr (by linarith only [hdom, hpar.log_one])
    _ = B ^ (-100 : ℝ) := by rw [Real.rpow_def_of_pos hB]; congr 1; ring

end TwoPointCorrelations
end MBoundsQualitativeSieveBoundary

section MBoundsRoughFourierSieve
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem PrimeReciprocalInput.rough_fourier (hM : PrimeReciprocalInput) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (D h : ℕ), (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D → 0 < h →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      (∀ θ, ‖roughFourierPolynomial Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ)) ∧
      (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * L ^ (-99 / 25 : ℝ) := by
  obtain ⟨C, hC, hprime⟩ := hM.rough_scale
  refine ⟨Real.exp C + 2, Real.exp (4 * C + 6) + 2, by positivity, by positivity, ?_⟩
  filter_upwards [hprime, eventually_ge_atTop (Real.exp 1),
    eventually_sieve_boundary_cost 1002 1 (by norm_num) zero_le_one,
    eventually_sieve_boundary_cost 1002 3 (by norm_num) (by norm_num)] with
    L hprimeL hL hb₁ hb₃
  intro D h hD hh Z hZ
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hDp : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hDN : 0 < D := by exact_mod_cast hDp
  let : NeZero D := ⟨hDN.ne'⟩
  let Y := Real.exp (L ^ (99 / 100 : ℝ))
  let P := sievePrimesUpTo Y
  let r := ⌈500 * Real.log L⌉₊
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := sievePrimesUpTo_prime Y p hp
  have hmax (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ Y := sievePrimesUpTo_le Y hY p hp
  have hcard : (P.card : ℝ) ≤ Y := sievePrimesUpTo_card_le Y hY
  have hrlo : 220 * Real.log L ≤ (2 * r + 1 : ℕ) := by
    have hr : 500 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hrhi : (2 * r : ℕ) ≤ (1002 : ℝ) * Real.log L := by
    have hr : (r : ℝ) < 500 * Real.log L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have he₁ := hb₁ Y P.card D (2 * r) hY (Nat.cast_nonneg _) hcard le_rfl hrhi hD
  have he₃ := hb₃ Y P.card D (2 * r) hY (Nat.cast_nonneg _) hcard le_rfl hrhi hD
  have hup : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    have hp := hprimeL.2
    change (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L at hp
    linarith
  have hprob₁ := rough_interval_probability P hP D D r L C Y hL₁ hY hmax
    hprimeL.1 hup hrlo
  have hprob₃ := rough_cube_probability P hP (D, D, D) D r L C Y hL₁ hY hmax
    hprimeL.1 hprimeL.2 hrlo
  have hpower₁ : L ^ (-100 : ℝ) ≤ L ^ (-99 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hpower₃ : L ^ (-100 : ℝ) ≤ L ^ (-99 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  apply roughFourier_bounds_of_sieve P Z D h hh L (Real.exp C + 2)
    (Real.exp (4 * C + 6) + 2) hZ
  · exact hprob₁.trans (by nlinarith only [he₁, hpower₁])
  · exact hprob₃.trans (by nlinarith only [he₃, hpower₃])

end TwoPointCorrelations
end MBoundsRoughFourierSieve

section MBoundsSpectralTransfer
open scoped BigOperators NNReal ENNReal

namespace TwoPointCorrelations

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma projection_norm_apply_le (P : E →L[ℂ] E) (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (v : E) : ‖P v‖ ≤ ‖v‖ := by
  have heq : inner ℂ (P v) (P v) = inner ℂ (P v) v := by
    have h := congrArg (fun T : E →L[ℂ] E => T v) hPP
    calc
      _ = inner ℂ (P (P v)) v := (hP.isSymmetric _ _).symm
      _ = _ := by
        simpa only [mul_apply_eq_comp] using congrArg (fun w => inner ℂ w v) h
  have hi := Complex.abs_re_le_norm (inner ℂ (P v) v)
  have hj := norm_inner_le_norm (𝕜 := ℂ) (P v) v
  have heq' : (inner ℂ (P v) v).re = ‖P v‖ ^ 2 := by
    rw [← heq, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [heq', abs_of_nonneg (sq_nonneg _)] at hi
  by_cases hzero : ‖P v‖ = 0
  · simp [hzero]
  · have hp : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith [hi.trans hj]

lemma compression_norm_le_of_quadratic (S P : E →L[ℂ] E)
    (hS : IsSelfAdjoint S) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (c : ℝ) (hc : 0 ≤ c)
    (hform : ∀ v : E, P v = v → |(inner ℂ (S v) v).re| ≤ c * ‖v‖ ^ 2) :
    ‖P * S * P‖ ≤ c := by
  have hself : IsSelfAdjoint (P * S * P) := by
    change star (P * S * P) = P * S * P
    simp only [star_mul, hP.star_eq, hS.star_eq, mul_assoc]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hself.isSymmetric]
  apply ciSup_le
  intro v
  have hPv : P (P v) = P v := by
    simpa only [mul_apply_eq_comp] using
      congrArg (fun T : E →L[ℂ] E => T v) hPP
  have hbound := hform (P v) hPv
  have hnorm := projection_norm_apply_le P hP hPP v
  have heq : inner ℂ ((P * S * P) v) v = inner ℂ (S (P v)) (P v) := by
    simp only [mul_apply_eq_comp]
    exact hP.isSymmetric _ _
  by_cases hv : v = 0
  · simpa [hv] using hc
  · have hvp : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, heq, abs_div, abs_sq]
    apply (div_le_iff₀ hvp).mpr
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm) hc)

theorem noncommuting_spectral_transfer
    (B : ι → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (m : ℝ≥0) (hnorm : ∀ i, ‖B i‖ ≤ (m : ℝ))
    (hsq : ∀ v : E, P v = v → ∑ i, ‖B i v‖ ^ 2 ≤ (m : ℝ) ^ 2 * ‖v‖ ^ 2)
    (hrad : spectralRadius ℂ (nonbacktrackingContinuous B) ≤ (m : ℝ≥0∞)) :
    ‖P * (∑ i, B i) * P‖ ≤ 3 * (m : ℝ) := by
  nontriviality E
  by_cases hm : m = 0
  · have hzero (i : ι) : B i = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hm] using hnorm i) (norm_nonneg _))
    simp [hzero, hm]
  have hmpos : 0 < m := pos_iff_ne_zero.mpr hm
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hmpos
  let t : ℝ := (2 * (m : ℝ))⁻¹
  have ht : 0 < t := by positivity
  have htm : t * (m : ℝ) = 1 / 2 := by dsimp [t]; field_simp
  have htinv : t < (m : ℝ)⁻¹ := by
    dsimp [t]
    exact (inv_lt_inv₀ (by positivity) hmr).mpr (by linarith)
  have hsmall (u : ℝ) (hu : |u| ≤ t) (i : ι) : ‖u • B i‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |u| * ‖B i‖ ≤ t * (m : ℝ) := mul_le_mul hu (hnorm i) (norm_nonneg _) ht.le
      _ = _ := htm
  have hform (v : E) (hv : P v = v) :
      |(inner ℂ (∑ i, B i v) v).re| ≤ 3 * (m : ℝ) * ‖v‖ ^ 2 := by
    have hpositive (u : ℝ) (hu : |u| = t) (w : E) :
        0 ≤ (inner ℂ (transferResolvent B u w) w).re := by
      by_cases hw : w = 0
      · simp [hw]
      · apply (transferResolvent_positive_abs B hB u
          (fun s hs i => (hsmall s (hs.trans_eq hu) i).trans_lt (by norm_num))
          (fun s hs => nonbacktracking_resolvent_isUnit B m hmpos hrad s
            ((hs.trans_eq hu).trans_lt htinv)) w hw).le
    have h := edge_sum_quadratic_bound B hB t m ht (hsmall t (by rw [abs_of_pos ht]))
      (hpositive t (abs_of_pos ht))
      (hpositive (-t) (by simp [abs_of_pos ht])) v (hsq v hv)
    have hc : (1 + 2 * t ^ 2 * (m : ℝ) ^ 2) / t = 3 * (m : ℝ) := by
      dsimp [t]
      field_simp
      ring
    simpa only [hc] using h
  apply compression_norm_le_of_quadratic (∑ i, B i) P
    (isSelfAdjoint_sum _ (fun i _ => hB i)) hP hPP (3 * (m : ℝ)) (by positivity)
  intro v hv
  simpa only [sum_apply] using hform v hv

theorem noncommuting_spectral_transfer_max
    (B : ι → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (a b : ℝ≥0) (hnorm : ∀ i, ‖B i‖ ≤ (a : ℝ))
    (hsq : ∀ v : E, P v = v → ∑ i, ‖B i v‖ ^ 2 ≤ (b : ℝ) ^ 2 * ‖v‖ ^ 2) :
    ‖P * (∑ i, B i) * P‖ ≤
      3 * ((max (max a b) ((spectralRadius ℂ (nonbacktrackingContinuous B)).toNNReal) : ℝ≥0) : ℝ) := by
  let ρ := (spectralRadius ℂ (nonbacktrackingContinuous B)).toNNReal
  let m := max (max a b) ρ
  have ha : (a : ℝ) ≤ (m : ℝ) := NNReal.coe_le_coe.mpr
    ((le_max_left a b).trans (le_max_left (max a b) ρ))
  have hb : (b : ℝ) ≤ (m : ℝ) := NNReal.coe_le_coe.mpr
    ((le_max_right a b).trans (le_max_left (max a b) ρ))
  have hfinite : spectralRadius ℂ (nonbacktrackingContinuous B) ≠ ⊤ :=
    ne_of_lt ((spectralRadius_le_nnnorm (𝕜 := ℂ) (nonbacktrackingContinuous B)).trans_lt
      ENNReal.coe_lt_top)
  apply noncommuting_spectral_transfer B hB P hP hPP m (fun i => (hnorm i).trans ha)
  · intro v hv
    apply (hsq v hv).trans
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ b.coe_nonneg m.coe_nonneg).mpr hb) (sq_nonneg _)
  · rw [← ENNReal.coe_toNNReal hfinite]
    exact ENNReal.coe_le_coe.mpr (le_max_right (max a b) ρ)

end TwoPointCorrelations
end MBoundsSpectralTransfer

section MBoundsCoordinateProjection
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def coordinateProjection (keep : V → Prop) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  matrixOperator (Matrix.diagonal (fun i => if keep i then (1 : ℂ) else 0))

lemma coordinateProjection_apply (keep : V → Prop) (v : EuclideanSpace ℂ V) (i : V) :
    coordinateProjection keep v i = if keep i then v i else 0 := by
  change (∑ j, Matrix.diagonal (fun i => if keep i then (1 : ℂ) else 0) i j * v j) = _
  simp [Matrix.diagonal_apply]

lemma coordinateProjection_selfAdjoint (keep : V → Prop) :
    IsSelfAdjoint (coordinateProjection keep) := by
  apply matrixOperator_selfAdjoint
  intro i j
  by_cases hij : i = j
  · subst j
    by_cases hi : keep i <;> simp [hi]
  · simp [hij, Ne.symm hij]

lemma coordinateProjection_idempotent (keep : V → Prop) :
    coordinateProjection keep * coordinateProjection keep = coordinateProjection keep := by
  ext v i
  change coordinateProjection keep (coordinateProjection keep v) i = coordinateProjection keep v i
  simp only [coordinateProjection_apply]
  split_ifs <;> rfl

lemma coordinateProjection_support (keep : V → Prop) (v : EuclideanSpace ℂ V)
    (hv : coordinateProjection keep v = v) (i : V) (hi : v i ≠ 0) : keep i := by
  by_contra hkeep
  have he := congrArg (fun w : EuclideanSpace ℂ V => w i) hv
  rw [coordinateProjection_apply, ite_eq_right hkeep] at he
  exact hi he.symm

lemma coordinateProjection_norm_le (keep : V → Prop) (v : EuclideanSpace ℂ V) :
    ‖coordinateProjection keep v‖ ≤ ‖v‖ :=
  projection_norm_apply_le _ (coordinateProjection_selfAdjoint keep)
    (coordinateProjection_idempotent keep) v

end TwoPointCorrelations
end MBoundsCoordinateProjection

section MBoundsThetaLogError
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma exp_neg_sqrt_log_le (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]

lemma log_sq_le_two_mul (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith

theorem ModFiveThetaInput.log_error (hP : ModFiveThetaInput) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFiveTheta one x - modFiveDensity one * x| ≤ K * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨24 * C / c ^ 4, by positivity, fun one x hx => ?_⟩
  apply (h one x hx).trans
  have hh := mul_le_mul_of_nonneg_left (exp_neg_sqrt_log_le c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert hh using 1
  ring

theorem ModFiveThetaInput.deleted_log_error (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |deletedModFiveTheta E one x - modFiveDensity one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => log_nat_nonneg p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (log_sq_le_two_mul x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| + D := by
      calc
        _ = |(modFiveTheta one x - modFiveDensity one * x) +
            (deletedModFiveTheta E one x - modFiveTheta one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (deletedModFiveTheta_error E one x)
    _ ≤ K * x / Real.log x ^ 2 + 2 * D * x / Real.log x ^ 2 := add_le_add (h one x hx) hd
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsThetaLogError

section MBoundsReciprocalPrimeBands
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x

lemma reciprocalLog_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert hh using 1
  · rfl
  · field_simp
    ring

lemma reciprocalLog_error_le (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |reciprocalLog x * E| ≤ K / Real.log x := by
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [abs_mul, abs_of_nonneg (by unfold reciprocalLog; positivity)]
  calc
    _ ≤ reciprocalLog x * (K * x / Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_left hE (by unfold reciprocalLog; positivity)
    _ = K / Real.log x ^ 3 := by unfold reciprocalLog; field_simp
    _ ≤ K / Real.log x := by
      apply div_le_div_of_nonneg_left hK hlp
      nlinarith [sq_nonneg (Real.log x - 1)]

lemma reciprocalLog_deriv_error_le (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv reciprocalLog x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(reciprocalLog_hasDerivAt hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]

theorem reciprocal_band_error (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog n * c n) -
      α * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 4 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hb1 : 1 < b := ha1.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hla : 1 ≤ Real.log a := by
    simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ reciprocalLog x :=
    fun x hx => (reciprocalLog_hasDerivAt (hx1 x hx)).differentiableAt
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 :=
    fun x hx => (zero_lt_one.trans (hx1 x hx)).ne'
  have hln : ∀ x ∈ Set.Icc a b, Real.log x ≠ 0 :=
    fun x hx => (Real.log_pos (hx1 x hx)).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hdf : ContinuousOn (deriv reciprocalLog) (Set.Icc a b) := by
    apply ContinuousOn.congr (f := fun x => -(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2))
    · exact (hclog.add continuousOn_const).neg.div
        ((continuousOn_id.pow 2).mul (hclog.pow 2))
        (fun x hx => mul_ne_zero (pow_ne_zero 2 (hxn x hx)) (pow_ne_zero 2 (hln x hx)))
    · intro x hx
      exact (reciprocalLog_hasDerivAt (hx1 x hx)).deriv
  have hAbel := centered_partial_summation c α a b ha0.le hab reciprocalLog hf hdf
  rw [show (∫ t in a..b, reciprocalLog t) =
      Real.log (Real.log b) - Real.log (Real.log a) from
    integral_inv_div_log ha1 hb1] at hAbel
  have hg : IntervalIntegrable (fun x : ℝ => 2 * K * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ hxn).div (hclog.pow 2)
      (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (2 * K)
  have hi : |∫ x in a..b, deriv reciprocalLog x * (partialCoefficientSum c x - α * x)| ≤
      2 * K / Real.log a := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact reciprocalLog_deriv_error_le K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := reciprocalLog_error_le K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := reciprocalLog_error_le K b _ hK (zero_lt_one.trans hb1)
    (hlx b ⟨hab, le_rfl⟩) (hE b ⟨hab, le_rfl⟩)
  have hBA : K / Real.log b ≤ K / Real.log a :=
    div_le_div_of_nonneg_left hK hlap (Real.log_le_log ha0 hab)
  rw [hAbel]
  calc
    _ ≤ |reciprocalLog b * (partialCoefficientSum c b - α * b)| +
        |reciprocalLog a * (partialCoefficientSum c a - α * a)| +
        |∫ t in a..b, deriv reciprocalLog t * (partialCoefficientSum c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ K / Real.log a + K / Real.log a + 2 * K / Real.log a := add_le_add (add_le_add (hB.trans hBA) hA) hi
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsReciprocalPrimeBands

section MFourierModFivePrimeBands
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def deletedModFiveLogWeight (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p ∧ p ∉ E then Real.log p else 0

lemma partialSum_deletedModFive (E : Finset ℕ) (one : Bool) (x : ℝ) :
    partialCoefficientSum (deletedModFiveLogWeight E one) x =
      deletedModFiveTheta E one x := by
  unfold partialCoefficientSum deletedModFiveTheta deletedModFivePrimes
    modFivePrimesUpTo deletedModFiveLogWeight
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : ModFivePrime one p <;> by_cases he : p ∈ E <;> simp [h, he]

noncomputable def modFivePrimeBand (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)

lemma modFivePrimeBand_mem {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ modFivePrimeBand E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [modFivePrimeBand, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto

lemma modFivePrimeBand_sum (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ modFivePrimeBand E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog p * deletedModFiveLogWeight E one p := by
  rw [modFivePrimeBand, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [ite_eq_left hs]
    unfold deletedModFiveLogWeight
    rw [ite_eq_left hs]
    unfold reciprocalLog
    field_simp
  · simp [deletedModFiveLogWeight, hs]

theorem ModFiveThetaInput.band_error (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ modFivePrimeBand E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          modFiveDensity one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.deleted_log_error E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [modFivePrimeBand_sum]
  have hh := reciprocal_band_error (deletedModFiveLogWeight E one) (modFiveDensity one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [partialSum_deletedModFive]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh

theorem ModFiveThetaInput.centered_band_mass (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ modFivePrimeBand E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ modFivePrimeBand E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨K, hK, h⟩ := hP.band_error E
  refine ⟨max 1 (8 * K / W), le_max_left _ _, fun A hA => ?_⟩
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hB : A ≤ A * Real.exp (6 * W) := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 6 * W)) hA0.le
    simpa only [mul_one] using hh
  have hmass := h true A (A * Real.exp (6 * W)) hA1 hB
  have he : Real.log (A * Real.exp (6 * W)) - Real.log A = 6 * W := by
    rw [Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he] at hmass
  have hsmall : 4 * K / A ≤ W / 2 := by
    have hh := (div_le_iff₀ hW).mp ((le_max_right 1 (8 * K / W)).trans hA)
    apply (div_le_iff₀ hA0).mpr
    nlinarith [hh]
  have hh := abs_le.mp hmass
  norm_num [modFiveDensity] at hh
  simp only [one_div]
  constructor <;> linarith

end TwoPointCorrelations
end MFourierModFivePrimeBands

end DyadicChowlaOai007
