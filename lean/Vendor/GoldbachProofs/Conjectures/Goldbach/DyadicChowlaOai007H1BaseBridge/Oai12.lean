import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai12: 24 source units.
-/

namespace DyadicChowlaOai007

section MCircuitsCircuitCertifiedGate
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def combineGateException {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c E : Fin k → AC0Circuit n) : AC0Circuit n :=
  certificateDisjunction (fun i : Option (Fin k) => match i with
    | none => gateSamplingException sample c
    | some i => E i)

lemma combineGateException_eval {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c E : Fin k → AC0Circuit n)
    (x : BooleanCube n) :
    (combineGateException sample c E).eval x = true ↔
      (gateSamplingException sample c).eval x = true ∨ ∃ i, (E i).eval x = true := by
  simp only [combineGateException, certificateDisjunction_eval, Option.exists]

lemma combineGateException_size {n k s : ℕ}
    (sample : GateSamplingChoices k k s) (c E : Fin k → AC0Circuit n) :
    (combineGateException sample c E).size =
      1 + (gateSamplingException sample c).size + ∑ i, (E i).size := by
  simp only [combineGateException, certificateDisjunction_size, Fintype.sum_option]
  omega

lemma combineGateException_depth {n k s d D : ℕ}
    (sample : GateSamplingChoices k k s) (c E : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (hE : ∀ i, (E i).depth ≤ D)
    (hd : d + 4 ≤ D) :
    (combineGateException sample c E).depth ≤ D + 1 := by
  apply certificateDisjunction_depth
  intro i
  cases i with
  | none => exact (gateSamplingException_depth sample c hc).trans hd
  | some i => exact hE i

end AC0Circuit

theorem exists_certified_and_sample {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c E : Fin k → AC0Circuit n)
    (P : Fin k → BooleanCube n → ℝ) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun x => (E i).eval x = true) ≤ δ i)
    (hcorrect : ∀ i x, (E i).eval x ≠ true → P i x = (c i).indicator x) :
    ∃ sample : GateSamplingChoices k k s,
      ν.probability (fun x => (AC0Circuit.combineGateException sample c E).eval x = true) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i ∧
      ∀ x, (AC0Circuit.combineGateException sample c E).eval x ≠ true →
        sampledAndPolynomial sample (fun i => P i x) = (AC0Circuit.andGate c).indicator x := by
  obtain ⟨sample, hs⟩ := exists_gateSamplingException_small ν s c
  refine ⟨sample, ?_, ?_⟩
  · let events : Option (Fin k) → BooleanCube n → Prop
      | none => fun x => (AC0Circuit.gateSamplingException sample c).eval x = true
      | some i => fun x => (E i).eval x = true
    have hcover : ∀ x,
        (AC0Circuit.combineGateException sample c E).eval x = true → ∃ i, events i x := by
      intro x hx
      rcases (AC0Circuit.combineGateException_eval sample c E x).mp hx with h | ⟨i, hi⟩
      · exact ⟨none, h⟩
      · exact ⟨some i, hi⟩
    calc
      _ ≤ ν.probability (fun x => ∃ i, events i x) := ν.probability_mono hcover
      _ ≤ ∑ i, ν.probability (events i) := ν.probability_exists_le events
      _ = ν.probability (events none) + ∑ i : Fin k, ν.probability (events (some i)) := by
        simp only [Fintype.sum_option]
      _ ≤ _ := add_le_add hs (sum_le_sum (fun i _ => hδ i))
  · intro x hx
    have hc : ∀ i, P i x = (c i).indicator x := by
      intro i
      apply hcorrect i x
      intro hi
      exact hx ((AC0Circuit.combineGateException_eval sample c E x).mpr (Or.inr ⟨i, hi⟩))
    have hp : (fun i => P i x) = fun i => (c i).indicator x := funext hc
    rw [hp]
    by_contra h
    have hlocal := sampledAndPolynomial_error_detected sample c x h
    exact hx ((AC0Circuit.combineGateException_eval sample c E x).mpr (Or.inl hlocal))

end TwoPointCorrelations
end MCircuitsCircuitCertifiedGate

section MCircuitsCircuitGateComposition
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem exists_composed_and_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (k s d : ℕ)
    (b : Fin k → BooleanCube n → Bool) (P : Fin k → BooleanCube n → ℝ)
    (hP : ∀ i, WalshDegreeLE (P i) d) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun y => P i y ≠ if b i y then 1 else 0) ≤ δ i) :
    ∃ Q : BooleanCube n → ℝ,
      WalshDegreeLE Q (d * s * (Nat.log 2 k + 3)) ∧
      ν.probability (fun y => Q y ≠ boolAndValue (fun i => b i y)) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i := by
  obtain ⟨x, hx⟩ := exists_and_gate_approximation ν k s (fun y i => b i y)
  let Q := fun y => sampledAndPolynomial x (fun i => P i y)
  refine ⟨Q, sampledAndPolynomial_degree x P d hP, ?_⟩
  let E : Option (Fin k) → BooleanCube n → Prop
    | none => fun y => sampledAndPolynomial x (fun i => if b i y then 1 else 0) ≠
        boolAndValue (fun i => b i y)
    | some i => fun y => P i y ≠ if b i y then 1 else 0
  have hcover : ∀ y, Q y ≠ boolAndValue (fun i => b i y) → ∃ i, E i y := by
    intro y hy
    by_cases hc : ∃ i, P i y ≠ if b i y then 1 else 0
    · obtain ⟨i, hi⟩ := hc
      exact ⟨some i, hi⟩
    · have heq : (fun i => P i y) = fun i => if b i y then 1 else 0 := by
        funext i
        by_contra hi
        exact hc ⟨i, hi⟩
      refine ⟨none, ?_⟩
      change sampledAndPolynomial x (fun i => if b i y then 1 else 0) ≠ _
      simpa only [Q, heq] using hy
  calc
    ν.probability (fun y => Q y ≠ boolAndValue (fun i => b i y)) ≤
        ν.probability (fun y => ∃ i, E i y) := ν.probability_mono hcover
    _ ≤ ∑ i : Option (Fin k), ν.probability (E i) := ν.probability_exists_le E
    _ = ν.probability (E none) + ∑ i : Fin k, ν.probability (E (some i)) := by
      simp only [Fintype.sum_option]
    _ ≤ (7 / 8 : ℝ) ^ s + ∑ i, δ i := add_le_add hx (sum_le_sum (fun i _ => hδ i))

end TwoPointCorrelations
end MCircuitsCircuitGateComposition

section MCircuitsCircuitApproximationDegree
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma WalshDegreeLE.mono {n p q : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F p) (hpq : p ≤ q) : WalshDegreeLE F q := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun S => if S.card ≤ p then a S else 0, ?_⟩
  intro x
  rw [ha]
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hS : S.card ≤ p
  · simp [hS, hS.trans hpq]
  · simp [hS]

lemma literal_indicator_degree {n : ℕ} (i : Fin n) (b : Bool) :
    WalshDegreeLE (AC0Circuit.literal i b).indicator 1 := by
  have hw : WalshDegreeLE (walsh {i}) 1 := WalshDegreeLE.of_walsh {i} (by simp)
  have hp := (WalshDegreeLE.const (n := n) (1 / 2) 1).sub (hw.smul (1 / 2))
  have hn := (WalshDegreeLE.const (n := n) 1 1).sub hp
  cases b
  · convert hn using 1
    funext x
    simp only [AC0Circuit.indicator, AC0Circuit.eval, Bool.false_eq_true, ite_false,
      walsh, prod_singleton]
    cases x i <;> norm_num [booleanSign]
  · convert hp using 1
    funext x
    simp only [AC0Circuit.indicator, AC0Circuit.eval, ite_true, walsh, prod_singleton]
    cases x i <;> norm_num [booleanSign]

namespace AC0Circuit

def approximationDegree {n : ℕ} (s : ℕ) : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate (k := k) children =>
    (univ.sup fun i => approximationDegree s (children i)) * s * (Nat.log 2 k + 3)
  | .orGate (k := k) children =>
    (univ.sup fun i => approximationDegree s (children i)) * s * (Nat.log 2 k + 3)

end AC0Circuit

end TwoPointCorrelations
end MCircuitsCircuitApproximationDegree

section MCircuitsCircuitApproximationComparison
namespace TwoPointCorrelations

open scoped Classical

lemma exceptionalExtension_gap {n : ℕ} {F : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (E : BooleanCube n → Bool) (x : BooleanCube n) :
    |F x - exceptionalExtension F E x| ≤ if E x then (1 : ℝ) else 0 := by
  cases hE : E x
  · simp [exceptionalExtension, hE]
  · rcases hF x with h | h <;> simp [exceptionalExtension, hE, h]

theorem TWiseUniformDensity.approximation_lower {n p q t : ℕ}
    {g F P T : BooleanCube n → ℝ} {E : BooleanCube n → Bool}
    (hwise : TWiseUniformDensity g t) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hP : WalshDegreeLE P p) (hT : WalshDegreeLE T q) (ht : (p + q) + (p + q) ≤ t)
    (houtside : ∀ x, E x = false → P x = F x)
    {B δ ε : ℝ} (hB : 1 ≤ B) (hbound : ∀ x, |P x| ≤ B)
    (hE : (mixedCubeLaw g hg hmean).probability (fun x => E x = true) ≤ δ)
    (herror : cubeAverage (fun x => ((if E x then (1 : ℝ) else 0) - T x) ^ 2) ≤ ε) :
    cubeAverage F - (8 * δ + 2 * B ^ 2 * ε) ≤ cubeAverage (fun x => g x * F x) := by
  have hmix := mixedCubeLaw_exception_bounds g hg hmean (fun x => E x = true) hE
  have hU : cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ 2 * δ := by
    convert hmix.2 using 1
    congr 1
    funext x
    by_cases h : E x = true <;> simp [h]
  have hG : cubeAverage (fun x => g x * (if E x then (1 : ℝ) else 0)) ≤ 2 * δ := by
    have hm := hmix.1
    rw [FiniteLaw.probability, cubeDensityLaw_average] at hm
    convert hm using 1
    congr 1
    funext x
    by_cases h : E x = true <;> simp [h]
  have hu : cubeAverage (fun x => |F x - exceptionalExtension F E x|) ≤ 2 * δ :=
    (cubeAverage_mono (exceptionalExtension_gap hF E)).trans hU
  have hm : cubeAverage (fun x => g x * |F x - exceptionalExtension F E x|) ≤ 2 * δ :=
    (cubeAverage_mono (fun x => mul_le_mul_of_nonneg_left
      (exceptionalExtension_gap hF E x) (hg x))).trans hG
  have hs := errorCutoffPolynomial_mean_sq hF houtside hB hbound hU herror
  have hdeg := ((errorCutoffPolynomial_degree hP hT).minorant).mono ht
  have hh := hwise.semiExact_lower hg (exceptionalExtension_boolean hF E)
    (errorCutoffPolynomial_zero houtside) hdeg hu hm hs
  convert hh using 1
  ring

end TwoPointCorrelations
end MCircuitsCircuitApproximationComparison

section MCircuitsCircuitCertificateBounds
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def sampleNormBound {n : ℕ} (s : ℕ) : AC0Circuit n → ℝ
  | .literal _ _ => 1
  | .andGate (k := k) c =>
    1 + (1 + (k : ℝ) * (2 + ∑ i, sampleNormBound s (c i))) ^ (s * (Nat.log 2 k + 3))
  | .orGate (k := k) c =>
    1 + (1 + (k : ℝ) * (2 + ∑ i, sampleNormBound s (c i))) ^ (s * (Nat.log 2 k + 3))

def exceptionSizeBound {n : ℕ} (s : ℕ) : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate (k := k) c =>
    4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
      (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, exceptionSizeBound s (c i)
  | .orGate (k := k) c =>
    4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
      (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, exceptionSizeBound s (c i)

lemma sampleNormBound_nonneg {n : ℕ} (s : ℕ) (c : AC0Circuit n) :
    0 ≤ c.sampleNormBound s := by
  induction c with
  | literal i b => exact zero_le_one
  | andGate c ih | orGate c ih =>
    have hh : 0 ≤ ∑ i, (c i).sampleNormBound s := sum_nonneg (fun i _ => ih i)
    simp only [sampleNormBound]
    positivity

lemma negate_indicator {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    c.negate.indicator x = 1 - c.indicator x := by
  have he : c.negate.eval x = !(c.eval x) := by
    apply Bool.eq_iff_iff.mpr
    rw [negate_eval]
    simp
  simp only [indicator, he]
  cases c.eval x <;> norm_num

end AC0Circuit

structure CircuitCertificate {n : ℕ} (ν : FiniteLaw (BooleanCube n))
    (s : ℕ) (c : AC0Circuit n) where
  polynomial : BooleanCube n → ℝ
  error : AC0Circuit n
  degree_bound : WalshDegreeLE polynomial (c.approximationDegree s)
  error_depth : error.depth ≤ 4 * c.depth + 1
  error_size : error.size ≤ c.exceptionSizeBound s
  error_probability : ν.probability (fun x => error.eval x = true) ≤
    (c.size : ℝ) * (7 / 8 : ℝ) ^ s
  exact_off_error : ∀ x, error.eval x ≠ true → polynomial x = c.indicator x
  norm_bound : ∀ x, |polynomial x| ≤ c.sampleNormBound s

noncomputable def CircuitCertificate.literal {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (i : Fin n) (b : Bool) :
    CircuitCertificate ν s (.literal i b) where
  polynomial := (AC0Circuit.literal i b).indicator
  error := AC0Circuit.falseCircuit n
  degree_bound := literal_indicator_degree i b
  error_depth := by simp [AC0Circuit.falseCircuit, AC0Circuit.depth]
  error_size := by simp [AC0Circuit.falseCircuit, AC0Circuit.size, AC0Circuit.exceptionSizeBound]
  error_probability := by
    simp only [AC0Circuit.falseCircuit_eval, Bool.false_eq_true, FiniteLaw.probability,
      ite_false, FiniteLaw.average_const]
    positivity
  exact_off_error := fun _ _ => rfl
  norm_bound := by
    intro x
    unfold AC0Circuit.indicator
    split_ifs <;> norm_num [AC0Circuit.sampleNormBound]

end TwoPointCorrelations
end MCircuitsCircuitCertificateBounds

section MCircuitsCircuitAndCertificate
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def CircuitCertificate.andGate {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n)
    (H : ∀ i, CircuitCertificate ν s (c i)) :
    CircuitCertificate ν s (.andGate c) := by
  let P := fun i => (H i).polynomial
  let E := fun i => (H i).error
  let hs := exists_certified_and_sample ν s c E P
    (fun i => ((c i).size : ℝ) * (7 / 8 : ℝ) ^ s)
    (fun i => (H i).error_probability) (fun i => (H i).exact_off_error)
  let sample := Classical.choose hs
  have hprob := (Classical.choose_spec hs).1
  have hexact := (Classical.choose_spec hs).2
  refine
    { polynomial := fun x => sampledAndPolynomial sample (fun i => P i x)
      error := AC0Circuit.combineGateException sample c E
      degree_bound := ?_
      error_depth := ?_
      error_size := ?_
      error_probability := ?_
      exact_off_error := hexact
      norm_bound := ?_ }
  · exact sampledAndPolynomial_degree sample P _ (fun i =>
      ((H i).degree_bound).mono
        (le_sup (f := fun j => (c j).approximationDegree s) (mem_univ i)))
  · let D := univ.sup (fun i => (c i).depth)
    have hc (i : Fin k) : (c i).depth ≤ D :=
      le_sup (f := fun j => (c j).depth) (mem_univ i)
    have hE (i : Fin k) : (E i).depth ≤ 4 * D + 4 := by
      have hh := (H i).error_depth
      have hd := hc i
      dsimp only [E]
      omega
    have hh := AC0Circuit.combineGateException_depth sample c E hc hE (by omega)
    change (AC0Circuit.combineGateException sample c E).depth ≤ 4 * (1 + D) + 1
    omega
  · rw [AC0Circuit.combineGateException_size]
    have hs := AC0Circuit.gateSamplingException_size sample c
    have he : ∑ i, (E i).size ≤ ∑ i, (c i).exceptionSizeBound s :=
      sum_le_sum (fun i _ => (H i).error_size)
    change 1 + (AC0Circuit.gateSamplingException sample c).size + ∑ i, (E i).size ≤
      4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).exceptionSizeBound s
    omega
  · convert hprob using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  · intro x
    let B := ∑ i, (c i).sampleNormBound s
    have hB : 0 ≤ B := sum_nonneg (fun i _ => AC0Circuit.sampleNormBound_nonneg s (c i))
    have hP (i : Fin k) : |P i x| ≤ B :=
      ((H i).norm_bound x).trans
        (single_le_sum (fun j _ => AC0Circuit.sampleNormBound_nonneg s (c j)) (mem_univ i))
    have hb := sampledAndPolynomial_abs_le sample (fun i => P i x) hB hP
    have hp : (1 + (k : ℝ) * (1 + B)) ^ (s * (Nat.log 2 k + 3)) ≤
        (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3)) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    change |sampledAndPolynomial sample (fun i => P i x)| ≤
      1 + (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3))
    linarith

end TwoPointCorrelations
end MCircuitsCircuitAndCertificate

section MCircuitsCircuitDecisionTree
namespace TwoPointCorrelations

open scoped Classical

lemma WalshDegreeLE.add {n d : ℕ} {F G : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F d) (hG : WalshDegreeLE G d) :
    WalshDegreeLE (fun x => F x + G x) d := by
  have h := hF.sub (hG.smul (-1))
  convert h using 1
  funext x
  ring

inductive BooleanDecisionTree (n : ℕ) where
  | leaf (value : Bool)
  | query (i : Fin n) (low high : BooleanDecisionTree n)

namespace BooleanDecisionTree

def eval {n : ℕ} : BooleanDecisionTree n → BooleanCube n → Bool
  | .leaf b, _ => b
  | .query i low high, x => if x i then high.eval x else low.eval x

def depth {n : ℕ} : BooleanDecisionTree n → ℕ
  | .leaf _ => 0
  | .query _ low high => max low.depth high.depth + 1

noncomputable def indicator {n : ℕ} (c : BooleanDecisionTree n) (x : BooleanCube n) : ℝ :=
  if c.eval x then 1 else 0

theorem indicator_degree {n : ℕ} (c : BooleanDecisionTree n) :
    WalshDegreeLE c.indicator c.depth := by
  induction c with
  | leaf b =>
    cases b <;> exact WalshDegreeLE.const _ _
  | query i low high hl hh =>
    let d := max low.depth high.depth
    have hlow : WalshDegreeLE low.indicator d := hl.mono (Nat.le_max_left _ _)
    have hhigh : WalshDegreeLE high.indicator d := hh.mono (Nat.le_max_right _ _)
    have hbit := literal_indicator_degree i true
    have hnot := literal_indicator_degree i false
    have h := (hnot.mul hlow).add (hbit.mul hhigh)
    have heq : (fun x => (AC0Circuit.literal i false).indicator x * low.indicator x +
        (AC0Circuit.literal i true).indicator x * high.indicator x) =
        (query i low high).indicator := by
      funext x
      cases hx : x i <;>
        simp [indicator, eval, AC0Circuit.indicator, AC0Circuit.eval, hx]
    rw [heq] at h
    simpa only [depth, d, Nat.add_comm 1] using h

end BooleanDecisionTree

lemma WalshDegreeLE.high_coefficient_zero {n d : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F d) (S : Finset (Fin n)) (hS : d < S.card) :
    walshCoefficient F S = 0 := by
  obtain ⟨a, ha⟩ := hF
  unfold walshCoefficient
  simp_rw [ha, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, cubeAverage_mul_const, cubeAverage_walsh_mul]
  simp [Nat.not_le.mpr hS]

end TwoPointCorrelations
end MCircuitsCircuitDecisionTree

section MCircuitsCircuitCanonicalTree
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace BooleanDecisionTree

def queryVariables {n : ℕ} : List (Fin n) →
    (PartialAssignment n → BooleanDecisionTree n) → PartialAssignment n → BooleanDecisionTree n
  | [], k, ρ => k ρ
  | i :: is, k, ρ => .query i
      (queryVariables is k (Function.update ρ i (some false)))
      (queryVariables is k (Function.update ρ i (some true)))

lemma queryVariables_eval {n : ℕ} (is : List (Fin n))
    (k : PartialAssignment n → BooleanDecisionTree n) (ρ : PartialAssignment n)
    (x : BooleanCube n) :
    (queryVariables is k ρ).eval x = (k (ρ.assign is.toFinset x)).eval x := by
  induction is generalizing ρ with
  | nil => simp [queryVariables]
  | cons i is ih =>
    simp only [queryVariables, eval]
    cases hx : x i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [ih]
      have ha := PartialAssignment.assign_insert ρ is.toFinset x i
      rw [hx] at ha
      simp only [List.toFinset_cons, ha]
    · rw [ih]
      have ha := PartialAssignment.assign_insert ρ is.toFinset x i
      rw [hx] at ha
      simp only [List.toFinset_cons, ha]

lemma queryVariables_depth_le {n d : ℕ} (is : List (Fin n))
    (k : PartialAssignment n → BooleanDecisionTree n)
    (hk : ∀ ρ, (k ρ).depth ≤ d) (ρ : PartialAssignment n) :
    (queryVariables is k ρ).depth ≤ is.length + d := by
  induction is generalizing ρ with
  | nil => simpa only [queryVariables, List.length_nil, Nat.zero_add] using hk ρ
  | cons i is ih =>
    change max _ _ + 1 ≤ _
    have hl := ih (Function.update ρ i (some false))
    have hh := ih (Function.update ρ i (some true))
    have hm := max_le hl hh
    simpa only [List.length_cons, Nat.add_right_comm] using Nat.add_le_add_right hm 1

end BooleanDecisionTree

def dnfEval {n : ℕ} (F : List (CubeTerm n)) (x : BooleanCube n) : Bool :=
  F.any (fun C => C.eval x)

noncomputable def canonicalDNFTree {n : ℕ} :
    List (CubeTerm n) → PartialAssignment n → BooleanDecisionTree n
  | [], _ => .leaf false
  | C :: F, ρ =>
      if C.Compatible ρ then
        BooleanDecisionTree.queryVariables ((C.live ρ).sort (· ≤ ·))
          (fun τ => if C.Satisfied τ then .leaf true else canonicalDNFTree F τ) ρ
      else canonicalDNFTree F ρ

theorem canonicalDNFTree_eval {n : ℕ} (F : List (CubeTerm n))
    (ρ : PartialAssignment n) (x : BooleanCube n) :
    (canonicalDNFTree F ρ).eval x = dnfEval F (ρ.apply x) := by
  induction F generalizing ρ with
  | nil => simp [canonicalDNFTree, dnfEval, BooleanDecisionTree.eval]
  | cons C F ih =>
    by_cases hC : C.Compatible ρ
    · rw [canonicalDNFTree, ite_eq_left hC, BooleanDecisionTree.queryVariables_eval]
      simp only [Finset.sort_toFinset]
      have happly := ρ.apply_assign_free (C.live ρ) (C.live_subset_free ρ) x
      have hs := C.satisfied_assign_live_iff ρ hC x
      by_cases hsat : C.Satisfied (ρ.assign (C.live ρ) x)
      · have he := hs.mp hsat
        simp [hsat, BooleanDecisionTree.eval, dnfEval, he]
      · have he : C.eval (ρ.apply x) = false := Bool.eq_false_iff.mpr (mt hs.mpr hsat)
        simp only [hsat, ite_false, ih, happly, dnfEval, List.any_cons, he,
          Bool.false_or]
    · have he := C.eval_apply_of_incompatible ρ hC x
      simp only [canonicalDNFTree, hC, ite_false, ih, dnfEval, List.any_cons, he,
        Bool.false_or]

end TwoPointCorrelations
end MCircuitsCircuitCanonicalTree

section MCircuitsCircuitDecisionDNF
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace BooleanDecisionTree

def negate {n : ℕ} : BooleanDecisionTree n → BooleanDecisionTree n
  | .leaf b => .leaf (!b)
  | .query i low high => .query i low.negate high.negate

@[simp] lemma negate_eval {n : ℕ} (T : BooleanDecisionTree n) (x : BooleanCube n) :
    T.negate.eval x = !(T.eval x) := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh =>
    cases hx : x i <;> simp [negate, eval, hx, hl, hh]

@[simp] lemma negate_depth {n : ℕ} (T : BooleanDecisionTree n) : T.negate.depth = T.depth := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh => simp [negate, depth, hl, hh]

end BooleanDecisionTree

def CubeTerm.withLiteral {n : ℕ} (C : CubeTerm n) (i : Fin n) (b : Bool) : CubeTerm n :=
  ⟨insert i C.support, Function.update C.value i b⟩

lemma CubeTerm.withLiteral_eval {n : ℕ} (C : CubeTerm n) (i : Fin n) (b : Bool)
    (hc : i ∉ C.support ∨ C.value i = b) (x : BooleanCube n) :
    (C.withLiteral i b).eval x = true ↔ x i = b ∧ C.eval x = true := by
  simp only [eval, decide_eq_true_eq]
  constructor
  · intro h
    have hi := h i (mem_insert_self _ _)
    have hx : x i = b := by simpa [withLiteral] using hi
    refine ⟨hx, ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hx.trans ((hc.resolve_left (not_not.mpr hj)).symm)
    · have hh := h j (mem_insert_of_mem hj)
      simpa [withLiteral, hji] using hh
  · rintro ⟨hi, h⟩ j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa [withLiteral] using hi
    · by_cases hji : j = i
      · subst j
        simpa [withLiteral] using hi
      · simpa [withLiteral, hji] using h j hj

def addDNFLiteral {n : ℕ} (F : List (CubeTerm n)) (i : Fin n) (b : Bool) :
    List (CubeTerm n) :=
  F.flatMap (fun C => if i ∉ C.support ∨ C.value i = b then [C.withLiteral i b] else [])

lemma dnfEval_eq_true {n : ℕ} (F : List (CubeTerm n)) (x : BooleanCube n) :
    dnfEval F x = true ↔ ∃ C ∈ F, C.eval x = true := by
  simp [dnfEval]

lemma addDNFLiteral_eval {n : ℕ} (F : List (CubeTerm n)) (i : Fin n) (b : Bool)
    (x : BooleanCube n) :
    dnfEval (addDNFLiteral F i b) x = true ↔ x i = b ∧ dnfEval F x = true := by
  simp only [dnfEval_eq_true, addDNFLiteral, List.mem_flatMap]
  constructor
  · rintro ⟨D, ⟨C, hC, hD⟩, he⟩
    split_ifs at hD with hc
    · have hDC : D = C.withLiteral i b := by simpa using hD
      subst D
      have hh := (C.withLiteral_eval i b hc x).mp he
      exact ⟨hh.1, C, hC, hh.2⟩
    · simp at hD
  · rintro ⟨hxi, C, hC, he⟩
    have hc : i ∉ C.support ∨ C.value i = b := by
      by_cases hi : i ∈ C.support
      · right
        have hh := (of_decide_eq_true he) i hi
        exact hh.symm.trans hxi
      · exact Or.inl hi
    refine ⟨C.withLiteral i b, ⟨C, hC, ?_⟩, (C.withLiteral_eval i b hc x).mpr ⟨hxi, he⟩⟩
    simp [hc]

lemma addDNFLiteral_width {n r : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ r) (i : Fin n) (b : Bool) :
    ∀ C ∈ addDNFLiteral F i b, C.support.card ≤ r + 1 := by
  intro D hD
  obtain ⟨C, hC, hD⟩ := List.mem_flatMap.mp hD
  split_ifs at hD with hc
  · have hDC : D = C.withLiteral i b := by simpa using hD
    subst D
    exact (card_insert_le i C.support).trans (Nat.add_le_add_right (hF C hC) 1)
  · simp at hD

namespace BooleanDecisionTree

def toDNF {n : ℕ} : BooleanDecisionTree n → List (CubeTerm n)
  | .leaf false => []
  | .leaf true => [⟨∅, fun _ => false⟩]
  | .query i low high => addDNFLiteral low.toDNF i false ++ addDNFLiteral high.toDNF i true

theorem toDNF_eval {n : ℕ} (T : BooleanDecisionTree n) (x : BooleanCube n) :
    dnfEval T.toDNF x = T.eval x := by
  apply Bool.eq_iff_iff.mpr
  induction T with
  | leaf b => cases b <;> simp [toDNF, dnfEval, eval, CubeTerm.eval]
  | query i low high hl hh =>
    simp only [toDNF, dnfEval, List.any_append, Bool.or_eq_true]
    change (dnfEval (addDNFLiteral low.toDNF i false) x = true ∨
      dnfEval (addDNFLiteral high.toDNF i true) x = true) ↔ _
    rw [addDNFLiteral_eval, addDNFLiteral_eval, hl, hh]
    cases hx : x i <;> simp [eval, hx]

theorem toDNF_width {n : ℕ} (T : BooleanDecisionTree n) :
    ∀ C ∈ T.toDNF, C.support.card ≤ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [toDNF, depth]
  | query i low high hl hh =>
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact (addDNFLiteral_width low.toDNF hl i false C hC).trans
        (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
    · exact (addDNFLiteral_width high.toDNF hh i true C hC).trans
        (Nat.add_le_add_right (Nat.le_max_right _ _) 1)

end BooleanDecisionTree

end TwoPointCorrelations
end MCircuitsCircuitDecisionDNF

section MCircuitsCircuitDecisionRestriction
namespace TwoPointCorrelations

open scoped Classical

namespace BooleanDecisionTree

def restrict {n : ℕ} (ρ : PartialAssignment n) :
    BooleanDecisionTree n → BooleanDecisionTree n
  | .leaf b => .leaf b
  | .query i low high =>
    match ρ i with
    | none => .query i (low.restrict ρ) (high.restrict ρ)
    | some false => low.restrict ρ
    | some true => high.restrict ρ

@[simp] theorem restrict_eval {n : ℕ} (T : BooleanDecisionTree n)
    (ρ : PartialAssignment n) (x : BooleanCube n) :
    (T.restrict ρ).eval x = T.eval (ρ.apply x) := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh =>
    cases hρ : ρ i with
    | none =>
      cases hx : x i <;> simp [restrict, eval, PartialAssignment.apply, hρ, hx, hl, hh]
    | some b =>
      cases b <;> simp [restrict, eval, PartialAssignment.apply, hρ, hl, hh]

theorem restrict_depth_le {n : ℕ} (T : BooleanDecisionTree n)
    (ρ : PartialAssignment n) : (T.restrict ρ).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | query i low high hl hh =>
    cases hρ : ρ i with
    | none => simpa [restrict, hρ, depth] using Nat.add_le_add_right (max_le_max hl hh) 1
    | some b =>
      cases b
      · simpa only [restrict, hρ, depth] using
          hl.trans ((Nat.le_max_left _ _).trans (Nat.le_succ _))
      · simpa only [restrict, hρ, depth] using
          hh.trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))

end BooleanDecisionTree

def HasSmallDecisionTree {n : ℕ} (f : BooleanCube n → Bool) (r : ℕ) : Prop :=
  ∃ T : BooleanDecisionTree n, T.depth ≤ r ∧ ∀ x, T.eval x = f x

theorem HasSmallDecisionTree.restrict {n r : ℕ} {f : BooleanCube n → Bool}
    (h : HasSmallDecisionTree f r) (ρ : PartialAssignment n) :
    HasSmallDecisionTree (fun x => f (ρ.apply x)) r := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T.restrict ρ, (T.restrict_depth_le ρ).trans hT, fun x => by simp [he]⟩

theorem HasSmallDecisionTree.negate {n r : ℕ} {f : BooleanCube n → Bool}
    (h : HasSmallDecisionTree f r) : HasSmallDecisionTree (fun x => !(f x)) r := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T.negate, by simpa using hT, fun x => by simp [he]⟩

@[simp] theorem hasSmallDecisionTree_negate_iff {n r : ℕ} {f : BooleanCube n → Bool} :
    HasSmallDecisionTree (fun x => !(f x)) r ↔ HasSmallDecisionTree f r := by
  constructor
  · intro h
    simpa only [Bool.not_not] using h.negate
  · exact HasSmallDecisionTree.negate

theorem literal_hasSmallDecisionTree {n r : ℕ} (i : Fin n) (b : Bool)
    (hr : 1 ≤ r) (ρ : PartialAssignment n) :
    HasSmallDecisionTree (fun x => (AC0Circuit.literal i b).eval (ρ.apply x)) r := by
  have h : HasSmallDecisionTree (AC0Circuit.literal i b).eval r := by
    refine ⟨.query i (.leaf (!b)) (.leaf b), ?_, ?_⟩
    · simpa [BooleanDecisionTree.depth] using hr
    · intro x
      cases b <;> cases hx : x i <;>
        simp [BooleanDecisionTree.eval, AC0Circuit.eval, hx]
  exact h.restrict ρ

end TwoPointCorrelations
end MCircuitsCircuitDecisionRestriction

section MCircuitsCircuitOrApproximation
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def boolOrValue {k : ℕ} (b : Fin k → Bool) : ℝ :=
  if ∃ i, b i = true then 1 else 0

lemma boolAndValue_not {k : ℕ} (b : Fin k → Bool) :
    boolAndValue (fun i => !(b i)) = 1 - boolOrValue b := by
  have he : (∀ i, Bool.not (b i) = true) ↔ ¬∃ i, b i = true := by simp
  simp only [boolAndValue, boolOrValue, he]
  split_ifs <;> norm_num

theorem exists_composed_or_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (k s d : ℕ)
    (b : Fin k → BooleanCube n → Bool) (P : Fin k → BooleanCube n → ℝ)
    (hP : ∀ i, WalshDegreeLE (P i) d) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun y => P i y ≠ if b i y then 1 else 0) ≤ δ i) :
    ∃ Q : BooleanCube n → ℝ,
      WalshDegreeLE Q (d * s * (Nat.log 2 k + 3)) ∧
      ν.probability (fun y => Q y ≠ boolOrValue (fun i => b i y)) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i := by
  let R := fun i y => 1 - P i y
  have hR (i : Fin k) : WalshDegreeLE (R i) d :=
    (WalshDegreeLE.const 1 d).sub (hP i)
  have hδ' (i : Fin k) :
      ν.probability (fun y => R i y ≠ if !(b i y) then 1 else 0) ≤ δ i := by
    apply le_trans (ν.probability_mono ?_) (hδ i)
    intro y hy heq
    apply hy
    dsimp only [R]
    rw [heq]
    cases b i y <;> norm_num
  obtain ⟨Q, hQ, he⟩ := exists_composed_and_approximation ν k s d
    (fun i y => !(b i y)) R hR δ hδ'
  refine ⟨fun y => 1 - Q y, (WalshDegreeLE.const 1 _).sub hQ, ?_⟩
  apply le_trans (ν.probability_mono ?_) he
  intro y hy heq
  apply hy
  change 1 - Q y = _
  rw [heq, boolAndValue_not]
  ring

end TwoPointCorrelations
end MCircuitsCircuitOrApproximation

section MCircuitsCircuitOrCertificate
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def CircuitCertificate.orGate {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n)
    (H : ∀ i, CircuitCertificate ν s (c i)) :
    CircuitCertificate ν s (.orGate c) := by
  let P := fun i x => 1 - (H i).polynomial x
  let E := fun i => (H i).error
  let c' := fun i => (c i).negate
  have hcorrect (i : Fin k) (x : BooleanCube n) (hx : (E i).eval x ≠ true) :
      P i x = (c' i).indicator x := by
    change 1 - (H i).polynomial x = (c i).negate.indicator x
    rw [(H i).exact_off_error x hx, AC0Circuit.negate_indicator]
  let hs := exists_certified_and_sample ν s c' E P
    (fun i => ((c i).size : ℝ) * (7 / 8 : ℝ) ^ s)
    (fun i => (H i).error_probability) hcorrect
  let sample := Classical.choose hs
  have hprob := (Classical.choose_spec hs).1
  have hexact := (Classical.choose_spec hs).2
  refine
    { polynomial := fun x => 1 - sampledAndPolynomial sample (fun i => P i x)
      error := AC0Circuit.combineGateException sample c' E
      degree_bound := ?_
      error_depth := ?_
      error_size := ?_
      error_probability := ?_
      exact_off_error := ?_
      norm_bound := ?_ }
  · let d := univ.sup (fun i => (c i).approximationDegree s)
    have hP (i : Fin k) : WalshDegreeLE (P i) d :=
      (WalshDegreeLE.const 1 d).sub ((H i).degree_bound.mono
        (le_sup (f := fun j => (c j).approximationDegree s) (mem_univ i)))
    exact (WalshDegreeLE.const 1 _).sub (sampledAndPolynomial_degree sample P d hP)
  · let D := univ.sup (fun i => (c i).depth)
    have hc (i : Fin k) : (c' i).depth ≤ D := by
      simpa only [c', AC0Circuit.negate_depth] using
        (le_sup (f := fun j => (c j).depth) (mem_univ i))
    have hE (i : Fin k) : (E i).depth ≤ 4 * D + 4 := by
      have hh := (H i).error_depth
      have hd := le_sup (f := fun j => (c j).depth) (mem_univ i)
      change (H i).error.depth ≤ 4 * D + 4
      omega
    have hh := AC0Circuit.combineGateException_depth sample c' E hc hE (by omega)
    change (AC0Circuit.combineGateException sample c' E).depth ≤ 4 * (1 + D) + 1
    omega
  · rw [AC0Circuit.combineGateException_size]
    have hs := AC0Circuit.gateSamplingException_size sample c'
    simp only [c', AC0Circuit.negate_size] at hs
    have he : ∑ i, (E i).size ≤ ∑ i, (c i).exceptionSizeBound s :=
      sum_le_sum (fun i _ => (H i).error_size)
    change 1 + (AC0Circuit.gateSamplingException sample c').size + ∑ i, (E i).size ≤
      4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).exceptionSizeBound s
    dsimp only [c']
    omega
  · convert hprob using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  · intro x hx
    have hh := hexact x hx
    change 1 - sampledAndPolynomial sample (fun i => P i x) = _
    rw [hh]
    have he := AC0Circuit.negate_indicator (.orGate c) x
    change (AC0Circuit.andGate c').indicator x = 1 - (AC0Circuit.orGate c).indicator x at he
    rw [he]
    ring
  · intro x
    let B := ∑ i, (c i).sampleNormBound s
    have hB : 0 ≤ B := sum_nonneg (fun i _ => AC0Circuit.sampleNormBound_nonneg s (c i))
    have hP (i : Fin k) : |P i x| ≤ 1 + B := by
      have hi : |(H i).polynomial x| ≤ B :=
        ((H i).norm_bound x).trans
          (single_le_sum (fun j _ => AC0Circuit.sampleNormBound_nonneg s (c j)) (mem_univ i))
      exact (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1 : ℝ)) hi)
    have hb := sampledAndPolynomial_abs_le sample (fun i => P i x) (by positivity : 0 ≤ 1 + B) hP
    have hbase : 1 + (k : ℝ) * (1 + (1 + B)) = 1 + (k : ℝ) * (2 + B) := by ring
    rw [hbase] at hb
    change |1 - sampledAndPolynomial sample (fun i => P i x)| ≤
      1 + (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3))
    exact (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1 : ℝ)) hb)

noncomputable def AC0Circuit.certificate {n : ℕ} (ν : FiniteLaw (BooleanCube n))
    (s : ℕ) (c : AC0Circuit n) : CircuitCertificate ν s c := by
  induction c with
  | literal i b => exact CircuitCertificate.literal ν s i b
  | andGate c ih => exact CircuitCertificate.andGate ν s c ih
  | orGate c ih => exact CircuitCertificate.orGate ν s c ih

end TwoPointCorrelations
end MCircuitsCircuitOrCertificate

section MCircuitsCircuitExceptionBudget
namespace TwoPointCorrelations.AC0Circuit

open Finset
open scoped Classical

def exceptionPolynomialBound (m s : ℕ) : ℕ :=
  5 + m + s * (Nat.log 2 m + 3) * (1 + m * (1 + m))

theorem exceptionSizeBound_le {n : ℕ} (s : ℕ) (c : AC0Circuit n)
    (m : ℕ) (hm : c.size ≤ m) :
    c.exceptionSizeBound s ≤ exceptionPolynomialBound m s * c.size := by
  induction c generalizing m with
  | literal i b =>
    simp only [exceptionSizeBound, size, mul_one, exceptionPolynomialBound]
    omega
  | @andGate k c ih | @orGate k c ih =>
    have hm' : 1 + ∑ i, (c i).size ≤ m := hm
    have hsize (i : Fin k) : (c i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (c j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (c i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (c i).size_pos)
    have hk : k ≤ m := by omega
    have hsum : ∑ i, (c i).exceptionSizeBound s ≤
        exceptionPolynomialBound m s * ∑ i, (c i).size := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => ih i m (hsize i))
    have hlocal : 4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) ≤ exceptionPolynomialBound m s := by
      unfold exceptionPolynomialBound
      have hsumsize : ∑ i, (c i).size ≤ m := by omega
      have hlog := Nat.log_mono_right (b := 2) hk
      gcongr
      norm_num
    change 4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).exceptionSizeBound s ≤
      exceptionPolynomialBound m s * (1 + ∑ i, (c i).size)
    calc
      _ ≤ exceptionPolynomialBound m s +
          exceptionPolynomialBound m s * ∑ i, (c i).size := Nat.add_le_add hlocal hsum
      _ = _ := by ring

end TwoPointCorrelations.AC0Circuit
end MCircuitsCircuitExceptionBudget

section MCircuitsCircuitNormBudget
namespace TwoPointCorrelations.AC0Circuit

open Finset
open scoped Classical

theorem sampleNormBound_le {n : ℕ} (s : ℕ) (c : AC0Circuit n)
    (m : ℕ) (hm : c.size ≤ m) :
    c.sampleNormBound s ≤ (2 * ((m : ℝ) + 1) ^ 2) ^
      ((2 * (s * (Nat.log 2 m + 3)) + 2) ^ c.depth) := by
  induction c generalizing m with
  | literal i b =>
    simp only [sampleNormBound, depth, pow_zero, pow_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  | @andGate k c ih | @orGate k c ih =>
    have hm' : 1 + ∑ i, (c i).size ≤ m := hm
    have hsize (i : Fin k) : (c i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (c j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (c i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (c i).size_pos)
    have hk : k ≤ m := by omega
    have hkreal : (k : ℝ) ≤ m := by exact_mod_cast hk
    let A : ℝ := 2 * ((m : ℝ) + 1) ^ 2
    let R := s * (Nat.log 2 m + 3)
    let D := univ.sup (fun i => (c i).depth)
    let E := (2 * R + 2) ^ D
    let V := A ^ E
    have hA : 2 ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hA1 : 1 ≤ A := by linarith
    have hV : 1 ≤ V := one_le_pow₀ hA1
    have hE : 1 ≤ E := by dsimp [E]; exact Nat.one_le_pow D (2 * R + 2) (by omega)
    have hchildren (i : Fin k) : (c i).sampleNormBound s ≤ V := by
      have hdepth := le_sup (f := fun j => (c j).depth) (mem_univ i)
      exact (ih i m (hsize i)).trans (pow_le_pow_right₀ hA1
        (Nat.pow_le_pow_right (by omega : 0 < 2 * R + 2) hdepth))
    have hsum : ∑ i, (c i).sampleNormBound s ≤ (m : ℝ) * V := by
      calc
        _ ≤ ∑ _i : Fin k, V := sum_le_sum (fun i _ => hchildren i)
        _ = (k : ℝ) * V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hkreal (by linarith)
    have hS0 : 0 ≤ ∑ i, (c i).sampleNormBound s :=
      sum_nonneg (fun i _ => sampleNormBound_nonneg s (c i))
    have hbase : 1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s) ≤ A * V := by
      have hh := mul_le_mul hkreal (add_le_add (le_refl (2 : ℝ)) hsum)
        (by linarith : (0 : ℝ) ≤ 2 + ∑ i, (c i).sampleNormBound s) (Nat.cast_nonneg m)
      have hpoly := mul_le_mul_of_nonneg_left hV
        (show 0 ≤ (m : ℝ) ^ 2 + 4 * m + 2 by positivity)
      dsimp [A]
      nlinarith
    have hnonneg : 0 ≤ 1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s) := by
      positivity
    have hR : s * (Nat.log 2 k + 3) ≤ R :=
      Nat.mul_le_mul_left s (Nat.add_le_add_right (Nat.log_mono_right hk) 3)
    have hpow : (1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s)) ^
        (s * (Nat.log 2 k + 3)) ≤ (A * V) ^ R :=
      (pow_le_pow_left₀ hnonneg hbase _).trans
        (pow_le_pow_right₀ (by nlinarith) hR)
    have heq : (A * V) ^ R = A ^ ((E + 1) * R) := by
      dsimp only [V]
      rw [← pow_succ', ← pow_mul]
    have hplus : 1 + A ^ ((E + 1) * R) ≤ A ^ ((E + 1) * R + 1) := by
      have hz : 1 ≤ A ^ ((E + 1) * R) := one_le_pow₀ hA1
      rw [pow_succ]
      nlinarith
    have hexponent : (E + 1) * R + 1 ≤ (2 * R + 2) ^ (D + 1) := by
      have hRE : R ≤ R * E := by simpa using Nat.mul_le_mul_left R hE
      rw [pow_succ]
      change (E + 1) * R + 1 ≤ E * (2 * R + 2)
      nlinarith
    change 1 + (1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s)) ^
      (s * (Nat.log 2 k + 3)) ≤ A ^ ((2 * R + 2) ^ (1 + D))
    calc
      _ ≤ 1 + (A * V) ^ R := add_le_add (le_refl (1 : ℝ)) hpow
      _ = 1 + A ^ ((E + 1) * R) := by rw [heq]
      _ ≤ A ^ ((E + 1) * R + 1) := hplus
      _ ≤ _ := pow_le_pow_right₀ hA1 (by simpa [Nat.add_comm] using hexponent)

end TwoPointCorrelations.AC0Circuit
end MCircuitsCircuitNormBudget

section MCircuitsCircuitRecursiveApproximation
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem AC0Circuit.exists_polynomial_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : AC0Circuit n) :
    ∃ P : BooleanCube n → ℝ, WalshDegreeLE P (c.approximationDegree s) ∧
      ν.probability (fun x => P x ≠ c.indicator x) ≤
        (c.size : ℝ) * (7 / 8 : ℝ) ^ s := by
  induction c with
  | literal i b =>
    refine ⟨(AC0Circuit.literal i b).indicator, literal_indicator_degree i b, ?_⟩
    simp only [ne_eq, not_true_eq_false, FiniteLaw.probability, FiniteLaw.average,
      ite_false, mul_zero, sum_const_zero]
    positivity
  | @andGate k children ih =>
    choose P hP he using ih
    let d := univ.sup (fun i => (children i).approximationDegree s)
    have hdeg i : WalshDegreeLE (P i) d :=
      (hP i).mono (le_sup (f := fun i => (children i).approximationDegree s) (mem_univ i))
    obtain ⟨Q, hQ, herror⟩ := exists_composed_and_approximation ν k s d
      (fun i => (children i).eval) P hdeg
      (fun i => ((children i).size : ℝ) * (7 / 8 : ℝ) ^ s) he
    refine ⟨Q, hQ, ?_⟩
    have hid (x : BooleanCube n) : (AC0Circuit.andGate children).indicator x =
        boolAndValue (fun i => (children i).eval x) := by
      simp only [AC0Circuit.indicator, AC0Circuit.eval, boolAndValue, decide_eq_true_eq]
    simp only [hid]
    convert herror using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  | @orGate k children ih =>
    choose P hP he using ih
    let d := univ.sup (fun i => (children i).approximationDegree s)
    have hdeg i : WalshDegreeLE (P i) d :=
      (hP i).mono (le_sup (f := fun i => (children i).approximationDegree s) (mem_univ i))
    obtain ⟨Q, hQ, herror⟩ := exists_composed_or_approximation ν k s d
      (fun i => (children i).eval) P hdeg
      (fun i => ((children i).size : ℝ) * (7 / 8 : ℝ) ^ s) he
    refine ⟨Q, hQ, ?_⟩
    have hid (x : BooleanCube n) : (AC0Circuit.orGate children).indicator x =
        boolOrValue (fun i => (children i).eval x) := by
      simp only [AC0Circuit.indicator, AC0Circuit.eval, boolOrValue, decide_eq_true_eq]
    simp only [hid]
    convert herror using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]

end TwoPointCorrelations
end MCircuitsCircuitRecursiveApproximation

section MCircuitsCircuitDegreeBound
namespace TwoPointCorrelations.AC0Circuit

open Finset
open scoped Classical

theorem approximationDegree_le {n : ℕ} (s : ℕ) (hs : 1 ≤ s)
    (c : AC0Circuit n) (m : ℕ) (hm : c.size ≤ m) :
    c.approximationDegree s ≤ (s * (Nat.log 2 m + 3)) ^ c.depth := by
  induction c generalizing m with
  | literal i b => simp [approximationDegree, depth]
  | @andGate k children ih | @orGate k children ih =>
    have hm' : 1 + ∑ i, (children i).size ≤ m := hm
    have hsize (i : Fin k) : (children i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (children j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (children i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (children i).size_pos)
    have hk : k ≤ m := by omega
    let B := s * (Nat.log 2 m + 3)
    let D := univ.sup (fun i => (children i).depth)
    have hB : 0 < B := by dsimp [B]; positivity
    have hsup : (univ.sup fun i => (children i).approximationDegree s) ≤ B ^ D := by
      apply Finset.sup_le
      intro i _
      exact (ih i m (hsize i)).trans
        (Nat.pow_le_pow_right hB (le_sup (f := fun i => (children i).depth) (mem_univ i)))
    have hlog : s * (Nat.log 2 k + 3) ≤ B :=
      Nat.mul_le_mul_left s (Nat.add_le_add_right (Nat.log_mono_right hk) 3)
    change (univ.sup fun i => (children i).approximationDegree s) * s *
      (Nat.log 2 k + 3) ≤ B ^ (1 + D)
    calc
      _ ≤ B ^ D * s * (Nat.log 2 k + 3) := by gcongr
      _ = B ^ D * (s * (Nat.log 2 k + 3)) := by ring
      _ ≤ B ^ D * B := Nat.mul_le_mul_left _ hlog
      _ = B ^ (1 + D) := by rw [Nat.add_comm 1 D, pow_succ]

end TwoPointCorrelations.AC0Circuit
end MCircuitsCircuitDegreeBound

section MCircuitsCircuitBravermanApproximation
namespace TwoPointCorrelations

theorem AC0Circuit.polynomial_error_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (hs : 1 ≤ s) (c : AC0Circuit n) :
    ∃ (P : BooleanCube n → ℝ) (E : AC0Circuit n),
      WalshDegreeLE P ((s * (Nat.log 2 c.size + 3)) ^ c.depth) ∧
      E.depth ≤ 4 * c.depth + 1 ∧
      E.size ≤ exceptionPolynomialBound c.size s * c.size ∧
      ν.probability (fun x => E.eval x = true) ≤ (c.size : ℝ) * (7 / 8 : ℝ) ^ s ∧
      (∀ x, E.eval x ≠ true → P x = c.indicator x) ∧
      ∀ x, |P x| ≤ (2 * ((c.size : ℝ) + 1) ^ 2) ^
        ((2 * (s * (Nat.log 2 c.size + 3)) + 2) ^ c.depth) := by
  let H := c.certificate ν s
  refine ⟨H.polynomial, H.error, ?_, H.error_depth, ?_, H.error_probability,
    H.exact_off_error, ?_⟩
  · exact H.degree_bound.mono (AC0Circuit.approximationDegree_le s hs c c.size le_rfl)
  · exact H.error_size.trans (AC0Circuit.exceptionSizeBound_le s c c.size le_rfl)
  · intro x
    exact (H.norm_bound x).trans (AC0Circuit.sampleNormBound_le s c c.size le_rfl)

end TwoPointCorrelations
end MCircuitsCircuitBravermanApproximation

section MCircuitsCircuitTreeWalk
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace BooleanDecisionTree

lemma queryVariables_depth_state {n : ℕ} (is : List (Fin n))
    (k : PartialAssignment n → BooleanDecisionTree n) (ρ : PartialAssignment n) :
    ∃ τ : PartialAssignment n,
      (queryVariables is k ρ).depth = is.length + (k τ).depth ∧
      (∀ j ∉ is.toFinset, τ j = ρ j) ∧
      (∀ j ∈ is.toFinset, ∃ b, τ j = some b) := by
  induction is generalizing ρ with
  | nil => exact ⟨ρ, by simp [queryVariables], fun _ _ => rfl, by simp⟩
  | cons i is ih =>
    obtain ⟨b, hb⟩ : ∃ b : Bool,
        max (queryVariables is k (Function.update ρ i (some false))).depth
            (queryVariables is k (Function.update ρ i (some true))).depth =
          (queryVariables is k (Function.update ρ i (some b))).depth := by
      by_cases h : (queryVariables is k (Function.update ρ i (some false))).depth ≤
          (queryVariables is k (Function.update ρ i (some true))).depth
      · exact ⟨true, max_eq_right h⟩
      · exact ⟨false, max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩
    obtain ⟨τ, ht, hout, hin⟩ := ih (Function.update ρ i (some b))
    refine ⟨τ, ?_, ?_, ?_⟩
    · simp only [queryVariables, depth, hb, ht, List.length_cons]
      omega
    · intro j hj
      have hj' : j ∉ is.toFinset := fun h => hj (by simp [h])
      have hji : j ≠ i := fun h => hj (by simp [h])
      rw [hout j hj']
      simp [hji]
    · intro j hj
      by_cases hj' : j ∈ is.toFinset
      · exact hin j hj'
      · have hji : j = i := by simpa [hj'] using hj
        subst j
        exact ⟨b, by simpa using hout i hj'⟩

lemma queryVariables_depth_witness {n : ℕ} (is : List (Fin n))
    (k : PartialAssignment n → BooleanDecisionTree n) (ρ : PartialAssignment n) :
    ∃ x : BooleanCube n, (queryVariables is k ρ).depth =
      is.length + (k (ρ.assign is.toFinset x)).depth := by
  obtain ⟨τ, ht, hout, hin⟩ := queryVariables_depth_state is k ρ
  let x : BooleanCube n := fun i => (τ i).getD false
  have he : τ = ρ.assign is.toFinset x := by
    funext i
    by_cases hi : i ∈ is.toFinset
    · obtain ⟨b, hb⟩ := hin i hi
      simp [PartialAssignment.assign, hi, x, hb]
    · simp [PartialAssignment.assign, hi, hout i hi]
  exact ⟨x, by simpa only [he] using ht⟩

end BooleanDecisionTree

lemma CubeTerm.satisfied_of_live_empty {n : ℕ} (C : CubeTerm n)
    (ρ : PartialAssignment n) (hC : C.Compatible ρ) (h : C.live ρ = ∅) :
    C.Satisfied ρ := by
  intro i hi
  rcases hC i hi with hn | hv
  · have hm : i ∈ C.live ρ := mem_filter.mpr ⟨hi, hn⟩
    rw [h] at hm
    exact False.elim (notMem_empty i hm)
  · exact hv

theorem canonicalDNFTree_depth_walk {n : ℕ} (F : List (CubeTerm n))
    (ρ : PartialAssignment n) : ∃ bs : List (DNFQueryBlock n),
      CanonicalDNFWalk F ρ bs ∧ (canonicalDNFTree F ρ).depth ≤ DNFQueryBlock.length bs := by
  induction F generalizing ρ with
  | nil => exact ⟨[], .nil _ _, le_refl _⟩
  | cons C F ih =>
    by_cases hC : C.Compatible ρ
    · by_cases he : C.live ρ = ∅
      · refine ⟨[], .nil _ _, ?_⟩
        have hs := C.satisfied_of_live_empty ρ hC he
        simp [canonicalDNFTree, hC, he, BooleanDecisionTree.queryVariables, hs,
          BooleanDecisionTree.depth, DNFQueryBlock.length]
      · have hne := Finset.nonempty_iff_ne_empty.mpr he
        let k := fun τ => if C.Satisfied τ then BooleanDecisionTree.leaf true
          else canonicalDNFTree F τ
        obtain ⟨x, hx⟩ := BooleanDecisionTree.queryVariables_depth_witness
          ((C.live ρ).sort (· ≤ ·)) k ρ
        simp only [Finset.sort_toFinset, Finset.length_sort] at hx
        have hdepth : (canonicalDNFTree (C :: F) ρ).depth =
            (C.live ρ).card + (k (ρ.assign (C.live ρ) x)).depth := by
          simpa only [canonicalDNFTree, hC, ite_true] using hx
        by_cases hs : C.Satisfied (ρ.assign (C.live ρ) x)
        · refine ⟨[⟨C, C.live ρ, x⟩], .step x hC hne (.nil _ _), ?_⟩
          simp [hdepth, k, hs, BooleanDecisionTree.depth, DNFQueryBlock.length]
        · obtain ⟨bs, hbs, hb⟩ := ih (ρ.assign (C.live ρ) x)
          refine ⟨⟨C, C.live ρ, x⟩ :: bs, .step x hC hne hbs, ?_⟩
          simpa only [hdepth, k, hs, ite_false, DNFQueryBlock.length] using
            Nat.add_le_add_left hb (C.live ρ).card
    · obtain ⟨bs, hbs, hb⟩ := ih ρ
      refine ⟨bs, .skip hC hbs, ?_⟩
      simpa only [canonicalDNFTree, hC, ite_false] using hb

end TwoPointCorrelations
end MCircuitsCircuitTreeWalk

section MCircuitsCircuitSwitchingLemma
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finite_geometric_tail (n s : ℕ) (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    (∑ i : Fin (n + 1), if s ≤ i.val then q ^ i.val else 0) ≤ 2 * q ^ s := by
  let I := (univ : Finset (Fin (n + 1))).filter (fun i => s ≤ i.val)
  have hs : (∑ i : Fin (n + 1), if s ≤ i.val then q ^ i.val else 0) =
      ∑ i ∈ I, q ^ i.val := (sum_filter _ _).symm
  rw [hs]
  calc
    _ ≤ ∑ j ∈ range (n + 1), q ^ s * (1 / 2 : ℝ) ^ j := by
      apply sum_le_sum_of_injOn (fun i : Fin (n + 1) => i.val - s)
      · intro i hi j hj hij
        apply Fin.ext
        have his := (mem_filter.mp hi).2
        have hjs := (mem_filter.mp hj).2
        change i.val - s = j.val - s at hij
        omega
      · intro _ hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
      · intro i hi
        have his := (mem_filter.mp hi).2
        calc
          q ^ i.val = q ^ s * q ^ (i.val - s) := by rw [← pow_add, Nat.add_sub_of_le his]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqhalf _) (pow_nonneg hq _)
      · intro j _ _
        positivity
    _ = q ^ s * ∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ q ^ s * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (pow_nonneg hq _)
    _ = _ := mul_comm _ _

theorem canonicalDNFTree_switching {n w : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (s : ℕ) :
    (restrictionLaw n p hp hp1.le).probability
      (fun ρ => s ≤ (canonicalDNFTree F ρ).depth) ≤
      2 * (((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ s := by
  let μ := restrictionLaw n p hp hp1.le
  let q := ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))
  let E := fun i : Fin (n + 1) => fun ρ : PartialAssignment n =>
    s ≤ i.val ∧ ∃ bs, CanonicalDNFWalk F ρ bs ∧ DNFQueryBlock.length bs = i.val
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hcover : μ.probability (fun ρ => s ≤ (canonicalDNFTree F ρ).depth) ≤
      μ.probability (fun ρ => ∃ i : Fin (n + 1), E i ρ) := by
    apply μ.probability_mono
    intro ρ hρ
    obtain ⟨bs, hb, hdepth⟩ := canonicalDNFTree_depth_walk F ρ
    let i : Fin (n + 1) := ⟨DNFQueryBlock.length bs, Nat.lt_succ_of_le hb.length_le_dimension⟩
    exact ⟨i, hρ.trans hdepth, bs, hb, rfl⟩
  have heach (i : Fin (n + 1)) : μ.probability (E i) ≤
      if s ≤ i.val then q ^ i.val else 0 := by
    by_cases his : s ≤ i.val
    · rw [ite_eq_left his]
      apply (μ.probability_mono (fun ρ hρ => hρ.2)).trans
      have hb := canonicalWalk_probability F hF p hp hp1 (h := i.val)
      simpa only [q, mul_pow] using hb
    · rw [ite_eq_right his]
      have he : μ.probability (E i) = 0 := by
        unfold FiniteLaw.probability
        calc
          _ = μ.average (fun _ => 0) := by
            apply congrArg μ.average
            funext ρ
            simp [E, his]
          _ = 0 := μ.average_const 0
      exact he.le
  exact hcover.trans ((μ.probability_exists_le E).trans
    ((sum_le_sum (fun i _ => heach i)).trans (finite_geometric_tail n s q hq0 hq)))

theorem dnf_restriction_has_shallow_tree {n w : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (t : ℕ) :
    (restrictionLaw n p hp hp1.le).probability
      (fun ρ => ¬ ∃ T : BooleanDecisionTree n, T.depth ≤ t ∧
        ∀ x, T.eval x = dnfEval F (ρ.apply x)) ≤
      2 * (((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (t + 1) := by
  apply (FiniteLaw.probability_mono _ ?_).trans
    (canonicalDNFTree_switching F hF p hp hp1 hq (t + 1))
  intro ρ hρ
  have hn : ¬ (canonicalDNFTree F ρ).depth ≤ t := by
    intro ht
    exact hρ ⟨canonicalDNFTree F ρ, ht, canonicalDNFTree_eval F ρ⟩
  omega

end TwoPointCorrelations
end MCircuitsCircuitSwitchingLemma

section MCircuitsCircuitGateSwitching
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def decisionTreeDisjunction {n k : ℕ} (T : Fin k → BooleanDecisionTree n) :
    List (CubeTerm n) :=
  (univ : Finset (Fin k)).toList.flatMap (fun i => (T i).toDNF)

theorem decisionTreeDisjunction_eval {n k : ℕ} (T : Fin k → BooleanDecisionTree n)
    (x : BooleanCube n) :
    dnfEval (decisionTreeDisjunction T) x = decide (∃ i, (T i).eval x = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dnfEval_eq_true, decisionTreeDisjunction, List.mem_flatMap,
    Finset.mem_toList, mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨C, ⟨i, hC⟩, he⟩
    exact ⟨i, (T i).toDNF_eval x ▸ (dnfEval_eq_true _ _).mpr ⟨C, hC, he⟩⟩
  · rintro ⟨i, hi⟩
    have hh : dnfEval (T i).toDNF x = true := by rwa [(T i).toDNF_eval]
    obtain ⟨C, hC, he⟩ := (dnfEval_eq_true _ _).mp hh
    exact ⟨C, ⟨i, hC⟩, he⟩

theorem decisionTreeDisjunction_width {n k r : ℕ} (T : Fin k → BooleanDecisionTree n)
    (hT : ∀ i, (T i).depth ≤ r) :
    ∀ C ∈ decisionTreeDisjunction T, C.support.card ≤ r := by
  intro C hC
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hC
  exact ((T i).toDNF_width C hi).trans (hT i)

theorem disjunction_restriction_switching {n k r : ℕ} (f : Fin k → BooleanCube n → Bool)
    (hf : ∀ i, HasSmallDecisionTree (f i) r)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2) :
    (restrictionLaw n p hp hp1.le).probability (fun ρ =>
      ¬ HasSmallDecisionTree (fun x => decide (∃ i, f i (ρ.apply x) = true)) r) ≤
      2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  choose T hT he using hf
  have hF := decisionTreeDisjunction_width T hT
  have hh := dnf_restriction_has_shallow_tree (decisionTreeDisjunction T) hF p hp hp1 hq r
  apply (FiniteLaw.probability_mono _ ?_).trans hh
  intro ρ hρ hgood
  apply hρ
  obtain ⟨S, hS, hs⟩ := hgood
  refine ⟨S, hS, ?_⟩
  intro x
  rw [hs, decisionTreeDisjunction_eval]
  simp only [he]

theorem conjunction_restriction_switching {n k r : ℕ} (f : Fin k → BooleanCube n → Bool)
    (hf : ∀ i, HasSmallDecisionTree (f i) r)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2) :
    (restrictionLaw n p hp hp1.le).probability (fun ρ =>
      ¬ HasSmallDecisionTree (fun x => decide (∀ i, f i (ρ.apply x) = true)) r) ≤
      2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  have hh := disjunction_restriction_switching (fun i x => Bool.not (f i x))
    (fun i => (hf i).negate) p hp hp1 hq
  apply (FiniteLaw.probability_mono _ ?_).trans hh
  intro ρ hρ hgood
  apply hρ
  have heq : (fun x => Bool.not (decide (∃ i, Bool.not (f i (ρ.apply x)) = true))) =
      (fun x => decide (∀ i, f i (ρ.apply x) = true)) := by
    funext x
    by_cases hall : ∀ i, f i (ρ.apply x) = true
    · simp [hall]
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hn : ∃ i, Bool.not (f i (ρ.apply x)) = true := by
        refine ⟨i, ?_⟩
        cases h : f i (ρ.apply x) <;> simp_all
      simp only [hn, decide_true, Bool.not_true, hall, decide_false]
  have hneg := hgood.negate
  exact Eq.mp (congrArg (fun f => HasSmallDecisionTree f r) heq) hneg

end TwoPointCorrelations
end MCircuitsCircuitGateSwitching

section MCircuitsCircuitDepthSwitching
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem FiniteLaw.average_probability_le_union {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (E : α → β → Prop)
    (bad : ι → α → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ x, (∀ i, ¬ bad i x) → ν.probability (E x) ≤ δ) :
    μ.average (fun x => ν.probability (E x)) ≤
      (∑ i, μ.probability (bad i)) + δ := by
  calc
    _ ≤ μ.average (fun x => (if ∃ i, bad i x then 1 else 0) + δ) := by
      apply μ.average_mono
      intro x
      by_cases hx : ∃ i, bad i x
      · simpa only [ite_eq_left hx] using
          (ν.probability_le_one (E x)).trans (by linarith)
      · simpa only [ite_eq_right hx, zero_add] using
          hgood x (fun i hi => hx ⟨i, hi⟩)
    _ = μ.probability (fun x => ∃ i, bad i x) + δ := by
      simp only [FiniteLaw.probability, FiniteLaw.average, mul_add,
        sum_add_distrib, ← sum_mul, μ.total, one_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hx : ∃ i, bad i x <;> simp [hx]
    _ ≤ _ := add_le_add (μ.probability_exists_le bad) le_rfl

namespace AC0Circuit

theorem restriction_shallow {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (r : ℕ) (hr : 1 ≤ r)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (d : ℕ) (c : AC0Circuit n) (hc : c.depth ≤ d) :
    (restrictionLaw n (p ^ d) (pow_nonneg hp _) (pow_le_one₀ hp hp1.le)).probability
      (fun ρ => ¬ HasSmallDecisionTree (fun x => c.eval (ρ.apply x)) r) ≤
      (c.size : ℝ) *
        (2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1)) := by
  let δ := 2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  induction d generalizing c with
  | zero =>
    cases c with
    | literal i b =>
      have he (ρ : PartialAssignment n) :
          ¬ (¬ HasSmallDecisionTree (fun x => (literal i b).eval (ρ.apply x)) r) :=
        not_not.mpr (literal_hasSmallDecisionTree i b hr ρ)
      simpa only [FiniteLaw.probability, he, ite_false, FiniteLaw.average_const,
        size, Nat.cast_one, one_mul] using hδ
    | andGate children => simp [depth] at hc
    | orGate children => simp [depth] at hc
  | succ d ih =>
    let μ := restrictionLaw n (p ^ d) (pow_nonneg hp _) (pow_le_one₀ hp hp1.le)
    let ν := restrictionLaw n p hp hp1.le
    have hcompose (E : PartialAssignment n → Prop) :
        (restrictionLaw n (p ^ (d + 1)) (pow_nonneg hp _)
          (pow_le_one₀ hp hp1.le)).probability E =
        μ.average (fun ρ => ν.probability (fun τ => E (composeRestriction ρ τ))) := by
      unfold FiniteLaw.probability
      exact (restrictionLaw_compose (p ^ d) p (pow_nonneg hp _)
        (pow_le_one₀ hp hp1.le) hp hp1.le (fun ρ => if E ρ then 1 else 0)).symm
    cases c with
    | literal i b =>
      have he (ρ : PartialAssignment n) :
          ¬ (¬ HasSmallDecisionTree (fun x => (literal i b).eval (ρ.apply x)) r) :=
        not_not.mpr (literal_hasSmallDecisionTree i b hr ρ)
      simpa only [FiniteLaw.probability, he, ite_false, FiniteLaw.average_const,
        size, Nat.cast_one, one_mul] using hδ
    | andGate children =>
      have hchild (i) : (children i).depth ≤ d := by
        have hi := Finset.le_sup (f := fun i => (children i).depth) (mem_univ i)
        simp only [depth] at hc
        omega
      rw [hcompose]
      apply (FiniteLaw.average_probability_le_union μ ν _
        (fun i ρ => ¬ HasSmallDecisionTree (fun x => (children i).eval (ρ.apply x)) r)
        δ hδ ?_).trans
      · calc
          _ ≤ (∑ i, ((children i).size : ℝ) * δ) + δ := by
            exact add_le_add (sum_le_sum (fun i _ => ih (children i) (hchild i))) le_rfl
          _ = _ := by simp only [size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]; rw [← sum_mul]; ring
      · intro ρ hρ
        have hh := conjunction_restriction_switching
          (fun i x => (children i).eval (ρ.apply x)) (fun i => not_not.mp (hρ i))
          p hp hp1 hq
        simpa only [eval, composeRestriction_apply] using hh
    | orGate children =>
      have hchild (i) : (children i).depth ≤ d := by
        have hi := Finset.le_sup (f := fun i => (children i).depth) (mem_univ i)
        simp only [depth] at hc
        omega
      rw [hcompose]
      apply (FiniteLaw.average_probability_le_union μ ν _
        (fun i ρ => ¬ HasSmallDecisionTree (fun x => (children i).eval (ρ.apply x)) r)
        δ hδ ?_).trans
      · calc
          _ ≤ (∑ i, ((children i).size : ℝ) * δ) + δ := by
            exact add_le_add (sum_le_sum (fun i _ => ih (children i) (hchild i))) le_rfl
          _ = _ := by simp only [size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]; rw [← sum_mul]; ring
      · intro ρ hρ
        have hh := disjunction_restriction_switching
          (fun i x => (children i).eval (ρ.apply x)) (fun i => not_not.mp (hρ i))
          p hp hp1 hq
        simpa only [eval, composeRestriction_apply] using hh

end AC0Circuit

end TwoPointCorrelations
end MCircuitsCircuitDepthSwitching

section MBoundsSingletonFamily
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

theorem singleton_family_bound (system : I → OrderedPrimeSystem ι) (K : ℕ)
    (hsize : ∀ i, K ≤ (system i).size)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log N) / H ≤ 1)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * ∑ x : ι → P,
      if (system i).Holds (integerPrimeAssignment Subtype.val x)
        then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      (∑ i, weight i) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ K := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : 0 ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / H := by positivity
  rw [mul_assoc, sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply ((system i).reciprocal_sum_bound P hP hV H N hH hN hlo hhi).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hdelta (hsize i))
    (pow_nonneg (by linarith) _)

theorem outer_singleton_family_bound
    (Ξ : I → Type*) [∀ i, Fintype (Ξ i)]
    (system : ∀ i, Ξ i → OrderedPrimeSystem ι) (K : ℕ)
    (hsize : ∀ i x, K ≤ (system i x).size)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log N) / H ≤ 1)
    (outerWeight : ∀ i, Ξ i → ℝ) (hout : ∀ i x, 0 ≤ outerWeight i x)
    (outerMass : ℝ) (hmass : ∀ i, ∑ x, outerWeight i x ≤ outerMass)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * ∑ x, outerWeight i x * ∑ y : ι → P,
      if (system i x).Holds (integerPrimeAssignment Subtype.val y)
        then ∏ z, ((y z).val : ℝ)⁻¹ else 0) ≤
      (∑ i, weight i) * outerMass * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ K := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : 0 ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / H := by positivity
  have hs (i : I) := singleton_family_bound (system i) K (hsize i) P hP hV H N hH hN
    hlo hhi hdelta (outerWeight i) (hout i)
  rw [mul_assoc, mul_assoc, sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply (hs i).trans
  have hm := mul_le_mul_of_nonneg_right (hmass i)
    (mul_nonneg (pow_nonneg (show 0 ≤ primeHarmonicMass P by linarith) (Fintype.card ι)) (pow_nonneg hd K))
  simpa only [mul_assoc] using hm

theorem singleton_record_weight_bound (R N D : ℕ)
    (encode : I → CrudeWordCode R N D) (hinj : Function.Injective encode)
    (weight : I → ℝ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ i, weight i ≤ W) :
    (∑ i, weight i) ≤ (Fintype.card (CrudeWordCode R N D) : ℝ) * W := by
  have hcard := Fintype.card_le_of_injective encode hinj
  calc
    _ ≤ ∑ _i : I, W := sum_le_sum (fun i _ => hw i)
    _ = (Fintype.card I : ℝ) * W := by simp only [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hW

end TwoPointCorrelations
end MBoundsSingletonFamily

section MWalksForestCode
namespace TwoPointCorrelations

open BinaryTree

def forestBits : BinaryTree Bool → List Bool
  | .nil => [false]
  | .node b l r => true :: b :: (forestBits l ++ forestBits r)

@[simp] theorem forestBits_length (t : BinaryTree Bool) :
    (forestBits t).length = 3 * t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node b l r hl hr => simp only [forestBits, List.length_cons, List.length_append,
      hl, hr, numNodes]; omega

def parseForestBits : ℕ → List Bool → Option (BinaryTree Bool × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some (.nil, rest)
  | fuel + 1, true :: b :: rest => do
      let (l, rest') ← parseForestBits fuel rest
      let (r, rest'') ← parseForestBits fuel rest'
      some (.node b l r, rest'')
  | _ + 1, _ => none

theorem parseForestBits_encode (t : BinaryTree Bool) (fuel : ℕ)
    (hf : t.numNodes < fuel) (rest : List Bool) :
    parseForestBits fuel (forestBits t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | nil =>
      cases fuel with
      | zero => simp only [numNodes] at hf; omega
      | succ fuel => rfl
  | node b l r hl hr =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hlf : l.numNodes < fuel := by simp only [numNodes] at hf; omega
          have hrf : r.numNodes < fuel := by simp only [numNodes] at hf; omega
          simp [forestBits, List.append_assoc, parseForestBits, hl fuel hlf, hr fuel hrf]

def paddedForestBits (N : ℕ) (t : BinaryTree Bool) : List Bool :=
  forestBits t ++ List.replicate (3 * (N - t.numNodes)) false

lemma paddedForestBits_length (N : ℕ) (t : BinaryTree Bool) (ht : t.numNodes ≤ N) :
    (paddedForestBits N t).length = 3 * N + 1 := by
  simp only [paddedForestBits, List.length_append, forestBits_length, List.length_replicate]
  omega

theorem paddedForestBits_injective (N : ℕ) :
    Function.Injective (fun t : {t : BinaryTree Bool // t.numNodes ≤ N} =>
      paddedForestBits N t.val) := by
  intro t u heq
  apply Subtype.ext
  have hp := congrArg (parseForestBits (N + 1)) heq
  simp only [paddedForestBits] at hp
  rw [parseForestBits_encode _ _ (by omega),
    parseForestBits_encode _ _ (by omega)] at hp
  exact congrArg Prod.fst (Option.some.inj hp)

def boundedForestCode (N : ℕ) (t : {t : BinaryTree Bool // t.numNodes ≤ N}) :
    Fin (3 * N + 1) → Bool :=
  fun i => (paddedForestBits N t.val).get
    ⟨i, by rw [paddedForestBits_length N t.val t.property]; exact i.isLt⟩

theorem boundedForestCode_injective (N : ℕ) : Function.Injective (boundedForestCode N) := by
  intro t u heq
  apply paddedForestBits_injective N
  apply List.ext_get
  · rw [paddedForestBits_length N t.val t.property,
      paddedForestBits_length N u.val u.property]
  · intro i ht hu
    have hi : i < 3 * N + 1 := by simpa only [paddedForestBits_length N t.val t.property] using ht
    exact congrFun heq ⟨i, hi⟩

theorem card_bounded_forests (N : ℕ) :
    Nat.card {t : BinaryTree Bool // t.numNodes ≤ N} ≤ 2 ^ (3 * N + 1) := by
  have h := Nat.card_le_card_of_injective (boundedForestCode N) (boundedForestCode_injective N)
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h

end TwoPointCorrelations
end MWalksForestCode

section MWalksColumnCode
namespace TwoPointCorrelations

instance boundedForestFinite (N : ℕ) : Finite {t : BinaryTree Bool // t.numNodes ≤ N} :=
  Finite.of_injective (boundedForestCode N) (boundedForestCode_injective N)

noncomputable instance boundedForestFintype (N : ℕ) :
    Fintype {t : BinaryTree Bool // t.numNodes ≤ N} := Fintype.ofFinite _

abbrev ColumnCode (N segments omitted imperfect : ℕ) :=
  {t : BinaryTree Bool // t.numNodes ≤ N} ×
  (Fin (2 * N) → Bool) × (Fin segments → Fin N × Fin N) ×
  (Fin omitted → Fin N) × (Fin imperfect → Fin N)

theorem card_columnCode_le (N segments omitted imperfect : ℕ) :
    Fintype.card (ColumnCode N segments omitted imperfect) ≤
      2 ^ (5 * N + 1) * N ^ (2 * segments + omitted + imperfect) := by
  have hshape : Fintype.card {t : BinaryTree Bool // t.numNodes ≤ N} ≤ 2 ^ (3 * N + 1) := by
    simpa only [Nat.card_eq_fintype_card] using card_bounded_forests N
  simp only [ColumnCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  calc
    _ ≤ 2 ^ (3 * N + 1) *
        (2 ^ (2 * N) * ((N * N) ^ segments * (N ^ omitted * N ^ imperfect))) := by
      exact Nat.mul_le_mul_right _ hshape
    _ = _ := by
      rw [mul_pow]
      simp only [← pow_add]
      ring_nf

theorem patterns_le_columnCode {Pattern : Type*} [Fintype Pattern]
    (N segments omitted imperfect : ℕ)
    (encode : Pattern → ColumnCode N segments omitted imperfect)
    (decode : ColumnCode N segments omitted imperfect → Pattern)
    (hdecode : ∀ p, decode (encode p) = p) :
    Fintype.card Pattern ≤ 2 ^ (5 * N + 1) * N ^ (2 * segments + omitted + imperfect) := by
  apply (Fintype.card_le_of_injective encode ?_).trans (card_columnCode_le _ _ _ _)
  intro p q heq
  have h := congrArg decode heq
  simpa only [hdecode] using h

end TwoPointCorrelations
end MWalksColumnCode

end DyadicChowlaOai007
