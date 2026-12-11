import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai01: 18 source units.
-/

namespace DyadicChowlaOai007

section MBasic
open scoped BigOperators

namespace TwoPointCorrelations

noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n

def correlationSum (f g : ℕ → ℂ) (h₁ h₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (n + h₁) * g (n + h₂)

def affineSum (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (a₁ * n + b₁) * g (a₂ * n + b₂)

def progressionSum (f g : ℕ → ℂ) (h l b N : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % l = b % l), f n * g (n + h)

def Multiplicative (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n

def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1

@[simp] theorem liouville_mul (m n : ℕ) :
    liouville (m * n) = liouville m * liouville n := by
  simp [liouville, ArithmeticFunction.liouville_apply_mul]

@[simp] theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  have h : (ArithmeticFunction.liouville n) ^ 2 = (1 : ℤ) := by
    rw [ArithmeticFunction.liouville_apply hn, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  unfold liouville
  exact_mod_cast h

theorem liouville_affine_dilation (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₂ * (a₁ * n + b₁)) *
        liouville (a₁ * (a₂ * n + b₂)) := by
  have hs := liouville_sq (Nat.mul_ne_zero ha₁ ha₂)
  calc
    _ = liouville (a₁ * a₂) ^ 2 *
        (liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂)) := by rw [hs, one_mul]
    _ = _ := by simp only [liouville_mul]; ring

theorem liouville_affine_ordered (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (horder : a₂ * b₁ ≤ a₁ * b₂) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₁ * a₂ * n + a₂ * b₁) *
        liouville (a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁)) := by
  rw [liouville_affine_dilation a₁ a₂ b₁ b₂ n ha₁ ha₂]
  congr 2
  · congr 1; ring
  · calc
      a₁ * (a₂ * n + b₂) = a₁ * a₂ * n + a₁ * b₂ := by ring
      _ = a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁) := by omega

theorem liouville_multiplicative : Multiplicative liouville := by
  intro m n _ _ _
  exact liouville_mul m n

theorem liouville_oneBounded : OneBounded liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, liouville_sq hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]

end TwoPointCorrelations
end MBasic

section MPretentiousDistance
namespace TwoPointCorrelations

open scoped ComplexConjugate
open Filter Finset

def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime

noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)

noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

def UniformlyNonpretentious (f : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ (N : ℝ) →
      K ≤ squaredDistance f (characterTwist χ t) N

lemma characterTwist_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖characterTwist χ t n‖ ≤ 1 := by
  simpa only [characterTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using
    χ.norm_le_one (n : ZMod q)

lemma squaredDistance_nonneg (f g : ℕ → ℂ) (N : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    0 ≤ squaredDistance f g N := by
  apply Finset.sum_nonneg
  intro p hp
  apply div_nonneg
  · have hnorm : ‖f p * conj (g p)‖ ≤ 1 := by
      calc
        ‖f p * conj (g p)‖ = ‖f p‖ * ‖g p‖ := by simp
        _ ≤ 1 * 1 := mul_le_mul (hf p) (hg p) (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm)
  · positivity

lemma squaredDistance_conj (f g : ℕ → ℂ) (N : ℕ) :
    squaredDistance (fun n => conj (f n)) (fun n => conj (g n)) N =
      squaredDistance f g N := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro p hp
  congr 2
  rw [← map_mul]
  simp

lemma characterTwist_conj {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) :
    characterTwist (χ.ringHomComp (starRingEnd ℂ)) (-t) n =
      conj (characterTwist χ t n) := by
  simp only [characterTwist, MulChar.ringHomComp_apply, map_mul,
    ← Complex.exp_conj]
  congr 2
  simp only [neg_mul, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg]

lemma UniformlyNonpretentious.conj {f : ℕ → ℂ}
    (hf : UniformlyNonpretentious f) :
    UniformlyNonpretentious (fun n => conj (f n)) := by
  intro q hq χ K
  filter_upwards [hf q hq (χ.ringHomComp (starRingEnd ℂ)) K] with N hN
  intro t ht
  have h := hN (-t) (by simpa using ht)
  have heq : characterTwist (χ.ringHomComp (starRingEnd ℂ)) (-t) =
      fun n => conj (characterTwist χ t n) := by
    funext n
    exact characterTwist_conj χ t n
  rw [heq] at h
  simpa only [← squaredDistance_conj f (fun n => conj (characterTwist χ t n)) N,
    Complex.conj_conj] using h

lemma squaredDistance_finite_prime_change (f b g : ℕ → ℂ) (N : ℕ)
    (P : Finset ℕ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (heq : ∀ p, Nat.Prime p → p ∉ P → b p = f p) :
    |squaredDistance b g N - squaredDistance f g N| ≤
      2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  let S := primesUpTo N
  have hterm (p : ℕ) (hp : 0 < p) :
      |(1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ)| ≤ 2 / (p : ℝ) := by
    have hdiff : ‖f p - b p‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by linarith [hf p hp, hb p hp])
    have hprod : ‖(f p - b p) * conj (g p)‖ ≤ 2 := by
      calc
        ‖(f p - b p) * conj (g p)‖ = ‖f p - b p‖ * ‖g p‖ := by simp
        _ ≤ 2 * 1 := mul_le_mul hdiff (hg p hp) (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hre : |(f p * conj (g p)).re - (b p * conj (g p)).re| ≤ 2 := by
      calc
        |(f p * conj (g p)).re - (b p * conj (g p)).re| =
          |((f p - b p) * conj (g p)).re| := by rw [sub_mul, Complex.sub_re]
        _ ≤ ‖(f p - b p) * conj (g p)‖ := Complex.abs_re_le_norm _
        _ ≤ 2 := hprod
    rw [← sub_div, show (1 - (b p * conj (g p)).re) -
      (1 - (f p * conj (g p)).re) =
        (f p * conj (g p)).re - (b p * conj (g p)).re by ring,
      abs_div, show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (Nat.cast_nonneg p)]
    exact div_le_div_of_nonneg_right hre (Nat.cast_nonneg p)
  have htermP (p : ℕ) (hp : p ∈ S) :
      |(1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ)| ≤
      if p ∈ P then 2 / (p : ℝ) else 0 := by
    split_ifs with hP
    · exact hterm p ((Finset.mem_filter.mp hp).2.pos)
    · have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      rw [heq p hprime hP, sub_self, abs_zero]
  calc
    |squaredDistance b g N - squaredDistance f g N| =
      |∑ p ∈ S, ((1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ))| := by
          rw [Finset.sum_sub_distrib]
          rfl
    _ ≤ ∑ p ∈ S, |(1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, if p ∈ P then 2 / (p : ℝ) else 0 := Finset.sum_le_sum htermP
    _ = ∑ p ∈ S.filter (fun p => p ∈ P), 2 / (p : ℝ) := by rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ P, 2 / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p hp hnot
        positivity
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

lemma UniformlyNonpretentious.finite_prime_change {f b : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (P : Finset ℕ)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (heq : ∀ p, Nat.Prime p → p ∉ P → b p = f p) :
    UniformlyNonpretentious b := by
  intro q hq χ K
  filter_upwards [hfnp q hq χ (K + 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))] with N hN
  intro t ht
  have hdist := squaredDistance_finite_prime_change f b (characterTwist χ t) N
    P hf hb (fun n _ => characterTwist_norm_le_one χ t n) heq
  have hlow := hN t ht
  have := (abs_le.mp hdist).1
  linarith

lemma UniformlyNonpretentious.finite_family {ι : Type*} [Finite ι]
    {f : ℕ → ℂ} (hfnp : UniformlyNonpretentious f) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (P : Finset ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (χ : ∀ i, DirichletCharacter ℂ (q i)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i (b : ℕ → ℂ),
      (∀ n, 0 < n → ‖b n‖ ≤ 1) →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
      ∀ t : ℝ, |t| ≤ (N : ℝ) → K ≤ squaredDistance b (characterTwist (χ i) t) N := by
  have hfamily : ∀ᶠ N : ℕ in atTop, ∀ i,
      ∀ t : ℝ, |t| ≤ (N : ℝ) →
        K + 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤
          squaredDistance f (characterTwist (χ i) t) N := by
    rw [Filter.eventually_all]
    intro i
    exact hfnp (q i) (hq i) (χ i) _
  filter_upwards [hfamily] with N hN
  intro i b hb heq t ht
  have hdist := squaredDistance_finite_prime_change f b (characterTwist (χ i) t) N
    P hf hb (fun n _ => characterTwist_norm_le_one (χ i) t n) heq
  have hlow := hN i t ht
  have := (abs_le.mp hdist).1
  linarith

end TwoPointCorrelations
end MPretentiousDistance

section MPublishedInputs
namespace TwoPointCorrelations

open scoped BigOperators
open MeasureTheory

noncomputable def additiveCharacter (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def shortExponentialSum (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * additiveCharacter α n

noncomputable def shortExponentialIntegral (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖shortExponentialSum b H α y‖

noncomputable def mrtModulusCutoff (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))

noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))

def MRTDistanceLowerBound (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ mrtModulusCutoff X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X

def MRTShortExponentialInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
        shortExponentialIntegral b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)

def MRTLiouvilleShortInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    shortExponentialIntegral liouville X H α ≤
      C * (H : ℝ) * (X : ℝ) * mrtShortError X H

theorem UniformlyNonpretentious.bounded_moduli {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (Q : ℕ) (K : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q : ℕ, 0 < q → q ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ), OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ t : ℝ, |t| ≤ (N : ℝ) → K ≤ squaredDistance b (characterTwist χ t) N := by
  classical
  let ι := (Σ q : Fin Q, DirichletCharacter ℂ (q.val + 1))
  have hfamily := hfnp.finite_family (ι := ι) hf P
    (fun i => i.1.val + 1) (fun _ => Nat.succ_pos _) (fun i => i.2) K
  filter_upwards [hfamily] with N hN
  intro q hq hqQ χ b hb heq t ht
  cases q with
  | zero => omega
  | succ q =>
      exact hN ⟨⟨q, Nat.lt_of_succ_le hqQ⟩, χ⟩ b hb heq t ht

theorem UniformlyNonpretentious.eventually_mrt_lower_bound {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (H : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ, OneBounded b →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) → MRTDistanceLowerBound b N H M := by
  have hfinite := hfnp.bounded_moduli hf P (Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ))) M
  filter_upwards [hfinite] with N hN
  intro b hb heq q hq hqCutoff χ t ht
  have hqQ : q ≤ Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ)) := by
    exact_mod_cast hqCutoff.trans ((min_le_right _ _).trans (Nat.le_ceil _))
  exact hN q hq hqQ χ b hb heq t ht

theorem MRTShortExponentialInput.normalized (hMRT : MRTShortExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
      ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
        ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
          shortExponentialIntegral b X H α / ((H : ℝ) * (X : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError X H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro X H hH hX b hmult hbounded M hM α
  have hHp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply (div_le_iff₀ (mul_pos hHp hXp)).mpr
  convert hbound X H hH hX b hmult hbounded M hM α using 1
  ring

theorem MRTShortExponentialInput.finite_prime_changes
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) (P : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ), 10 ≤ H → ∀ M : ℝ,
      ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ,
        Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) → ∀ α : ℝ,
          shortExponentialIntegral b N H α / ((H : ℝ) * (N : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError N H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT.normalized
  refine ⟨C, hC, ?_⟩
  intro H hH M
  filter_upwards [hfnp.eventually_mrt_lower_bound hf P H M,
    Filter.eventually_ge_atTop H] with N hN hHN
  intro b hmult hb heq α
  exact hbound N H hH hHN b hmult hb M (hN b hb heq) α

end TwoPointCorrelations
end MPublishedInputs

section MCircuitsFourierCorrection
namespace TwoPointCorrelations

open Finset

abbrev BooleanCube (n : ℕ) := Fin n → Bool

noncomputable def cubeAverage {n : ℕ} (f : BooleanCube n → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (BooleanCube n)

lemma cubeAverage_add {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x + g x) = cubeAverage f + cubeAverage g := by
  simp [cubeAverage, Finset.sum_add_distrib, add_div]

lemma cubeAverage_sub {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x - g x) = cubeAverage f - cubeAverage g := by
  simp [cubeAverage, Finset.sum_sub_distrib, sub_div]

lemma cubeAverage_mul_const {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => c * f x) = c * cubeAverage f := by
  simp only [cubeAverage, ← Finset.mul_sum, mul_div_assoc]

@[simp] lemma cubeAverage_const {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : BooleanCube n => c) = c := by
  simp [cubeAverage, Finset.sum_const]

lemma cubeAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BooleanCube n → ℝ) :
    cubeAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeAverage (f i) := by
  simp only [cubeAverage, Finset.sum_div]
  rw [Finset.sum_comm]

lemma cubeAverage_mono {n : ℕ} {f g : BooleanCube n → ℝ}
    (h : ∀ x, f x ≤ g x) : cubeAverage f ≤ cubeAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

def booleanSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma booleanSign_not (b : Bool) : booleanSign (!b) = -booleanSign b := by
  cases b <;> norm_num [booleanSign]

@[simp] lemma booleanSign_sq (b : Bool) : booleanSign b * booleanSign b = 1 := by
  cases b <;> norm_num [booleanSign]

@[simp] lemma abs_booleanSign (b : Bool) : |booleanSign b| = 1 := by
  cases b <;> norm_num [booleanSign]

def walsh {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : ℝ :=
  ∏ i ∈ S, booleanSign (x i)

@[simp] lemma walsh_empty {n : ℕ} (x : BooleanCube n) : walsh ∅ x = 1 := by
  simp [walsh]

@[simp] lemma abs_walsh {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    |walsh S x| = 1 := by
  simp [walsh, Finset.abs_prod]

@[simp] lemma walsh_mul_self {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    walsh S x * walsh S x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  simp

def flipBit {n : ℕ} (i : Fin n) : BooleanCube n ≃ BooleanCube n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]

lemma walsh_flipBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : BooleanCube n) :
    walsh S (flipBit i x) = if i ∈ S then -walsh S x else walsh S x := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hrest : (∏ j ∈ S.erase i, booleanSign ((flipBit i x) j)) =
        ∏ j ∈ S.erase i, booleanSign (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [flipBit, Function.update_of_ne (mem_erase.mp hj).1]
    unfold walsh
    rw [← Finset.prod_erase_mul _ _ hi, hrest,
      ← Finset.prod_erase_mul _ (fun j => booleanSign (x j)) hi]
    simp [flipBit]
  · rw [ite_eq_right hi]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by intro h; subst j; exact hi hj
    simp [flipBit, Function.update_of_ne hji]

lemma cubeAverage_eq_zero_of_flip {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : cubeAverage f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [cubeAverage, hz]

lemma cubeAverage_walsh {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    cubeAverage (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply cubeAverage_eq_zero_of_flip _ i
  intro x
  simp [walsh_flipBit, hi]

lemma cubeAverage_walsh_mul {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [ite_eq_right hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply cubeAverage_eq_zero_of_flip _ i
    intro x
    by_cases hSi : i ∈ S
    · have hTi : i ∉ T := fun h => hi ⟨fun _ => h, fun _ => hSi⟩
      simp [walsh_flipBit, hSi, hTi]
    · have hTi : i ∈ T := by
        by_contra hnot
        apply hi
        simp [hSi, hnot]
      simp [walsh_flipBit, hSi, hTi]

def lowWalshSets (n t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => S.Nonempty ∧ S.card ≤ t)

noncomputable def walshCoefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := cubeAverage (fun x => f x * walsh S x)

noncomputable def lowWalshCorrection {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : ℝ :=
  ∑ S ∈ lowWalshSets n t, walshCoefficient f S * walsh S x

noncomputable def lowWalshMass {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ lowWalshSets n t, |walshCoefficient f S|

lemma cubeAverage_lowWalshCorrection {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (lowWalshCorrection f t) = 0 := by
  change cubeAverage (fun x => ∑ S ∈ lowWalshSets n t, walshCoefficient f S * walsh S x) = 0
  rw [cubeAverage_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [cubeAverage_mul_const, cubeAverage_walsh (mem_filter.mp hS).2.1, mul_zero]

lemma lowWalshCorrection_abs_le {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : |lowWalshCorrection f t x| ≤ lowWalshMass f t := by
  unfold lowWalshCorrection lowWalshMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp

lemma lowWalshCorrection_coefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    cubeAverage (fun x => lowWalshCorrection f t x * walsh S x) = walshCoefficient f S := by
  simp only [lowWalshCorrection, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, cubeAverage_mul_const, cubeAverage_walsh_mul]
  simp [hS]

noncomputable def correctedCubeDensity {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (x : BooleanCube n) : ℝ :=
  (f x - lowWalshCorrection f t x + a) / (1 + a)

lemma correctedCubeDensity_nonneg {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    ∀ x, 0 ≤ correctedCubeDensity f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (lowWalshCorrection f t x)).trans
    ((lowWalshCorrection_abs_le f t x).trans hmass)
  linarith [hf x]

lemma cubeAverage_correctedCubeDensity {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : cubeAverage f = 1) (ha : 0 ≤ a) :
    cubeAverage (correctedCubeDensity f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold correctedCubeDensity
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [cubeAverage_mul_const, cubeAverage_add, cubeAverage_sub,
    hf, cubeAverage_lowWalshCorrection, cubeAverage_const]
  field_simp
  ring

lemma correctedCubeDensity_coefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    walshCoefficient (correctedCubeDensity f t a) S = 0 := by
  unfold walshCoefficient correctedCubeDensity
  have heq : (fun x => (f x - lowWalshCorrection f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - lowWalshCorrection f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, cubeAverage_mul_const, cubeAverage_add, cubeAverage_sub,
    lowWalshCorrection_coefficient f t S hS, cubeAverage_mul_const,
    cubeAverage_walsh (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (walshCoefficient f S - walshCoefficient f S + a * 0) = 0
  ring

theorem correctedCubeDensity_totalVariation_le {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    cubeAverage (fun x => |correctedCubeDensity f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : BooleanCube n) :
      |correctedCubeDensity f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : correctedCubeDensity f t a x - f x =
        (-lowWalshCorrection f t x + a * (1 - f x)) / (1 + a) := by
      unfold correctedCubeDensity
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (lowWalshCorrection_abs_le f t x).trans hmass
    have hF : |1 - f x| ≤ 1 + f x := by
      rw [abs_le]
      constructor <;> linarith [hf x]
    calc
      |-lowWalshCorrection f t x + a * (1 - f x)| ≤
          |lowWalshCorrection f t x| + a * |1 - f x| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_add_le (-lowWalshCorrection f t x) (a * (1 - f x))
      _ ≤ a + a * (1 + f x) := add_le_add hH (mul_le_mul_of_nonneg_left hF ha)
      _ = a * (2 + f x) := by ring
  have hav := cubeAverage_mono hpoint
  rw [cubeAverage_mul_const, cubeAverage_add, cubeAverage_const, hmean] at hav
  linarith

noncomputable def cubePattern {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0

lemma cubePattern_walsh_expansion {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) :
    (2 : ℝ) ^ S.card * cubePattern S z x =
      ∑ T ∈ S.powerset, walsh T z * walsh T x := by
  have hcoord (i : Fin n) : 1 + booleanSign (z i) * booleanSign (x i) =
      if x i = z i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hz : z i <;> norm_num [booleanSign, hx, hz]
  have hprod : (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) =
      (2 : ℝ) ^ S.card * cubePattern S z x := by
    by_cases h : ∀ i ∈ S, x i = z i
    · calc
        (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) =
            ∏ _i ∈ S, (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [hcoord, ite_eq_left (h i hi)]
        _ = (2 : ℝ) ^ S.card * cubePattern S z x := by
          rw [cubePattern, ite_eq_left h]
          simp
    · have hex : ∃ i ∈ S, x i ≠ z i := by
        push Not at h
        exact h
      obtain ⟨i, hi, hneq⟩ := hex
      have hz : (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) = 0 := by
        apply Finset.prod_eq_zero hi
        rw [hcoord, ite_eq_right hneq]
      simp [hz, cubePattern, h]
  rw [← hprod, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib]
  rfl

lemma cubeAverage_pattern_of_walsh {n : ℕ} (g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) (z : BooleanCube n) (hmean : cubeAverage g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → walshCoefficient g T = 0) :
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * walshCoefficient g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [walshCoefficient] using hmean
    · intro T hT hne
      rw [hcoeff T (mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have hscale : (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) = 1 := by
    calc
      (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) =
          cubeAverage (fun x => (2 : ℝ) ^ S.card * (g x * cubePattern S z x)) :=
        (cubeAverage_mul_const _ _).symm
      _ = cubeAverage (fun x => ∑ T ∈ S.powerset,
          walsh T z * (g x * walsh T x)) := by
        congr 1
        funext x
        rw [mul_left_comm, cubePattern_walsh_expansion, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * walshCoefficient g T := by
        rw [cubeAverage_sum]
        apply Finset.sum_congr rfl
        intro T hT
        exact cubeAverage_mul_const _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]

def TWiseUniformDensity {n : ℕ} (g : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : BooleanCube n,
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card

lemma correctedCubeDensity_tWiseUniform {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : cubeAverage f = 1) (ha : 0 ≤ a) :
    TWiseUniformDensity (correctedCubeDensity f t a) t := by
  intro S hS z
  apply cubeAverage_pattern_of_walsh _ S z (cubeAverage_correctedCubeDensity f t a hmean ha)
  intro T hTS hT
  apply correctedCubeDensity_coefficient
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩

theorem fourierCorrection {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    (∀ x, 0 ≤ correctedCubeDensity f t a x) ∧
      cubeAverage (correctedCubeDensity f t a) = 1 ∧
      TWiseUniformDensity (correctedCubeDensity f t a) t ∧
      cubeAverage (fun x => |correctedCubeDensity f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨correctedCubeDensity_nonneg f t a hf ha hmass,
    cubeAverage_correctedCubeDensity f t a hmean ha,
    correctedCubeDensity_tWiseUniform f t a hmean ha,
    correctedCubeDensity_totalVariation_le f t a hf hmean ha hmass⟩

end TwoPointCorrelations
end MCircuitsFourierCorrection

section MCircuitsCircuitComparison
namespace TwoPointCorrelations

open Finset

inductive AC0Circuit (n : ℕ) where
  | literal (i : Fin n) (positive : Bool)
  | andGate {k : ℕ} (children : Fin k → AC0Circuit n)
  | orGate {k : ℕ} (children : Fin k → AC0Circuit n)

namespace AC0Circuit

def eval {n : ℕ} : AC0Circuit n → BooleanCube n → Bool
  | .literal i positive, x => if positive then x i else !(x i)
  | .andGate children, x => decide (∀ i, eval (children i) x = true)
  | .orGate children, x => decide (∃ i, eval (children i) x = true)

def depth {n : ℕ} : AC0Circuit n → ℕ
  | .literal _ _ => 0
  | .andGate children => 1 + Finset.univ.sup (fun i => depth (children i))
  | .orGate children => 1 + Finset.univ.sup (fun i => depth (children i))

def size {n : ℕ} : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate children => 1 + ∑ i, size (children i)
  | .orGate children => 1 + ∑ i, size (children i)

lemma size_pos {n : ℕ} (c : AC0Circuit n) : 0 < c.size := by
  cases c <;> simp [size]

noncomputable def indicator {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) : ℝ :=
  if c.eval x then 1 else 0

lemma abs_centered_indicator {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num

end AC0Circuit

def BravermanDepth22Input : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        TWiseUniformDensity g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε

lemma abs_cubeAverage_le {n : ℕ} (f : BooleanCube n → ℝ) :
    |cubeAverage f| ≤ cubeAverage (fun x => |f x|) := by
  unfold cubeAverage
  rw [abs_div, show |(Fintype.card (BooleanCube n) : ℝ)| =
    (Fintype.card (BooleanCube n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma circuit_event_le_totalVariation {n : ℕ} (c : AC0Circuit n)
    (f g : BooleanCube n → ℝ) (hmass : cubeAverage f = cubeAverage g) :
    |cubeAverage (fun x => f x * c.indicator x) -
      cubeAverage (fun x => g x * c.indicator x)| ≤
        cubeAverage (fun x => |f x - g x|) / 2 := by
  have hzero : cubeAverage (fun x => f x - g x) = 0 := by
    rw [cubeAverage_sub, hmass, sub_self]
  have heq : cubeAverage (fun x => f x * c.indicator x) -
      cubeAverage (fun x => g x * c.indicator x) =
      cubeAverage (fun x => (f x - g x) * (c.indicator x - 1 / 2)) := by
    have hpoint : (fun x => (f x - g x) * (c.indicator x - 1 / 2)) =
        (fun x => (f x * c.indicator x - g x * c.indicator x) -
          (1 / 2 : ℝ) * (f x - g x)) := by
      funext x
      ring
    rw [hpoint, cubeAverage_sub, cubeAverage_sub, cubeAverage_mul_const, hzero]
    ring
  rw [heq]
  apply (abs_cubeAverage_le _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.abs_centered_indicator]
    ring
  rw [hpoint, cubeAverage_mul_const]
  exact le_of_eq (by ring)

theorem BravermanDepth22Input.fourier_comparison (hBraverman : BravermanDepth22Input) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ a → lowWalshMass f t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hdepth ε hε hεmax t ht f a hf hmean ha hmass
  let g := correctedCubeDensity f t a
  have hcorr := fourierCorrection f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := circuit_event_le_totalVariation c f g (hmean.trans hcorr.2.1.symm)
  have hTVbound : cubeAverage (fun x => |f x - g x|) / 2 ≤ 3 * a / 2 := by
    simpa only [abs_sub_comm] using hcorr.2.2.2
  calc
    |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
        |cubeAverage (fun x => f x * c.indicator x) -
          cubeAverage (fun x => g x * c.indicator x)| +
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| :=
      abs_sub_le _ _ _
    _ ≤ 3 * a / 2 + ε := add_le_add (hTV.trans hTVbound) hBrav

end TwoPointCorrelations
end MCircuitsCircuitComparison

section MCircuitsCircuitClauseIndependence
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {n : ℕ}

lemma cubeAverage_pattern (S : Finset (Fin n)) (z : BooleanCube n) :
    cubeAverage (cubePattern S z) = 1 / (2 : ℝ) ^ S.card := by
  have hm : cubeAverage (fun _ : BooleanCube n => (1 : ℝ)) = 1 := cubeAverage_const 1
  have hc : ∀ T ⊆ S, T.Nonempty → walshCoefficient (fun _ => (1 : ℝ)) T = 0 := by
    intro T _ hT
    simpa only [walshCoefficient, one_mul] using cubeAverage_walsh hT
  simpa only [one_mul] using cubeAverage_pattern_of_walsh (fun _ => 1) S z hm hc

lemma cubePattern_nonneg (S : Finset (Fin n)) (z x : BooleanCube n) :
    0 ≤ cubePattern S z x := by
  unfold cubePattern
  split_ifs <;> norm_num

lemma cubePattern_antitone {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (z x : BooleanCube n) : cubePattern S z x ≤ cubePattern T z x := by
  unfold cubePattern
  by_cases hS : ∀ i ∈ S, x i = z i
  · have hT : ∀ i ∈ T, x i = z i := fun i hi => hS i (hTS hi)
    rw [ite_eq_left hS, ite_eq_left hT]
  · rw [ite_eq_right hS]
    split_ifs <;> norm_num

lemma TWiseUniformDensity.large_pattern_bound {n t : ℕ} {g : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (hn : ∀ x, 0 ≤ g x)
    (S : Finset (Fin n)) (ht : t ≤ S.card) (z : BooleanCube n) :
    0 ≤ cubeAverage (fun x => g x * cubePattern S z x) ∧
      cubeAverage (fun x => g x * cubePattern S z x) ≤ 1 / (2 : ℝ) ^ t := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq ht
  refine ⟨?_, ?_⟩
  · have hh := cubeAverage_mono (fun x => mul_nonneg (hn x) (cubePattern_nonneg S z x))
    simpa only [cubeAverage_const] using hh
  · calc
      cubeAverage (fun x => g x * cubePattern S z x) ≤
          cubeAverage (fun x => g x * cubePattern T z x) :=
        cubeAverage_mono (fun x => mul_le_mul_of_nonneg_left
          (cubePattern_antitone hTS z x) (hn x))
      _ = 1 / (2 : ℝ) ^ t := by rw [hg T (by omega) z, hT]

theorem TWiseUniformDensity.clause_error {n t : ℕ} {g : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (hn : ∀ x, 0 ≤ g x)
    (hm : cubeAverage g = 1) (S : Finset (Fin n)) (z : BooleanCube n) :
    |cubeAverage (fun x => g x * (1 - cubePattern S z x)) -
      cubeAverage (fun x => 1 - cubePattern S z x)| ≤ 1 / (2 : ℝ) ^ t := by
  have heq : cubeAverage (fun x => g x * (1 - cubePattern S z x)) -
      cubeAverage (fun x => 1 - cubePattern S z x) =
      cubeAverage (cubePattern S z) - cubeAverage (fun x => g x * cubePattern S z x) := by
    simp_rw [mul_sub, mul_one]
    rw [cubeAverage_sub, cubeAverage_sub, hm, cubeAverage_const]
    ring
  rw [heq]
  by_cases hS : S.card ≤ t
  · rw [hg S hS z, cubeAverage_pattern, sub_self, abs_zero]
    positivity
  · have hlarge := hg.large_pattern_bound hn S (by omega) z
    have hsmall : 0 ≤ cubeAverage (cubePattern S z) := by
      rw [cubeAverage_pattern]
      positivity
    have hbound : cubeAverage (cubePattern S z) ≤ 1 / (2 : ℝ) ^ t := by
      rw [cubeAverage_pattern]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact abs_le.mpr ⟨by linarith [hlarge.2], by linarith [hlarge.1]⟩

end TwoPointCorrelations
end MCircuitsCircuitClauseIndependence

section MCircuitsCircuitPolynomialMean
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {n : ℕ}

def cubeRestrict (S : Finset (Fin n)) (x : BooleanCube n) : S → Bool := fun i => x i

noncomputable def cubeExtend (S : Finset (Fin n)) (z : S → Bool) : BooleanCube n :=
  fun i => if hi : i ∈ S then z ⟨i, hi⟩ else false

lemma cubePattern_extend (S : Finset (Fin n)) (z : S → Bool) (x : BooleanCube n) :
    cubePattern S (cubeExtend S z) x = if cubeRestrict S x = z then 1 else 0 := by
  have heq : (∀ i ∈ S, x i = cubeExtend S z i) ↔ cubeRestrict S x = z := by
    constructor
    · intro h
      funext i
      simpa only [cubeRestrict, cubeExtend, dite_eq_left i.property] using h i i.property
    · intro h i hi
      have hh := congrFun h ⟨i, hi⟩
      simpa only [cubeRestrict, cubeExtend, dite_eq_left hi] using hh
  simp only [cubePattern, heq]

lemma cube_function_partition (S : Finset (Fin n)) (φ : (S → Bool) → ℝ)
    (x : BooleanCube n) :
    φ (cubeRestrict S x) = ∑ z : S → Bool, φ z * cubePattern S (cubeExtend S z) x := by
  simp only [cubePattern_extend]
  simp

lemma TWiseUniformDensity.restricted_mean {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (S : Finset (Fin n)) (hS : S.card ≤ t)
    (φ : (S → Bool) → ℝ) :
    cubeAverage (fun x => g x * φ (cubeRestrict S x)) =
      (∑ z : S → Bool, φ z) / (2 : ℝ) ^ S.card := by
  have heq : (fun x => g x * φ (cubeRestrict S x)) =
      fun x => ∑ z : S → Bool, φ z * (g x * cubePattern S (cubeExtend S z) x) := by
    funext x
    rw [cube_function_partition S φ x, mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  rw [heq, cubeAverage_sum]
  simp_rw [cubeAverage_mul_const, hg S hS]
  simp only [div_eq_mul_inv, sum_mul, one_mul]

lemma uniformDensity_tWise (t : ℕ) :
    TWiseUniformDensity (fun _ : BooleanCube n => (1 : ℝ)) t := by
  intro S _ z
  simpa only [one_mul] using cubeAverage_pattern S z

lemma TWiseUniformDensity.restricted_expectation {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (S : Finset (Fin n)) (hS : S.card ≤ t)
    (φ : (S → Bool) → ℝ) :
    cubeAverage (fun x => g x * φ (cubeRestrict S x)) =
      cubeAverage (fun x => φ (cubeRestrict S x)) := by
  rw [hg.restricted_mean S hS φ]
  simpa only [one_mul] using ((uniformDensity_tWise t).restricted_mean S hS φ).symm

lemma TWiseUniformDensity.walsh_expectation {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (S : Finset (Fin n)) (hS : S.card ≤ t) :
    cubeAverage (fun x => g x * walsh S x) = cubeAverage (walsh S) := by
  have heq (x : BooleanCube n) :
      walsh S x = ∏ i : S, booleanSign (cubeRestrict S x i) := by
    simp only [walsh, cubeRestrict]
    exact (Finset.prod_attach S (fun i => booleanSign (x i))).symm
  have hfun : walsh S = fun x => ∏ i : S, booleanSign (cubeRestrict S x i) := funext heq
  rw [hfun]
  exact hg.restricted_expectation S hS (fun z => ∏ i : S, booleanSign (z i))

def WalshDegreeLE (F : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∃ a : Finset (Fin n) → ℝ, ∀ x,
    F x = ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
      a S * walsh S x

lemma TWiseUniformDensity.polynomial_expectation {t : ℕ} {g F : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (hF : WalshDegreeLE F t) :
    cubeAverage (fun x => g x * F x) = cubeAverage F := by
  obtain ⟨a, ha⟩ := hF
  have hfun : F = fun x => ∑ S ∈ (univ : Finset (Finset (Fin n))).filter
      (fun S => S.card ≤ t), a S * walsh S x := funext ha
  rw [hfun]
  simp_rw [mul_sum]
  rw [cubeAverage_sum, cubeAverage_sum]
  apply sum_congr rfl
  intro S hS
  have hs : S.card ≤ t := (mem_filter.mp hS).2
  have heq : (fun x => g x * (a S * walsh S x)) =
      fun x => a S * (g x * walsh S x) := by funext x; ring
  rw [heq, cubeAverage_mul_const, cubeAverage_mul_const, hg.walsh_expectation S hs]

theorem TWiseUniformDensity.sandwich_error {t : ℕ} {g F P Q : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (hn : ∀ x, 0 ≤ g x)
    (hP : WalshDegreeLE P t) (hQ : WalshDegreeLE Q t)
    (hPF : ∀ x, P x ≤ F x) (hFQ : ∀ x, F x ≤ Q x)
    {ε : ℝ} (hgap : cubeAverage (fun x => Q x - P x) ≤ ε) :
    |cubeAverage (fun x => g x * F x) - cubeAverage F| ≤ ε := by
  have hp := cubeAverage_mono (fun x => mul_le_mul_of_nonneg_left (hPF x) (hn x))
  have hq := cubeAverage_mono (fun x => mul_le_mul_of_nonneg_left (hFQ x) (hn x))
  rw [hg.polynomial_expectation hP] at hp
  rw [hg.polynomial_expectation hQ] at hq
  have hp' := cubeAverage_mono hPF
  have hq' := cubeAverage_mono hFQ
  rw [cubeAverage_sub] at hgap
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TwoPointCorrelations
end MCircuitsCircuitPolynomialMean

section MCircuitsCircuitPolynomialAlgebra
namespace TwoPointCorrelations

open Finset
open scoped Classical symmDiff

variable {n : ℕ}

lemma walsh_mul (S T : Finset (Fin n)) (x : BooleanCube n) :
    walsh S x * walsh T x = walsh (S ∆ T) x := by
  have hd : Disjoint (S ∆ T) (S ∩ T) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_symmDiff, mem_inter] at hi hi'
    tauto
  have hu : (S ∆ T) ∪ (S ∩ T) = S ∪ T := by
    ext i
    simp only [mem_union, mem_symmDiff, mem_inter]
    tauto
  have he : walsh (S ∪ T) x * walsh (S ∩ T) x = walsh S x * walsh T x :=
    prod_union_inter
  have hh : walsh (S ∪ T) x = walsh (S ∆ T) x * walsh (S ∩ T) x := by
    simpa only [walsh, hu] using
      (prod_union hd : (∏ i ∈ (S ∆ T) ∪ (S ∩ T), booleanSign (x i)) = _)
  rw [hh, mul_assoc, walsh_mul_self, mul_one] at he
  exact he.symm

lemma WalshDegreeLE.of_walsh (S : Finset (Fin n)) {t : ℕ} (hS : S.card ≤ t) :
    WalshDegreeLE (walsh S) t := by
  refine ⟨fun T => if T = S then 1 else 0, ?_⟩
  intro x
  simp [hS]

lemma WalshDegreeLE.const (c : ℝ) (t : ℕ) :
    WalshDegreeLE (fun _ : BooleanCube n => c) t := by
  refine ⟨fun S => if S = ∅ then c else 0, ?_⟩
  intro x
  simp

lemma WalshDegreeLE.smul {F : BooleanCube n → ℝ} {t : ℕ}
    (hF : WalshDegreeLE F t) (c : ℝ) : WalshDegreeLE (fun x => c * F x) t := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun S => c * a S, ?_⟩
  intro x
  dsimp only
  rw [ha, mul_sum]
  apply sum_congr rfl
  intro S _
  ring

lemma WalshDegreeLE.sub {F G : BooleanCube n → ℝ} {t : ℕ}
    (hF : WalshDegreeLE F t) (hG : WalshDegreeLE G t) :
    WalshDegreeLE (fun x => F x - G x) t := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨fun S => a S - b S, ?_⟩
  intro x
  dsimp only
  rw [ha, hb, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  ring

lemma WalshDegreeLE.sum {ι : Type*} (I : Finset ι) (F : ι → BooleanCube n → ℝ)
    {t : ℕ} (hF : ∀ i ∈ I, WalshDegreeLE (F i) t) :
    WalshDegreeLE (fun x => ∑ i ∈ I, F i x) t := by
  choose a ha using fun i : I => hF i i.property
  refine ⟨fun S => ∑ i : I, a i S, ?_⟩
  intro x
  dsimp only
  rw [← sum_coe_sort I]
  simp_rw [ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  exact (sum_mul _ _ _).symm

lemma WalshDegreeLE.mul {F G : BooleanCube n → ℝ} {p q : ℕ}
    (hF : WalshDegreeLE F p) (hG : WalshDegreeLE G q) :
    WalshDegreeLE (fun x => F x * G x) (p + q) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  let A := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ p)
  let B := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ q)
  have heq : (fun x => F x * G x) = fun x =>
      ∑ S ∈ A, ∑ T ∈ B, (a S * b T) * walsh (S ∆ T) x := by
    funext x
    rw [ha, hb, sum_mul]
    apply sum_congr rfl
    intro S _
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    rw [← walsh_mul]
    ring
  rw [heq]
  apply WalshDegreeLE.sum A
  intro S hS
  apply WalshDegreeLE.sum B
  intro T hT
  apply WalshDegreeLE.smul
  apply WalshDegreeLE.of_walsh
  calc
    (S ∆ T).card ≤ (S ∪ T).card := card_le_card symmDiff_subset_union
    _ ≤ S.card + T.card := card_union_le S T
    _ ≤ p + q := add_le_add (mem_filter.mp hS).2 (mem_filter.mp hT).2

end TwoPointCorrelations
end MCircuitsCircuitPolynomialAlgebra

section MCircuitsCircuitSemiExact
namespace TwoPointCorrelations

variable {n : ℕ}

noncomputable def semiExactMinorant (P : BooleanCube n → ℝ) (x : BooleanCube n) : ℝ :=
  1 - (1 - P x) ^ 2

lemma semiExactMinorant_le {F P : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hzero : ∀ x, F x = 0 → P x = 0) :
    ∀ x, semiExactMinorant P x ≤ F x := by
  intro x
  rcases hF x with hx | hx
  · simp [semiExactMinorant, hzero x hx, hx]
  · rw [hx]
    unfold semiExactMinorant
    nlinarith [sq_nonneg (1 - P x)]

lemma semiExactMinorant_gap {F P : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hzero : ∀ x, F x = 0 → P x = 0) :
    ∀ x, F x - semiExactMinorant P x = (F x - P x) ^ 2 := by
  intro x
  rcases hF x with hx | hx
  · simp [semiExactMinorant, hzero x hx, hx]
  · simp only [semiExactMinorant, hx]
    ring

lemma WalshDegreeLE.minorant {P : BooleanCube n → ℝ} {d : ℕ}
    (hP : WalshDegreeLE P d) : WalshDegreeLE (semiExactMinorant P) (d + d) := by
  have hp := (WalshDegreeLE.const (n := n) 1 d).sub hP
  have hs := hp.mul hp
  have hq := (WalshDegreeLE.const (n := n) 1 (d + d)).sub hs
  change WalshDegreeLE (fun x => 1 - (1 - P x) ^ 2) (d + d)
  simpa only [pow_two] using hq

theorem TWiseUniformDensity.semiExact_lower {t : ℕ}
    {g F F₀ P : BooleanCube n → ℝ}
    (hg : TWiseUniformDensity g t) (hn : ∀ x, 0 ≤ g x)
    (hF₀ : ∀ x, F₀ x = 0 ∨ F₀ x = 1)
    (hzero : ∀ x, F₀ x = 0 → P x = 0)
    (hdeg : WalshDegreeLE (semiExactMinorant P) t)
    {δu δg ε : ℝ}
    (hu : cubeAverage (fun x => |F x - F₀ x|) ≤ δu)
    (hmu : cubeAverage (fun x => g x * |F x - F₀ x|) ≤ δg)
    (herr : cubeAverage (fun x => (F₀ x - P x) ^ 2) ≤ ε) :
    cubeAverage F - (δu + δg + ε) ≤ cubeAverage (fun x => g x * F x) := by
  have hu' : cubeAverage F ≤ cubeAverage F₀ + δu := by
    have hb : ∀ x, F x ≤ F₀ x + |F x - F₀ x| := by
      intro x
      linarith [le_abs_self (F x - F₀ x)]
    have h := cubeAverage_mono hb
    rw [cubeAverage_add] at h
    linarith
  have hgap : cubeAverage F₀ - cubeAverage (semiExactMinorant P) ≤ ε := by
    rw [← cubeAverage_sub]
    simpa only [semiExactMinorant_gap hF₀ hzero] using herr
  have hlow : cubeAverage (semiExactMinorant P) ≤
      cubeAverage (fun x => g x * F₀ x) := by
    have h := cubeAverage_mono (fun x => mul_le_mul_of_nonneg_left
      (semiExactMinorant_le hF₀ hzero x) (hn x))
    rw [hg.polynomial_expectation hdeg] at h
    exact h
  have hmu' : cubeAverage (fun x => g x * F₀ x) ≤
      cubeAverage (fun x => g x * F x) + δg := by
    have hb : ∀ x, g x * F₀ x ≤ g x * F x + g x * |F x - F₀ x| := by
      intro x
      have h : F₀ x ≤ F x + |F x - F₀ x| := by
        have ha := le_abs_self (F₀ x - F x)
        rw [abs_sub_comm] at ha
        linarith
      have h' := mul_le_mul_of_nonneg_left h (hn x)
      nlinarith only [h']
    have h := cubeAverage_mono hb
    rw [cubeAverage_add] at h
    linarith
  linarith

end TwoPointCorrelations
end MCircuitsCircuitSemiExact

section MCircuitsCircuitErrorCutoff
namespace TwoPointCorrelations

open scoped Classical

noncomputable def exceptionalExtension {n : ℕ} (F : BooleanCube n → ℝ)
    (E : BooleanCube n → Bool) (x : BooleanCube n) : ℝ :=
  if E x then 1 else F x

noncomputable def errorCutoffPolynomial {n : ℕ} (P T : BooleanCube n → ℝ)
    (x : BooleanCube n) : ℝ := P x * (1 - T x)

lemma exceptionalExtension_boolean {n : ℕ} {F : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (E : BooleanCube n → Bool) (x : BooleanCube n) :
    exceptionalExtension F E x = 0 ∨ exceptionalExtension F E x = 1 := by
  unfold exceptionalExtension
  split_ifs
  · exact Or.inr rfl
  · exact hF x

lemma errorCutoffPolynomial_zero {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (he : ∀ x, E x = false → P x = F x)
    (x : BooleanCube n) (hx : exceptionalExtension F E x = 0) :
    errorCutoffPolynomial P T x = 0 := by
  have hE : E x = false := by
    cases h : E x <;> simp_all [exceptionalExtension]
  have hF : F x = 0 := by simpa [exceptionalExtension, hE] using hx
  simp [errorCutoffPolynomial, he x hE, hF]

lemma errorCutoffPolynomial_degree {n p q : ℕ} {P T : BooleanCube n → ℝ}
    (hP : WalshDegreeLE P p) (hT : WalshDegreeLE T q) :
    WalshDegreeLE (errorCutoffPolynomial P T) (p + q) :=
  hP.mul ((WalshDegreeLE.const 1 q).sub hT)

lemma errorCutoffPolynomial_sq_bound {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (he : ∀ x, E x = false → P x = F x) {B : ℝ} (hB : 1 ≤ B)
    (hP : ∀ x, |P x| ≤ B) (x : BooleanCube n) :
    (exceptionalExtension F E x - errorCutoffPolynomial P T x) ^ 2 ≤
      2 * (if E x then (1 : ℝ) else 0) +
        2 * B ^ 2 * ((if E x then (1 : ℝ) else 0) - T x) ^ 2 := by
  have hp : (P x) ^ 2 ≤ B ^ 2 := by
    have ha := abs_le.mp (hP x)
    nlinarith
  have hBsq : 1 ≤ B ^ 2 := by nlinarith
  cases hE : E x
  · have heq := he x hE
    rcases hF x with hf | hf
    · simp [exceptionalExtension, errorCutoffPolynomial, hE, heq, hf]
      positivity
    · simp only [exceptionalExtension, errorCutoffPolynomial, hE,
        Bool.false_eq_true, ite_false, heq, hf, one_mul, mul_zero, zero_add]
      have hh := mul_le_mul_of_nonneg_right hBsq (sq_nonneg (T x))
      nlinarith only [hh, sq_nonneg (T x)]
  · simp only [exceptionalExtension, errorCutoffPolynomial, hE, ite_true]
    have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg (1 - T x))
    nlinarith only [hh, sq_nonneg (1 + P x * (1 - T x))]

theorem errorCutoffPolynomial_mean_sq {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (he : ∀ x, E x = false → P x = F x) {B δ ε : ℝ} (hB : 1 ≤ B)
    (hP : ∀ x, |P x| ≤ B)
    (hE : cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ δ)
    (hT : cubeAverage (fun x => ((if E x then (1 : ℝ) else 0) - T x) ^ 2) ≤ ε) :
    cubeAverage (fun x =>
      (exceptionalExtension F E x - errorCutoffPolynomial P T x) ^ 2) ≤
        2 * δ + 2 * B ^ 2 * ε := by
  have hh := cubeAverage_mono (errorCutoffPolynomial_sq_bound (T := T) hF he hB hP)
  rw [cubeAverage_add, cubeAverage_mul_const, cubeAverage_mul_const] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
    (mul_le_mul_of_nonneg_left hT (by positivity)))

end TwoPointCorrelations
end MCircuitsCircuitErrorCutoff

section MCircuitsCircuitWalshExpansion
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma walsh_kernel {n : ℕ} (x y : BooleanCube n) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have heq : (∑ S : Finset (Fin n), walsh S x * walsh S y) =
      ∏ i : Fin n, (1 + booleanSign (x i) * booleanSign (y i)) := by
    simp only [walsh, ← prod_mul_distrib]
    simpa using (prod_one_add (f := fun i : Fin n =>
      booleanSign (x i) * booleanSign (y i)) univ).symm
  rw [heq]
  by_cases hxy : x = y
  · subst y
    norm_num
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      simpa only [funext_iff, not_forall] using hxy
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [booleanSign]

theorem walsh_inversion {n : ℕ} (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    (∑ S : Finset (Fin n), walshCoefficient f S * walsh S x) = f x := by
  have heq : (∑ S : Finset (Fin n), walshCoefficient f S * walsh S x) =
      cubeAverage (fun y => f y * ∑ S : Finset (Fin n), walsh S y * walsh S x) := by
    simp only [mul_sum, cubeAverage_sum]
    apply sum_congr rfl
    intro S _
    unfold walshCoefficient
    have hp : (fun y => f y * (walsh S y * walsh S x)) =
        fun y => walsh S x * (f y * walsh S y) := by funext y; ring
    rw [hp, cubeAverage_mul_const, mul_comm]
  rw [heq]
  simp only [walsh_kernel, cubeAverage, mul_ite, mul_zero]
  simp [Fintype.card_bool, eq_comm]

theorem walsh_parseval {n : ℕ} (f : BooleanCube n → ℝ) :
    cubeAverage (fun x => (f x) ^ 2) =
      ∑ S : Finset (Fin n), (walshCoefficient f S) ^ 2 := by
  have heq : (fun x => (f x) ^ 2) = fun x =>
      ∑ S : Finset (Fin n), walshCoefficient f S * (f x * walsh S x) := by
    funext x
    calc
      _ = f x * (∑ S : Finset (Fin n), walshCoefficient f S * walsh S x) := by
        rw [walsh_inversion]
        ring
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S _
        ring
  rw [heq, cubeAverage_sum]
  apply sum_congr rfl
  intro S _
  rw [cubeAverage_mul_const]
  change walshCoefficient f S * walshCoefficient f S = _
  ring

end TwoPointCorrelations
end MCircuitsCircuitWalshExpansion

section MCircuitsCircuitFourierTruncation
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def walshTruncation {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ)
    (x : BooleanCube n) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
    walshCoefficient f S * walsh S x

lemma walshTruncation_degree {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    WalshDegreeLE (walshTruncation f t) t := ⟨walshCoefficient f, fun _ => rfl⟩

lemma walshTruncation_coefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) :
    walshCoefficient (walshTruncation f t) S =
      if S.card ≤ t then walshCoefficient f S else 0 := by
  unfold walshCoefficient walshTruncation
  simp only [sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, cubeAverage_mul_const, cubeAverage_walsh_mul]
  simp [walshCoefficient]

lemma walshCoefficient_sub {n : ℕ} (f g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) :
    walshCoefficient (fun x => f x - g x) S =
      walshCoefficient f S - walshCoefficient g S := by
  unfold walshCoefficient
  simp only [sub_mul, cubeAverage_sub]

theorem walshTruncation_error {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => t < S.card),
        (walshCoefficient f S) ^ 2 := by
  rw [walsh_parseval, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [walshCoefficient_sub, walshTruncation_coefficient]
  by_cases hS : S.card ≤ t
  · simp [hS, Nat.not_lt.mpr hS]
  · simp [hS, Nat.lt_of_not_ge hS]

end TwoPointCorrelations
end MCircuitsCircuitFourierTruncation

section MCircuitsCircuitRestriction
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def restrictCube {n : ℕ} (L : Finset (Fin n))
    (y x : BooleanCube n) : BooleanCube n := fun i => if i ∈ L then x i else y i

lemma walsh_restrictCube {n : ℕ} (L S : Finset (Fin n)) (y x : BooleanCube n) :
    walsh S (restrictCube L y x) = walsh (S \ L) y * walsh (S ∩ L) x := by
  have hu : S \ L ∪ S ∩ L = S := sdiff_union_inter S L
  calc
    _ = walsh (S \ L) (restrictCube L y x) *
        walsh (S ∩ L) (restrictCube L y x) := by
      simp only [walsh, ← prod_union (disjoint_sdiff_inter S L), hu]
    _ = _ := by
      congr 1
      · apply prod_congr rfl
        intro i hi
        simp only [restrictCube, ite_eq_right (mem_sdiff.mp hi).2]
      · apply prod_congr rfl
        intro i hi
        simp only [restrictCube, ite_eq_left (mem_inter.mp hi).2]

lemma WalshDegreeLE.restrict {n t : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F t) (L : Finset (Fin n)) (y : BooleanCube n) :
    WalshDegreeLE (fun x => F (restrictCube L y x)) t := by
  obtain ⟨a, ha⟩ := hF
  have heq : (fun x => F (restrictCube L y x)) = fun x =>
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
        (a S * walsh (S \ L) y) * walsh (S ∩ L) x := by
    funext x
    rw [ha]
    apply sum_congr rfl
    intro S _
    rw [walsh_restrictCube]
    ring
  rw [heq]
  apply WalshDegreeLE.sum
  intro S hS
  apply WalshDegreeLE.smul
  apply WalshDegreeLE.of_walsh
  exact (card_le_card inter_subset_left).trans (mem_filter.mp hS).2

end TwoPointCorrelations
end MCircuitsCircuitRestriction

section MCircuitsCircuitPartialAssignment
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev PartialAssignment (n : ℕ) := Fin n → Option Bool

namespace PartialAssignment

def apply {n : ℕ} (ρ : PartialAssignment n) (x : BooleanCube n) : BooleanCube n :=
  fun i => (ρ i).getD (x i)

def Extends {n : ℕ} (ρ τ : PartialAssignment n) : Prop :=
  ∀ i b, ρ i = some b → τ i = some b

def assign {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (x : BooleanCube n) : PartialAssignment n := fun i => if i ∈ S then some (x i) else ρ i

def free {n : ℕ} (ρ : PartialAssignment n) : Finset (Fin n) :=
  univ.filter (fun i => ρ i = none)

@[simp] lemma assign_empty {n : ℕ} (ρ : PartialAssignment n) (x : BooleanCube n) :
    ρ.assign ∅ x = ρ := by funext i; simp [assign]

lemma assign_insert {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (x : BooleanCube n) (i : Fin n) :
    ρ.assign (insert i S) x = assign (Function.update ρ i (some (x i))) S x := by
  funext j
  by_cases hji : j = i <;> by_cases hj : j ∈ S <;> simp [assign, hji, hj]

lemma apply_assign_free {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (hS : S ⊆ ρ.free) (x : BooleanCube n) :
    (ρ.assign S x).apply x = ρ.apply x := by
  funext i
  by_cases hi : i ∈ S
  · have hρ : ρ i = none := (mem_filter.mp (hS hi)).2
    simp [assign, apply, hi, hρ]
  · simp [assign, apply, hi]

lemma assign_extends {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (hS : S ⊆ ρ.free) (x : BooleanCube n) : ρ.Extends (ρ.assign S x) := by
  intro i b hb
  have hi : i ∉ S := by
    intro hi
    have hn := (mem_filter.mp (hS hi)).2
    rw [hb] at hn
    cases hn
  simp [assign, hi, hb]

lemma extends_trans {n : ℕ} {ρ σ τ : PartialAssignment n}
    (hρσ : ρ.Extends σ) (hστ : σ.Extends τ) : ρ.Extends τ :=
  fun i b hb => hστ i b (hρσ i b hb)

end PartialAssignment

structure CubeTerm (n : ℕ) where
  support : Finset (Fin n)
  value : BooleanCube n

namespace CubeTerm

def eval {n : ℕ} (C : CubeTerm n) (x : BooleanCube n) : Bool :=
  decide (∀ i ∈ C.support, x i = C.value i)

def Compatible {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n) : Prop :=
  ∀ i ∈ C.support, ρ i = none ∨ ρ i = some (C.value i)

def Satisfied {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n) : Prop :=
  ∀ i ∈ C.support, ρ i = some (C.value i)

def live {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n) : Finset (Fin n) :=
  C.support.filter (fun i => ρ i = none)

lemma live_subset_free {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n) :
    C.live ρ ⊆ ρ.free := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

lemma incompatible_mono {n : ℕ} (C : CubeTerm n) {ρ τ : PartialAssignment n}
    (hρ : ¬ C.Compatible ρ) (h : ρ.Extends τ) : ¬ C.Compatible τ := by
  intro hτ
  apply hρ
  intro i hi
  cases hri : ρ i with
  | none => exact Or.inl rfl
  | some b =>
    have hti := h i b hri
    rcases hτ i hi with hn | hv
    · rw [hti] at hn
      cases hn
    · have hb : b = C.value i := Option.some.inj (hti.symm.trans hv)
      exact Or.inr (congrArg some hb)

lemma eval_apply_of_incompatible {n : ℕ} (C : CubeTerm n)
    (ρ : PartialAssignment n) (hρ : ¬ C.Compatible ρ) (x : BooleanCube n) :
    C.eval (ρ.apply x) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  apply hρ
  have he : ∀ i ∈ C.support, ρ.apply x i = C.value i := of_decide_eq_true he
  intro i hi
  cases hr : ρ i with
  | none => exact Or.inl rfl
  | some b =>
    right
    have hb := he i hi
    simpa [PartialAssignment.apply, hr] using hb

lemma satisfied_assign_live_iff {n : ℕ} (C : CubeTerm n)
    (ρ : PartialAssignment n) (hρ : C.Compatible ρ) (x : BooleanCube n) :
    C.Satisfied (ρ.assign (C.live ρ) x) ↔ C.eval (ρ.apply x) = true := by
  simp only [Satisfied, eval, decide_eq_true_eq]
  constructor
  · intro hs i hi
    by_cases hl : i ∈ C.live ρ
    · have hn := (mem_filter.mp hl).2
      have hb := hs i hi
      simpa [PartialAssignment.assign, PartialAssignment.apply, hl, hn] using hb
    · have hn : ρ i ≠ none := fun hn => hl (mem_filter.mpr ⟨hi, hn⟩)
      have hv := (hρ i hi).resolve_left hn
      simp [PartialAssignment.apply, hv]
  · intro hx i hi
    by_cases hn : ρ i = none
    · have hl : i ∈ C.live ρ := mem_filter.mpr ⟨hi, hn⟩
      have hv := hx i hi
      simpa [PartialAssignment.assign, PartialAssignment.apply, hl, hn] using hv
    · have hl : i ∉ C.live ρ := fun hl => hn (mem_filter.mp hl).2
      simp [PartialAssignment.assign, hl, (hρ i hi).resolve_left hn]

lemma satisfied_assign_value {n : ℕ} (C : CubeTerm n)
    (ρ : PartialAssignment n) (hρ : C.Compatible ρ) :
    C.Satisfied (ρ.assign (C.live ρ) C.value) := by
  rw [C.satisfied_assign_live_iff ρ hρ]
  apply decide_eq_true
  intro i hi
  rcases hρ i hi with hn | hv
  · simp [PartialAssignment.apply, hn]
  · simp [PartialAssignment.apply, hv]

end CubeTerm

end TwoPointCorrelations
end MCircuitsCircuitPartialAssignment

section MCircuitsCircuitAssignmentUpdates
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace PartialAssignment

lemma free_assign {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (x : BooleanCube n) : (ρ.assign S x).free = ρ.free \ S := by
  ext i
  simp only [free, mem_filter, mem_univ, true_and, mem_sdiff]
  by_cases hi : i ∈ S <;> simp [assign, hi]

lemma assign_comm {n : ℕ} (ρ : PartialAssignment n) (S T : Finset (Fin n))
    (hST : Disjoint S T) (x y : BooleanCube n) :
    (ρ.assign S x).assign T y = (ρ.assign T y).assign S x := by
  funext i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · exact False.elim (Finset.disjoint_left.mp hST hiS hiT)
  all_goals simp [assign, hiS, hiT]

lemma assign_injective_of_free {n : ℕ} (ρ τ : PartialAssignment n)
    (S : Finset (Fin n)) (hρ : S ⊆ ρ.free) (hτ : S ⊆ τ.free)
    (x y : BooleanCube n) (h : ρ.assign S x = τ.assign S y) : ρ = τ := by
  funext i
  by_cases hi : i ∈ S
  · exact (mem_filter.mp (hρ hi)).2.trans (mem_filter.mp (hτ hi)).2.symm
  · have he := congrFun h i
    simpa [assign, hi] using he

lemma assign_congr_on {n : ℕ} (ρ : PartialAssignment n) (S : Finset (Fin n))
    (x y : BooleanCube n) (h : ∀ i ∈ S, x i = y i) : ρ.assign S x = ρ.assign S y := by
  funext i
  by_cases hi : i ∈ S <;> simp [assign, hi, h i]

end PartialAssignment

namespace CubeTerm

lemma live_update_disjoint {n : ℕ} (C : CubeTerm n) (ρ : PartialAssignment n)
    (x : BooleanCube n) : Disjoint C.support (ρ.assign (C.live ρ) x).free := by
  apply Finset.disjoint_left.mpr
  intro i hi hf
  rw [PartialAssignment.free_assign] at hf
  have hn := (mem_filter.mp (mem_sdiff.mp hf).1).2
  exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hi, hn⟩)

lemma compatible_assign_disjoint {n : ℕ} (C : CubeTerm n)
    (ρ : PartialAssignment n) (S : Finset (Fin n)) (hS : Disjoint C.support S)
    (x : BooleanCube n) (hC : C.Compatible ρ) : C.Compatible (ρ.assign S x) := by
  intro i hi
  have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hS hi hs
  simpa [PartialAssignment.assign, hn] using hC i hi

lemma satisfied_mono {n : ℕ} (C : CubeTerm n) {ρ τ : PartialAssignment n}
    (hC : C.Satisfied ρ) (h : ρ.Extends τ) : C.Satisfied τ :=
  fun i hi => h i (C.value i) (hC i hi)

end CubeTerm

end TwoPointCorrelations
end MCircuitsCircuitAssignmentUpdates

section MCircuitsCircuitQueryWalk
namespace TwoPointCorrelations

open Finset
open scoped Classical

structure DNFQueryBlock (n : ℕ) where
  term : CubeTerm n
  queried : Finset (Fin n)
  answer : BooleanCube n

namespace DNFQueryBlock

def support {n : ℕ} : List (DNFQueryBlock n) → Finset (Fin n)
  | [] => ∅
  | b :: bs => b.queried ∪ support bs

def length {n : ℕ} : List (DNFQueryBlock n) → ℕ
  | [] => 0
  | b :: bs => b.queried.card + length bs

def image {n : ℕ} : PartialAssignment n → List (DNFQueryBlock n) → PartialAssignment n
  | ρ, [] => ρ
  | ρ, b :: bs => image (ρ.assign b.queried b.term.value) bs

end DNFQueryBlock

inductive CanonicalDNFWalk {n : ℕ} :
    List (CubeTerm n) → PartialAssignment n → List (DNFQueryBlock n) → Prop
  | nil (F ρ) : CanonicalDNFWalk F ρ []
  | skip {C F ρ bs} (hC : ¬ C.Compatible ρ) (h : CanonicalDNFWalk F ρ bs) :
      CanonicalDNFWalk (C :: F) ρ bs
  | step {C F ρ bs} (x : BooleanCube n) (hC : C.Compatible ρ)
      (hne : (C.live ρ).Nonempty) (h : CanonicalDNFWalk F (ρ.assign (C.live ρ) x) bs) :
      CanonicalDNFWalk (C :: F) ρ (⟨C, C.live ρ, x⟩ :: bs)

namespace CanonicalDNFWalk

lemma support_subset_free {n : ℕ} {F : List (CubeTerm n)} {ρ : PartialAssignment n}
    {bs : List (DNFQueryBlock n)} (h : CanonicalDNFWalk F ρ bs) :
    DNFQueryBlock.support bs ⊆ ρ.free := by
  induction h with
  | nil => simp [DNFQueryBlock.support]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ _ _ ih =>
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact C.live_subset_free ρ hi
    · have hh := ih hi
      rw [PartialAssignment.free_assign] at hh
      exact (mem_sdiff.mp hh).1

lemma head_disjoint_tail {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : PartialAssignment n} {bs : List (DNFQueryBlock n)} (x : BooleanCube n)
    (h : CanonicalDNFWalk F (ρ.assign (C.live ρ) x) bs) :
    Disjoint (C.live ρ) (DNFQueryBlock.support bs) := by
  apply Finset.disjoint_left.mpr
  intro i hi htail
  have hh := h.support_subset_free htail
  rw [PartialAssignment.free_assign] at hh
  exact (mem_sdiff.mp hh).2 hi

lemma length_eq_card_support {n : ℕ} {F : List (CubeTerm n)}
    {ρ : PartialAssignment n} {bs : List (DNFQueryBlock n)}
    (h : CanonicalDNFWalk F ρ bs) :
    DNFQueryBlock.length bs = (DNFQueryBlock.support bs).card := by
  induction h with
  | nil => simp [DNFQueryBlock.length, DNFQueryBlock.support]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ _ h ih =>
    simp only [DNFQueryBlock.length, DNFQueryBlock.support]
    rw [card_union_of_disjoint (head_disjoint_tail x h), ih]

lemma length_le_dimension {n : ℕ} {F : List (CubeTerm n)}
    {ρ : PartialAssignment n} {bs : List (DNFQueryBlock n)}
    (h : CanonicalDNFWalk F ρ bs) : DNFQueryBlock.length bs ≤ n := by
  rw [h.length_eq_card_support]
  exact (card_le_card (subset_univ _)).trans_eq (by simp)

end CanonicalDNFWalk

end TwoPointCorrelations
end MCircuitsCircuitQueryWalk

section MCircuitsCircuitBlockCode
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def CubeTerm.slot {n : ℕ} (C : CubeTerm n) (i : Fin n) : ℕ :=
  if hi : i ∈ C.support then (C.support.equivFin ⟨i, hi⟩).val
  else C.support.card

lemma CubeTerm.slot_le {n : ℕ} (C : CubeTerm n) (i : Fin n) :
    C.slot i ≤ C.support.card := by
  unfold slot
  split_ifs with hi
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact le_rfl

lemma CubeTerm.slot_injective {n : ℕ} (C : CubeTerm n) {i j : Fin n}
    (hi : i ∈ C.support) (hj : j ∈ C.support) (h : C.slot i = C.slot j) : i = j := by
  have he : C.support.equivFin ⟨i, hi⟩ = C.support.equivFin ⟨j, hj⟩ := by
    apply Fin.ext
    simpa only [slot, dite_eq_left hi, dite_eq_left hj] using h
  exact congrArg Subtype.val (C.support.equivFin.injective he)

namespace DNFQueryBlock

noncomputable def literalCode {n : ℕ} (b : DNFQueryBlock n) : List (ℕ × Bool) :=
  (b.queried.sort (· ≤ ·)).map (fun i => (b.term.slot i, b.answer i))

noncomputable def code {n : ℕ} (b : DNFQueryBlock n) : List (Option (ℕ × Bool)) :=
  b.literalCode.map some ++ [none]

noncomputable def codes {n : ℕ} (bs : List (DNFQueryBlock n)) : List (Option (ℕ × Bool)) :=
  bs.flatMap code

lemma code_length {n : ℕ} (b : DNFQueryBlock n) : b.code.length = b.queried.card + 1 := by
  simp [code, literalCode, Finset.length_sort]

lemma literalCode_injective {n : ℕ} (C : CubeTerm n) (S T : Finset (Fin n))
    (hS : S ⊆ C.support) (hT : T ⊆ C.support) (x y : BooleanCube n)
    (h : literalCode ⟨C, S, x⟩ = literalCode ⟨C, T, y⟩) :
    S = T ∧ ∀ i ∈ S, x i = y i := by
  have hmem (i : Fin n) (hi : i ∈ S) : i ∈ T ∧ x i = y i := by
    have hc : (C.slot i, x i) ∈ literalCode ⟨C, S, x⟩ := by
      apply List.mem_map.mpr
      exact ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
    rw [h] at hc
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hc
    have hjT : j ∈ T := (Finset.mem_sort _).mp hj
    have hji : j = i := C.slot_injective (hT hjT) (hS hi) (congrArg Prod.fst he)
    subst j
    exact ⟨hjT, (congrArg Prod.snd he).symm⟩
  refine ⟨?_, fun i hi => (hmem i hi).2⟩
  apply Finset.Subset.antisymm (fun i hi => (hmem i hi).1)
  intro i hi
  have hc : (C.slot i, y i) ∈ literalCode ⟨C, T, y⟩ := by
    apply List.mem_map.mpr
    exact ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
  rw [← h] at hc
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hc
  have hjS : j ∈ S := (Finset.mem_sort _).mp hj
  have hji : j = i := C.slot_injective (hS hjS) (hT hi) (congrArg Prod.fst he)
  exact hji ▸ hjS

end DNFQueryBlock

lemma separated_option_lists_injective {α : Type*} (xs ys : List α)
    (u v : List (Option α))
    (h : xs.map some ++ none :: u = ys.map some ++ none :: v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hp := List.cons.inj h
      have hxy : x = y := Option.some.inj hp.1
      obtain ⟨hxs, huv⟩ := ih ys hp.2
      exact ⟨by rw [hxy, hxs], huv⟩

end TwoPointCorrelations
end MCircuitsCircuitBlockCode

section MCircuitsCircuitFiniteCodes
namespace TwoPointCorrelations

open Finset
open scoped Classical

abbrev BoundedRestrictionCode (w k : ℕ) :=
  Σ l : Fin (k + 1), Fin l.val → Option (Fin (w + 1) × Bool)

def readRestrictionCode {w k : ℕ} (c : BoundedRestrictionCode w k) :
    List (Option (ℕ × Bool)) :=
  List.ofFn (fun i => (c.2 i).map (fun z => (z.1.val, z.2)))

noncomputable def packRestrictionSymbol (w : ℕ) (z : Option (ℕ × Bool))
    (hz : ∀ a b, z = some (a, b) → a ≤ w) : Option (Fin (w + 1) × Bool) :=
  match z with
  | none => none
  | some (a, b) => some (⟨a, Nat.lt_succ_of_le (hz a b rfl)⟩, b)

lemma read_packRestrictionSymbol (w : ℕ) (z : Option (ℕ × Bool))
    (hz : ∀ a b, z = some (a, b) → a ≤ w) :
    (packRestrictionSymbol w z hz).map (fun v => (v.1.val, v.2)) = z := by
  cases z with
  | none => rfl
  | some z => cases z; rfl

noncomputable def packRestrictionCode (w k : ℕ) (l : List (Option (ℕ × Bool)))
    (hl : l.length ≤ k)
    (hw : ∀ z ∈ l, ∀ a b, z = some (a, b) → a ≤ w) : BoundedRestrictionCode w k :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => packRestrictionSymbol w (l.get i)
    (hw (l.get i) (List.get_mem l i))⟩

lemma read_packRestrictionCode (w k : ℕ) (l : List (Option (ℕ × Bool)))
    (hl : l.length ≤ k)
    (hw : ∀ z ∈ l, ∀ a b, z = some (a, b) → a ≤ w) :
    readRestrictionCode (packRestrictionCode w k l hl hw) = l := by
  unfold readRestrictionCode packRestrictionCode
  simp only [read_packRestrictionSymbol]
  exact List.ofFn_get l

lemma boundedRestrictionCode_card (w k : ℕ) :
    Fintype.card (BoundedRestrictionCode w k) ≤ (k + 1) * (2 * w + 3) ^ k := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ l : Fin (k + 1), (2 * w + 3) ^ l.val := by
      apply sum_congr rfl
      intro l _
      simp [Nat.add_mul, Nat.mul_comm, Nat.add_assoc]
    _ ≤ ∑ _l : Fin (k + 1), (2 * w + 3) ^ k := by
      apply sum_le_sum
      intro l _
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ l.isLt)
    _ = _ := by simp

lemma two_mul_add_one_le_three_pow (h : ℕ) : 2 * h + 1 ≤ 3 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hp : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by omega)
    rw [pow_succ]
    omega

lemma boundedRestrictionCode_card_queries (w h : ℕ) :
    Fintype.card (BoundedRestrictionCode w (2 * h)) ≤
      (3 * (2 * w + 3) ^ 2) ^ h := by
  apply (boundedRestrictionCode_card w (2 * h)).trans
  calc
    (2 * h + 1) * (2 * w + 3) ^ (2 * h) ≤ 3 ^ h * (2 * w + 3) ^ (2 * h) :=
      Nat.mul_le_mul_right _ (two_mul_add_one_le_three_pow h)
    _ = _ := by rw [mul_pow, ← pow_mul]

end TwoPointCorrelations
end MCircuitsCircuitFiniteCodes

end DyadicChowlaOai007
