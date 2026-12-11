import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai04: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsFiniteAverages
namespace TwoPointCorrelations

open Finset

noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

@[simp] lemma uniformAverage_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by simp [uniformAverage]

lemma uniformAverage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [e.sum_comp, Fintype.card_congr e]

lemma uniformAverage_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

lemma uniformAverage_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    uniformAverage (fun x : ∀ i, β i => f (fun i : S => x i)) = uniformAverage f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = uniformAverage (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      uniformAverage_equiv e (fun x => f x.1)
    _ = uniformAverage f := by
      rw [uniformAverage_prod (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [uniformAverage_const]

lemma abs_uniformAverage_le_one {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |uniformAverage f| ≤ 1 := by
  unfold uniformAverage
  rw [abs_div, show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    |∑ x, f x| / (Fintype.card α : ℝ) ≤
        (∑ x, |f x|) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _x : α, (1 : ℝ)) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x)) (Nat.cast_nonneg _)
    _ ≤ 1 := by simp [div_self_le_one]

lemma crtJointProbability_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtJointProbability s hcop A N r * F r) =
      uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [crtJointProbability_eq_count, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm

lemma crtUniform_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtUniform s r * F r) = uniformAverage F := by
  unfold crtUniform uniformAverage
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring

theorem crt_observable_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      uniformAverage F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := finite_observable_difference (crtJointProbability s hcop A N) (crtUniform s) F hF
  rw [crtJointProbability_expectation, crtUniform_expectation] at h
  calc
    _ ≤ 2 * finiteTotalVariation (crtJointProbability s hcop A N) (crtUniform s) := h
    _ = 2 * residueTotalVariation A N := by rw [crtJointProbability_totalVariation]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (residueTotalVariation_le A N hN) (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsFiniteAverages

section MCircuitsBitMarginals
namespace TwoPointCorrelations

open Finset

def coordinatePairEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def jointJitterPermutation {ι : Type*} (s : ι → ℕ) (Q : ℕ) :
    ((∀ i, Fin (s i)) × (ι → Fin Q)) ≃ ((ι → Fin Q) × (∀ i, Fin (s i))) :=
  (coordinatePairEquiv (fun i => Fin (s i)) (fun _ => Fin Q)).symm.trans
    ((Equiv.piCongrRight (fun i => jitterPermutation (s i) Q)).trans
      (coordinatePairEquiv (fun _ => Fin Q) (fun i => Fin (s i))))

def jointJitterCode {ι : Type*} {s : ι → ℕ} {Q : ℕ}
    (r : ∀ i, Fin (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  fun i => jitterCode (r i) (j i)

lemma jointJitterCode_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (Q : ℕ) (F : (ι → Fin Q) → ℝ) :
    (∑ r : ∀ i, Fin (s i), ∑ j : ι → Fin Q, F (jointJitterCode r j)) =
      (∏ i, s i : ℕ) * ∑ k : ι → Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : (∀ i, Fin (s i)) × (ι → Fin Q),
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1) (jointJitterPermutation s Q x)) = _
  rw [(jointJitterPermutation s Q).sum_comp
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]

lemma jointJitterCode_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    (∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
      finiteRandomKernel (@jointJitterCode ι s Q) r k) =
        1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hJ : (Fintype.card (ι → Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : ((∏ i, s i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, s i)
  unfold finiteRandomKernel
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [jointJitterCode_sum s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

noncomputable def crtJitterCode {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ}
    (r : ∀ i, ZMod (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  jointJitterCode (fun i => (ZMod.finEquiv (s i)).symm (r i)) j

lemma crtJitterCode_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    kernelTransport (finiteRandomKernel (@crtJitterCode ι s _ Q)) (crtUniform s) k =
      1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let e : (∀ i, Fin (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight (fun i => (ZMod.finEquiv (s i)).toEquiv)
  calc
    _ = ∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
        finiteRandomKernel (@jointJitterCode ι s Q) r k := by
      unfold kernelTransport crtUniform
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      unfold finiteRandomKernel crtJitterCode
      simp [e]
    _ = _ := jointJitterCode_uniform s hQ k

theorem crtJitterCode_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N) {Q : ℕ} (hQ : 0 < Q) :
    finiteTotalVariation
      (kernelTransport (finiteRandomKernel (@crtJitterCode ι s _ Q))
        (crtJointProbability s hcop A N))
      (fun _ => 1 / (Fintype.card (ι → Fin Q) : ℝ)) ≤
        (∏ i, s i : ℕ) / (2 * (N : ℝ)) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have h := crt_random_projection_totalVariation s hcop A N hN (@crtJitterCode ι s _ Q)
  have heq : kernelTransport (finiteRandomKernel (@crtJitterCode ι s _ Q)) (crtUniform s) =
      (fun _ => 1 / (Fintype.card (ι → Fin Q) : ℝ)) :=
    funext (crtJitterCode_uniform s hQ)
  rw [heq] at h
  exact h

noncomputable def jointBitEquiv (ι : Type*) (B : ℕ) :
    (ι → Fin (2 ^ B)) ≃ (ι → BooleanCube B) :=
  Equiv.piCongrRight (fun _ => binaryCellEquiv B)

noncomputable def crtJitterBits {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (r : ∀ i, ZMod (s i)) (j : ι → Fin (2 ^ B)) : ι → BooleanCube B :=
  jointBitEquiv ι B (crtJitterCode s r j)

lemma crtJitterBits_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ) (x : ι → BooleanCube B) :
    kernelTransport (finiteRandomKernel (crtJitterBits s B)) (crtUniform s) x =
      1 / (Fintype.card (ι → BooleanCube B) : ℝ) := by
  have heq (r : ∀ i, ZMod (s i)) :
      finiteRandomKernel (crtJitterBits s B) r x =
        finiteRandomKernel (@crtJitterCode ι s _ (2 ^ B)) r ((jointBitEquiv ι B).symm x) := by
    unfold finiteRandomKernel
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have heq : crtJitterBits s B r j = x ↔
        crtJitterCode s r j = (jointBitEquiv ι B).symm x := by
      change jointBitEquiv ι B (crtJitterCode s r j) = x ↔ _
      exact (jointBitEquiv ι B).eq_symm_apply.symm
    simp only [heq]
  unfold kernelTransport
  simp_rw [heq]
  change kernelTransport (finiteRandomKernel (@crtJitterCode ι s _ (2 ^ B)))
    (crtUniform s) ((jointBitEquiv ι B).symm x) = _
  rw [crtJitterCode_uniform s (by positivity)]
  rw [Fintype.card_congr (jointBitEquiv ι B)]

theorem crtJitterBits_totalVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N) (B : ℕ) :
    finiteTotalVariation
      (kernelTransport (finiteRandomKernel (crtJitterBits s B)) (crtJointProbability s hcop A N))
      (fun _ => 1 / (Fintype.card (ι → BooleanCube B) : ℝ)) ≤
        (∏ i, s i : ℕ) / (2 * (N : ℝ)) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := crt_random_projection_totalVariation s hcop A N hN (crtJitterBits s B)
  have heq : kernelTransport (finiteRandomKernel (crtJitterBits s B)) (crtUniform s) =
      (fun _ => 1 / (Fintype.card (ι → BooleanCube B) : ℝ)) :=
    funext (crtJitterBits_uniform s B)
  rw [heq] at h
  exact h

end TwoPointCorrelations
end MCircuitsBitMarginals

section MBoundsAffineResidueAverage
namespace TwoPointCorrelations

open scoped Classical

lemma uniformAverage_residue_affine {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a l : ℕ) (hl : ∀ i, l.Coprime (s i)) (F : (∀ i, ZMod (s i)) → ℝ) :
    uniformAverage (fun z : ∀ i, ZMod (s i) =>
      F (fun i => (a : ZMod (s i)) + (l : ZMod (s i)) * z i)) =
      uniformAverage F := by
  let e : (∀ i, ZMod (s i)) ≃ (∀ i, ZMod (s i)) := Equiv.piCongrRight fun i =>
    (Units.mulLeft (ZMod.unitOfCoprime l (hl i))).trans (Equiv.addLeft (a : ZMod (s i)))
  have he (z : ∀ i, ZMod (s i)) : e z =
      fun i => (a : ZMod (s i)) + (l : ZMod (s i)) * z i := by
    funext i
    change (a : ZMod (s i)) + (ZMod.unitOfCoprime l (hl i) : ZMod (s i)) * z i = _
    rw [ZMod.coe_unitOfCoprime]
  simpa only [he] using uniformAverage_equiv e F

end TwoPointCorrelations
end MBoundsAffineResidueAverage

section MBoundsFourierMass
namespace TwoPointCorrelations

open Finset

lemma card_lowWalshSets_le {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (lowWalshSets n t).card ≤ (t + 1) * n ^ t := by
  have hsub : lowWalshSets n t ⊆ (Finset.range (t + 1)).biUnion
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro S hS
    have ht := (Finset.mem_filter.mp hS).2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  calc
    (lowWalshSets n t).card ≤ ((Finset.range (t + 1)).biUnion
        (fun k => (Finset.univ : Finset (Fin n)).powersetCard k)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (t + 1), ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (t + 1), n.choose k := by simp
    _ ≤ ∑ _k ∈ Finset.range (t + 1), n ^ t := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn (by
        have := Finset.mem_range.mp hk
        omega))
    _ = (t + 1) * n ^ t := by simp

lemma lowWalshMass_le_of_coefficients {n : ℕ} (hn : 0 < n)
    (f : BooleanCube n → ℝ) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ S ∈ lowWalshSets n t, |walshCoefficient f S| ≤ δ) :
    lowWalshMass f t ≤ δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t := by
  unfold lowWalshMass
  calc
    (∑ S ∈ lowWalshSets n t, |walshCoefficient f S|) ≤ ∑ _S ∈ lowWalshSets n t, δ :=
      Finset.sum_le_sum hf
    _ = δ * ((lowWalshSets n t).card : ℝ) := by simp [mul_comm]
    _ ≤ δ * (((t + 1) * n ^ t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_lowWalshSets_le hn t) hδ
    _ = _ := by push_cast; ring

theorem BravermanDepth22Input.coefficient_comparison (hBraverman : BravermanDepth22Input) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ δ →
          (∀ S ∈ lowWalshSets n t, |walshCoefficient f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.fourier_comparison
  refine ⟨K, C, hK, hC, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := lowWalshMass_le_of_coefficients hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)

end TwoPointCorrelations
end MBoundsFourierMass

section MBoundsInitialAverage
namespace TwoPointCorrelations

open Finset

lemma uniformAverage_initial_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (l N : ℕ) (hl : 0 < l) (hN : 0 < N) :
    uniformAverage (fun t : Fin N => f t.val) ≤
      (l : ℝ) * uniformAverage (fun t : Fin (l * N) => f t.val) := by
  have hNl : N ≤ l * N := by nlinarith
  have hs : (∑ t ∈ range N, f t) ≤ ∑ t ∈ range (l * N), f t :=
    sum_le_sum_of_subset_of_nonneg (range_mono hNl) (fun t _ _ => hf t)
  have hlr : (l : ℝ) ≠ 0 := by positivity
  have hNr : (N : ℝ) ≠ 0 := by positivity
  simp only [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range f,
    Nat.cast_mul]
  calc
    _ ≤ (∑ t ∈ range (l * N), f t) / N :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)
    _ = _ := by field_simp

end TwoPointCorrelations
end MBoundsInitialAverage

section MBoundsMatrixClosedWords
namespace TwoPointCorrelations

open Finset

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V]

def matrixPathWeight (A : Matrix V V ℝ) : {k : ℕ} → V → (Fin k → V) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, v => A x (v 0) * matrixPathWeight A (v 0) (Fin.tail v)

def matrixPathEnd : {k : ℕ} → V → (Fin k → V) → V
  | 0, x, _ => x
  | _k + 1, _, v => matrixPathEnd (v 0) (Fin.tail v)

def matrixPathTerm (A : Matrix V V ℝ) {k : ℕ} (x y : V) (v : Fin k → V) : ℝ :=
  if matrixPathEnd x v = y then matrixPathWeight A x v else 0

def matrixPathVertices {k : ℕ} (x : V) (v : Fin k → V) : List V := x :: List.ofFn v

omit [Fintype V] [DecidableEq V] in
lemma matrixPathEnd_eq_last {k : ℕ} (x : V) (v : Fin (k + 1) → V) :
    matrixPathEnd x v = v (Fin.last k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      change matrixPathEnd (v 0) (Fin.tail v) = _
      rw [ih]
      rfl

omit [Fintype V] in
lemma matrixPathTerm_ne_zero (A : Matrix V V ℝ) {k : ℕ} (x y : V) (v : Fin k → V)
    (h : matrixPathTerm A x y v ≠ 0) :
    matrixPathEnd x v = y ∧ matrixPathWeight A x v ≠ 0 := by
  unfold matrixPathTerm at h
  split_ifs at h with he
  · exact ⟨he, h⟩
  · contradiction

omit [Fintype V] [DecidableEq V] in
lemma matrixPathWeight_chain (A : Matrix V V ℝ) (R : V → V → Prop)
    (hA : ∀ x y, A x y ≠ 0 → R x y) {k : ℕ} (x : V) (v : Fin k → V)
    (h : matrixPathWeight A x v ≠ 0) : (matrixPathVertices x v).IsChain R := by
  induction k generalizing x with
  | zero => simp [matrixPathVertices]
  | succ k ih =>
      have hp : A x (v 0) ≠ 0 ∧ matrixPathWeight A (v 0) (Fin.tail v) ≠ 0 :=
        mul_ne_zero_iff.mp h
      have ht := ih (v 0) (Fin.tail v) hp.2
      change (x :: List.ofFn v).IsChain R
      rw [List.ofFn_succ]
      exact ht.cons_cons (hA x (v 0) hp.1)

omit [DecidableEq V] in
lemma sum_fin_cons {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    ∑ v, f v = ∑ a, ∑ v : Fin k → V, f (Fin.cons a v) := by
  have he := (Fin.consEquiv (fun _ : Fin (k + 1) => V)).sum_comp f
  change (∑ p : V × (Fin k → V), f (Fin.cons p.1 p.2)) = ∑ v, f v at he
  simpa only [Fintype.sum_prod_type] using he.symm

omit [Fintype V] in
lemma matrixPathTerm_cons (A : Matrix V V ℝ) {k : ℕ} (x y a : V) (v : Fin k → V) :
    matrixPathTerm A x y (Fin.cons a v) = A x a * matrixPathTerm A a y v := by
  simp only [matrixPathTerm, matrixPathEnd, matrixPathWeight, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp

theorem matrix_pow_path_sum (A : Matrix V V ℝ) (k : ℕ) (x y : V) :
    (A ^ k) x y = ∑ v : Fin k → V, matrixPathTerm A x y v := by
  induction k generalizing x with
  | zero =>
      simp [matrixPathTerm, matrixPathEnd, matrixPathWeight, Matrix.one_apply]
      split_ifs <;> simp_all
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply, sum_fin_cons]
      simp_rw [ih, mul_sum, matrixPathTerm_cons]

def matrixFrobeniusSq (A : Matrix V V ℝ) : ℝ := ∑ x, ∑ y, (A x y) ^ 2

omit [DecidableEq V] in
lemma matrixFrobeniusSq_nonneg (A : Matrix V V ℝ) : 0 ≤ matrixFrobeniusSq A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem matrix_power_closed_words (A : Matrix V V ℝ) (k : ℕ) :
    matrixFrobeniusSq (A ^ k) =
      ∑ x, ∑ y, ∑ u : Fin k → V, ∑ v : Fin k → V,
        matrixPathTerm A x y u * matrixPathTerm A x y v := by
  unfold matrixFrobeniusSq
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [matrix_pow_path_sum, pow_two, sum_mul]
  simp_rw [mul_sum]

theorem average_matrix_power_le_closed_words {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℝ) (k : ℕ) :
    μ.average (fun ω => matrixFrobeniusSq (A ω ^ k)) ≤
      ∑ x, ∑ y, ∑ u : Fin k → V, ∑ v : Fin k → V,
        |μ.average (fun ω => matrixPathTerm (A ω) x y u * matrixPathTerm (A ω) x y v)| := by
  have he : μ.average (fun ω => matrixFrobeniusSq (A ω ^ k)) =
      ∑ x, ∑ y, ∑ u : Fin k → V, ∑ v : Fin k → V,
        μ.average (fun ω => matrixPathTerm (A ω) x y u * matrixPathTerm (A ω) x y v) := by
    simp only [FiniteLaw.average, matrix_power_closed_words]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
  rw [he]
  exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ =>
    sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => le_abs_self _))))

end Paths

section Nonbacktracking

variable {D V : Type*} [DecidableEq D]

def blockNonbacktrackingMatrix (A : D → Matrix V V ℝ) : Matrix (D × V) (D × V) ℝ :=
  fun x y => if x.1 ≠ y.1 then A y.1 x.2 y.2 else 0

lemma blockNonbacktrackingMatrix_ne_zero (A : D → Matrix V V ℝ) (x y : D × V)
    (h : blockNonbacktrackingMatrix A x y ≠ 0) :
    x.1 ≠ y.1 ∧ A y.1 x.2 y.2 ≠ 0 := by
  unfold blockNonbacktrackingMatrix at h
  split_ifs at h with hne
  · exact ⟨hne, h⟩
  · contradiction

variable [DecidableEq V]

lemma block_path_copy_chain (A : D → Matrix V V ℝ) {k : ℕ}
    (x y : D × V) (v : Fin k → D × V)
    (hv : matrixPathTerm (blockNonbacktrackingMatrix A) x y v ≠ 0) :
    ((List.ofFn v).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  have hc := matrixPathWeight_chain (blockNonbacktrackingMatrix A)
    (fun a b => a.1 ≠ b.1)
    (fun a b hab => (blockNonbacktrackingMatrix_ne_zero A a b hab).1)
    x v (matrixPathTerm_ne_zero _ x y v hv).2
  exact (List.isChain_map Prod.fst).mpr hc.tail

theorem closed_copy_halves_chain (A : D → Matrix V V ℝ) {k : ℕ}
    (x y : D × V) (u v : Fin k → D × V)
    (hu : matrixPathTerm (blockNonbacktrackingMatrix A) x y u ≠ 0)
    (hv : matrixPathTerm (blockNonbacktrackingMatrix A) x y v ≠ 0) :
    ((List.ofFn u).map Prod.fst).IsChain (fun a b => a ≠ b) ∧
      (((List.ofFn v).map Prod.fst).reverse).IsChain (fun a b => a ≠ b) := by
  refine ⟨block_path_copy_chain A x y u hu, ?_⟩
  exact List.isChain_reverse.mpr ((block_path_copy_chain A x y v hv).imp
    (fun _ _ hne => hne.symm))

end Nonbacktracking

end TwoPointCorrelations
end MBoundsMatrixClosedWords

section MBoundsNonnegativeProgressionAverage
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma uniformAverage_progression_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (a l N : ℕ) (hl : 0 < l) :
    uniformAverage (fun x : Fin N => f (a + l * x.val)) ≤
      (l : ℝ) * uniformAverage (fun y : Fin (l * N) => f (a + y.val)) := by
  by_cases hN : N = 0
  · subst N
    simp [uniformAverage]
  let g : Fin N → Fin (l * N) := fun x => ⟨l * x.val, Nat.mul_lt_mul_of_pos_left x.isLt hl⟩
  have hg : Function.Injective g := by
    intro x y he
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hl (congrArg Fin.val he)
  have hsum : (∑ x : Fin N, f (a + l * x.val)) ≤
      ∑ y : Fin (l * N), f (a + y.val) := by
    calc
      _ = ∑ y ∈ univ.image g, f (a + y.val) := by
        rw [sum_image]
        exact fun x _ y _ hxy => hg hxy
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf _)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  simp only [uniformAverage, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ (∑ y : Fin (l * N), f (a + y.val)) / N := div_le_div_of_nonneg_right hsum hNr.le
    _ = _ := by field_simp

end TwoPointCorrelations
end MBoundsNonnegativeProgressionAverage

section MBoundsProgressionPartition
namespace TwoPointCorrelations

open Finset

lemma uniformAverage_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformAverage (fun x => uniformAverage (f x)) =
      uniformAverage (fun y => uniformAverage (fun x => f x y)) := by
  rw [← uniformAverage_prod, ← uniformAverage_prod]
  exact uniformAverage_equiv (Equiv.prodComm α β) (fun x => f x.2 x.1)

lemma uniformAverage_progression_partition (f : ℕ → ℝ) (l N : ℕ) :
    uniformAverage (fun y : Fin (l * N) => f y.val) =
      uniformAverage (fun b : Fin l => uniformAverage (fun x : Fin N => f (b.val + l * x.val))) := by
  let e : Fin N × Fin l ≃ Fin (l * N) := finProdFinEquiv.trans (finCongr (Nat.mul_comm N l))
  calc
    _ = uniformAverage (fun x : Fin N × Fin l => f (x.2.val + l * x.1.val)) := by
      exact (uniformAverage_equiv e (fun y : Fin (l * N) => f y.val)).symm
    _ = uniformAverage (fun x : Fin N => uniformAverage (fun b : Fin l => f (b.val + l * x.val))) :=
      uniformAverage_prod (fun (x : Fin N) (b : Fin l) => f (b.val + l * x.val))
    _ = _ := uniformAverage_swap _

lemma uniformAverage_le_of_progressions (f : ℕ → ℝ) (l N : ℕ) (hl : 0 < l)
    (C : ℝ) (hf : ∀ b : Fin l, uniformAverage (fun x : Fin N => f (b.val + l * x.val)) ≤ C) :
    uniformAverage (fun y : Fin (l * N) => f y.val) ≤ C := by
  rw [uniformAverage_progression_partition]
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  calc
    _ ≤ uniformAverage (fun _ : Fin l => C) := by
      unfold uniformAverage
      exact div_le_div_of_nonneg_right (sum_le_sum (fun b _ => hf b)) (Nat.cast_nonneg _)
    _ = _ := uniformAverage_const _

end TwoPointCorrelations
end MBoundsProgressionPartition

section MBoundsResidueBox
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma finiteTotalVariation_product {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ ν₁ : FiniteLaw α) (μ₂ ν₂ : FiniteLaw β) :
    finiteTotalVariation (μ₁.product μ₂).weight (ν₁.product ν₂).weight ≤
      finiteTotalVariation μ₁.weight ν₁.weight + finiteTotalVariation μ₂.weight ν₂.weight := by
  have hpoint (x : α) (y : β) :
      |μ₁.weight x * μ₂.weight y - ν₁.weight x * ν₂.weight y| ≤
        |μ₁.weight x - ν₁.weight x| * μ₂.weight y +
          ν₁.weight x * |μ₂.weight y - ν₂.weight y| := by
    calc
      _ = |(μ₁.weight x - ν₁.weight x) * μ₂.weight y +
          ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := by congr 1; ring
      _ ≤ |(μ₁.weight x - ν₁.weight x) * μ₂.weight y| +
          |ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (μ₂.nonneg y),
        abs_of_nonneg (ν₁.nonneg x)]
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset α)) =>
    sum_le_sum (fun y (_ : y ∈ (univ : Finset β)) => hpoint x y))
  have heq : (∑ x : α, ∑ y : β,
      (|μ₁.weight x - ν₁.weight x| * μ₂.weight y +
        ν₁.weight x * |μ₂.weight y - ν₂.weight y|)) =
      (∑ x, |μ₁.weight x - ν₁.weight x|) +
        ∑ y, |μ₂.weight y - ν₂.weight y| := by
    simp only [sum_add_distrib, ← mul_sum, μ₂.total, mul_one]
    rw [← sum_mul, ν₁.total, one_mul]
  rw [heq] at hsum
  unfold finiteTotalVariation
  simp only [FiniteLaw.product, Fintype.sum_prod_type]
  exact (div_le_div_of_nonneg_right hsum (by norm_num)).trans_eq (add_div _ _ 2)

noncomputable def uniformZModLaw (D : ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _ := 1 / D
  nonneg _ := by positivity
  total := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne D]

noncomputable def intervalResidueLaw {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) : FiniteLaw (ZMod D) where
  weight := residueProbability A N
  nonneg _ := by unfold residueProbability; positivity
  total := residueProbability_sum A N hN

lemma intervalResidueLaw_totalVariation {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    finiteTotalVariation (intervalResidueLaw A N hN).weight (uniformZModLaw D).weight ≤
      (D : ℝ) / (2 * N) :=
  residueTotalVariation_le A N hN

lemma intervalResidueLaw_average {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (intervalResidueLaw A N hN).average f =
      (∑ j ∈ range N, f (A + (j : ZMod D))) / N := by
  unfold FiniteLaw.average intervalResidueLaw residueProbability residueCount
  simp only [div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul]
  simp

noncomputable def residueCubeLaw {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (intervalResidueLaw A.1 N hN).product
    ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))

noncomputable def uniformResidueCubeLaw (D : ℕ) [NeZero D] :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))

theorem residueCube_totalVariation {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    finiteTotalVariation (residueCubeLaw A N hN).weight (uniformResidueCubeLaw D).weight ≤
      3 * D / (2 * (N : ℝ)) := by
  have h₁ := intervalResidueLaw_totalVariation A.1 N hN
  have h₂ := intervalResidueLaw_totalVariation A.2.1 N hN
  have h₃ := intervalResidueLaw_totalVariation A.2.2 N hN
  have h₂₃ := finiteTotalVariation_product
    (intervalResidueLaw A.2.1 N hN) (uniformZModLaw D)
    (intervalResidueLaw A.2.2 N hN) (uniformZModLaw D)
  have h₁₂₃ := finiteTotalVariation_product
    (intervalResidueLaw A.1 N hN) (uniformZModLaw D)
    ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))
    ((uniformZModLaw D).product (uniformZModLaw D))
  change finiteTotalVariation
    ((intervalResidueLaw A.1 N hN).product
      ((intervalResidueLaw A.2.1 N hN).product (intervalResidueLaw A.2.2 N hN))).weight
    ((uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))).weight ≤ _
  calc
    _ ≤ 3 * ((D : ℝ) / (2 * N)) := by linarith
    _ = _ := by ring

theorem residueCube_probability_discrepancy {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    |(residueCubeLaw A N hN).probability E - (uniformResidueCubeLaw D).probability E| ≤
      3 * D / (N : ℝ) := by
  have hb := finite_observable_difference (residueCubeLaw A N hN).weight
    (uniformResidueCubeLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := residueCube_totalVariation A N hN
  change |(residueCubeLaw A N hN).probability E -
    (uniformResidueCubeLaw D).probability E| ≤ _ at hb
  calc
    _ ≤ 2 * finiteTotalVariation (residueCubeLaw A N hN).weight
        (uniformResidueCubeLaw D).weight := hb
    _ ≤ 2 * (3 * D / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsResidueBox

section MBoundsFourFormLocal
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def zeroResidueIndicator {D : ℕ} [NeZero D] (x : ZMod D) : ℝ :=
  if x = 0 then 1 else 0

def fourFormBad {D : ℕ} [NeZero D] (x : ZMod D × ZMod D × ZMod D) : Prop :=
  x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 ∨ x.1 + x.2.1 - x.2.2 = 0

lemma fourFormBad_indicator {D : ℕ} [NeZero D] (x y z : ZMod D) :
    (if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
      zeroResidueIndicator x + zeroResidueIndicator y + zeroResidueIndicator z +
      zeroResidueIndicator (x + y - z) -
      (zeroResidueIndicator x * zeroResidueIndicator y +
        zeroResidueIndicator x * zeroResidueIndicator z +
        zeroResidueIndicator x * zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator y * zeroResidueIndicator z +
        zeroResidueIndicator y * zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator z * zeroResidueIndicator (x + y - z)) +
      (zeroResidueIndicator x * zeroResidueIndicator y * zeroResidueIndicator z +
        zeroResidueIndicator x * zeroResidueIndicator y *
          zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator x * zeroResidueIndicator z *
          zeroResidueIndicator (x + y - z) +
        zeroResidueIndicator y * zeroResidueIndicator z *
          zeroResidueIndicator (x + y - z)) -
      zeroResidueIndicator x * zeroResidueIndicator y * zeroResidueIndicator z *
        zeroResidueIndicator (x + y - z) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    by_cases hw : x + y - z = 0 <;>
    simp only [fourFormBad, zeroResidueIndicator, hx, hy, hz, hw,
      ite_true, ite_false, true_or, false_or, or_true, or_false] <;> norm_num <;> ring

private lemma add_zero_iff_right {D : ℕ} [NeZero D] (x y : ZMod D) :
    x + y = 0 ↔ y = -x := by
  constructor
  · intro h
    calc
      y = (x + y) - x := by ring
      _ = -x := by rw [h]; ring
  · intro h
    rw [h]
    ring

lemma fourFormBad_count (D : ℕ) [NeZero D] :
    (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
      if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
        4 * (D : ℝ) ^ 2 - 6 * D + 3 := by
  simp only [fourFormBad_indicator, sum_add_distrib, sum_sub_distrib]
  simp [zeroResidueIndicator, mul_ite, sub_eq_zero, add_zero_iff_right, nsmul_eq_mul, ZMod.card]
  ring

lemma uniformResidueCube_probability {D : ℕ} [NeZero D]
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (uniformResidueCubeLaw D).probability E =
      (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
        if E (x, y, z) then (1 : ℝ) else 0) / (D : ℝ) ^ 3 := by
  unfold FiniteLaw.probability FiniteLaw.average uniformResidueCubeLaw
    FiniteLaw.product uniformZModLaw
  simp only [Fintype.sum_prod_type]
  simp_rw [← mul_assoc, ← mul_sum]
  ring

noncomputable def fourFormBadDensity (D : ℕ) [NeZero D] : ℝ :=
  (uniformResidueCubeLaw D).probability fourFormBad

theorem fourFormBadDensity_exact (D : ℕ) [NeZero D] :
    fourFormBadDensity D = (4 * (D : ℝ) ^ 2 - 6 * D + 3) / (D : ℝ) ^ 3 := by
  rw [fourFormBadDensity, uniformResidueCube_probability, fourFormBad_count]

lemma fourFormBadDensity_nonneg (D : ℕ) [NeZero D] : 0 ≤ fourFormBadDensity D :=
  (uniformResidueCubeLaw D).probability_nonneg fourFormBad

theorem fourFormBadDensity_bounds (D : ℕ) [NeZero D] :
    4 / (D : ℝ) - 6 / (D : ℝ) ^ 2 ≤ fourFormBadDensity D ∧
      fourFormBadDensity D ≤ 4 / (D : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  rw [fourFormBadDensity_exact]
  constructor
  · apply (le_div_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith
  · apply (div_le_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith

theorem fourFormBadDensity_lt_one (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    fourFormBadDensity D < 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  rw [fourFormBadDensity_exact, div_lt_one (pow_pos hDr 3)]
  have hprod : 0 < ((D : ℝ) - 1) * (((D : ℝ) - 1) * ((D : ℝ) - 2) + 1) := by
    apply mul_pos (by linarith)
    have : 0 ≤ ((D : ℝ) - 1) * ((D : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith

lemma oneFormBadDensity (D : ℕ) [NeZero D] :
    (uniformZModLaw D).probability (fun x => x = 0) = 1 / (D : ℝ) := by
  simp [FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]

end TwoPointCorrelations
end MBoundsFourFormLocal

section MBoundsRoughFourier
namespace TwoPointCorrelations

open scoped BigOperators ComplexConjugate
open MeasureTheory

noncomputable def fourierPolynomial {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ S, coefficient i * fourier (frequency i) θ

theorem continuous_fourierPolynomial {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) :
    Continuous (fourierPolynomial S frequency coefficient) := by
  unfold fourierPolynomial
  exact continuous_finsetSum S (fun i _ =>
    continuous_const.mul (fourier (frequency i)).continuous)

theorem integral_circle_eq_period (F : AddCircle (1 : ℝ) → ℂ) :
    (∫ θ, F θ ∂AddCircle.haarAddCircle) = ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) := by
  have h := fourierCoeff_eq_intervalIntegral F 0 0
  simpa only [fourierCoeff, fourier_zero, one_smul,
    neg_zero, one_div_one, zero_add] using h

theorem integral_fourier_character (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), fourier n θ ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

theorem integrable_fourier_character (n : ℤ) :
    Integrable (fun θ : AddCircle (1 : ℝ) => fourier n θ)
      AddCircle.haarAddCircle := by
  simpa only [smul_eq_mul, mul_one] using
    (integrable_const (1 : ℂ) (μ := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))).fourier_smul n

theorem integral_fourierPolynomial {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) :
    (∫ θ, fourierPolynomial S frequency coefficient θ ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S, if frequency i = 0 then coefficient i else 0 := by
  classical
  unfold fourierPolynomial
  rw [integral_finsetSum S (fun i _ =>
    (integrable_fourier_character (frequency i)).const_mul (coefficient i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_fourier_character]
  split_ifs <;> simp_all

theorem norm_fourierPolynomial_le {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (θ : AddCircle (1 : ℝ)) :
    ‖fourierPolynomial S frequency coefficient θ‖ ≤ ∑ i ∈ S, ‖coefficient i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_refl]

theorem fourierPolynomial_mul {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) (θ : AddCircle (1 : ℝ)) :
    fourierPolynomial S f a θ * fourierPolynomial T g b θ =
      fourierPolynomial (S ×ˢ T) (fun i => f i.1 + g i.2)
        (fun i => a i.1 * b i.2) θ := by
  classical
  simp only [fourierPolynomial, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_add]
  ring

theorem fourierPolynomial_conj {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) (θ : AddCircle (1 : ℝ)) :
    conj (fourierPolynomial S f a θ) =
      fourierPolynomial S (fun i => -f i) (fun i => conj (a i)) θ := by
  simp only [fourierPolynomial, map_sum, map_mul, fourier_neg]

theorem integral_fourier_product {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) :
    (∫ θ, fourierPolynomial S f a θ * fourierPolynomial T g b θ
        ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S ×ˢ T, if f i.1 + g i.2 = 0 then a i.1 * b i.2 else 0 := by
  simp_rw [fourierPolynomial_mul]
  exact integral_fourierPolynomial _ _ _

theorem integral_norm_fourierPolynomial_sq {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) :
    (∫ θ, ‖fourierPolynomial S f a θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S ×ˢ S, if f i.1 = f i.2 then (a i.1 * conj (a i.2)).re else 0 := by
  classical
  have hc : ((∫ θ, ‖fourierPolynomial S f a θ‖ ^ 2
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ i ∈ S ×ˢ S, if f i.1 = f i.2 then a i.1 * conj (a i.2) else 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', fourierPolynomial_conj]
    rw [integral_fourier_product]
    apply Finset.sum_congr rfl
    intro i _
    simp only [add_neg_eq_zero]
  have hr := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.re_sum, apply_ite, Complex.zero_re] using hr

theorem integral_norm_fourierPolynomial_fourth {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) :
    (∫ θ, ‖fourierPolynomial S f a θ‖ ^ 4 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ (S ×ˢ S) ×ˢ (S ×ˢ S),
        if f i.1.1 + f i.1.2 = f i.2.1 + f i.2.2 then
          (a i.1.1 * a i.1.2 * conj (a i.2.1 * a i.2.2)).re else 0 := by
  have h := integral_norm_fourierPolynomial_sq (S ×ˢ S)
    (fun i => f i.1 + f i.2) (fun i => a i.1 * a i.2)
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by
    dsimp only
    rw [← fourierPolynomial_mul, norm_mul]
    ring

noncomputable def roughFourierPolynomial (Z : Finset ℕ) (h : ℕ) : AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial Z (fun z => (h : ℤ) * z) (fun z => (z : ℂ)⁻¹)

theorem norm_roughFourierPolynomial_le (Z : Finset ℕ) (h : ℕ) (D : ℝ)
    (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ)) (θ : AddCircle (1 : ℝ)) :
    ‖roughFourierPolynomial Z h θ‖ ≤ Z.card / D := by
  apply (norm_fourierPolynomial_le Z _ _ θ).trans
  calc
    _ ≤ ∑ _z ∈ Z, D⁻¹ := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_inv, Complex.norm_natCast]
      exact inv_anti₀ hD (hZ z hz)
    _ = _ := by simp [div_eq_mul_inv]

theorem roughFourierPolynomial_fourth_moment (Z : Finset ℕ) (h : ℕ) (hh : 0 < h) :
    (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
          (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2),
        (i.1.1 : ℝ)⁻¹ * (i.1.2 : ℝ)⁻¹ * (i.2.1 : ℝ)⁻¹ * (i.2.2 : ℝ)⁻¹ := by
  rw [roughFourierPolynomial, integral_norm_fourierPolynomial_fourth, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hrel : (h : ℤ) * (i.1.1 : ℤ) + (h : ℤ) * i.1.2 =
      (h : ℤ) * i.2.1 + (h : ℤ) * i.2.2 ↔ i.1.1 + i.1.2 = i.2.1 + i.2.2 := by
    rw [← mul_add, ← mul_add, mul_right_inj' (show (h : ℤ) ≠ 0 by exact_mod_cast hh.ne')]
    exact_mod_cast Iff.rfl
  simp only [hrel]
  split_ifs
  · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.conj_ofReal, Complex.ofReal_re]
    ring
  · rfl

theorem roughFourierPolynomial_fourth_moment_le (Z : Finset ℕ) (h : ℕ) (hh : 0 < h)
    (D : ℝ) (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ)) :
    (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      (((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
        (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2)).card * (D⁻¹) ^ 4 := by
  rw [roughFourierPolynomial_fourth_moment Z h hh]
  calc
    _ ≤ ∑ _i ∈ ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
        (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2), (D⁻¹) ^ 4 := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
      have h₁ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.1).1)
      have h₂ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.1).2)
      have h₃ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.2).1)
      have h₄ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.2).2)
      calc
        _ ≤ D⁻¹ * D⁻¹ * D⁻¹ * D⁻¹ := by gcongr
        _ = _ := by ring
    _ = _ := by simp

end TwoPointCorrelations
end MBoundsRoughFourier

section MBoundsFourierRegionBound
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

private lemma circle_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma circle_integral_mul_norm_le (F G : AddCircle (1 : ℝ) → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    (∫ θ, ‖F θ‖ * ‖G θ‖ ∂AddCircle.haarAddCircle) ≤
      Real.sqrt (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hf : MemLp F (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : MemLp G (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mul_norm_le_Lp_mul_Lq
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hf hg
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hh

private lemma fourier_pointwise_split {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) +
        (Bmax * Gmax * K / ε ^ 4) * ‖B θ‖ ^ 4 := by
  let A (θ : AddCircle (1 : ℝ)) := ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖
  let C : ℝ := Bmax * Gmax * K / ε ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases ht : ‖B θ‖ ≤ ε
  · calc
      _ ≤ ∑ v ∈ S, ε * (‖F v θ‖ * ‖G v θ‖) := by
        apply sum_le_sum
        intro v _
        calc
          _ = ‖B θ‖ * (‖F v θ‖ * ‖G v θ‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ht
            (mul_nonneg (norm_nonneg (F v θ)) (norm_nonneg (G v θ)))
      _ = ε * A θ := by simp only [A, mul_sum]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (by positivity))
  · have hs : (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤ Bmax * Gmax * K := by
      calc
        _ ≤ ∑ v ∈ S, Bmax * Gmax * ‖F v θ‖ := by
          apply sum_le_sum
          intro v hv
          have hh := mul_le_mul (hBbound θ) (hGbound v hv θ)
            (norm_nonneg _) hBmax
          calc
            _ = (‖B θ‖ * ‖G v θ‖) * ‖F v θ‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg (F v θ))
        _ = Bmax * Gmax * ∑ v ∈ S, ‖F v θ‖ := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hFsum θ) (mul_nonneg hBmax hGmax)
    have hp : ε ^ 4 ≤ ‖B θ‖ ^ 4 :=
      pow_le_pow_left₀ hε.le (le_of_lt (lt_of_not_ge ht)) 4
    have hc : Bmax * Gmax * K ≤ C * ‖B θ‖ ^ 4 := by
      dsimp [C]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hε 4)).mpr
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hBmax hGmax) hK)
    exact hs.trans (hc.trans (le_add_of_nonneg_left (mul_nonneg hε.le
      (sum_nonneg (fun v _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))))

private lemma norm_sum_circle_integral_le {ι : Type*} (S : Finset ι)
    (U : ι → AddCircle (1 : ℝ) → ℂ) (hU : ∀ v ∈ S, Continuous (U v)) :
    ‖∑ v ∈ S, ∫ θ, U v θ ∂AddCircle.haarAddCircle‖ ≤
      ∫ θ, ∑ v ∈ S, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
  calc
    _ ≤ ∑ v ∈ S, ‖∫ θ, U v θ ∂AddCircle.haarAddCircle‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ S, ∫ θ, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
      exact sum_le_sum (fun v _ => norm_integral_le_integral_norm (U v))
    _ = _ := by
      rw [integral_finsetSum S (f := fun v θ => ‖U v θ‖)
        (fun v hv => (circle_integrable (U v) (hU v hv)).norm)]

private lemma circle_integral_sum_mul_norm_le {ι : Type*} (S : Finset ι)
    (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hF : ∀ v ∈ S, Continuous (F v)) (hG : ∀ v ∈ S, Continuous (G v)) :
    (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) ≤
      ∑ v ∈ S, Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  rw [integral_finsetSum S (f := fun v θ => ‖F v θ‖ * ‖G v θ‖)
    (fun v hv => circle_integrable _ ((hF v hv).norm.mul (hG v hv).norm))]
  exact sum_le_sum (fun v hv => circle_integral_mul_norm_le _ _ (hF v hv) (hG v hv))

private lemma circle_integral_linear_bound
    (P A B : AddCircle (1 : ℝ) → ℝ) (hP : Continuous P) (hA : Continuous A)
    (hB : Continuous B) (ε C : ℝ) (hpoint : ∀ θ, P θ ≤ ε * A θ + C * B θ) :
    (∫ θ, P θ ∂AddCircle.haarAddCircle) ≤
      ε * (∫ θ, A θ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, B θ ∂AddCircle.haarAddCircle := by
  have hl : Integrable (fun θ => ε * A θ) AddCircle.haarAddCircle :=
    (circle_integrable _ hA).const_mul _
  have hr : Integrable (fun θ => C * B θ) AddCircle.haarAddCircle :=
    (circle_integrable _ hB).const_mul _
  calc
    _ ≤ ∫ θ, ε * A θ + C * B θ ∂AddCircle.haarAddCircle :=
      integral_mono (circle_integrable _ hP) (hl.add hr) hpoint
    _ = _ := by rw [integral_add hl hr, integral_const_mul, integral_const_mul]

private lemma circle_integrate_pointwise_split {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v)) (ε C : ℝ)
    (hpoint : ∀ θ, (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) + C * ‖B θ‖ ^ 4) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  have hnorm := norm_sum_circle_integral_le S
    (fun v θ => B θ * F v θ * G v θ)
    (fun v hv => (hB.mul (hF v hv)).mul (hG v hv))
  apply hnorm.trans
  apply circle_integral_linear_bound
    (fun θ => ∑ v ∈ S, ‖B θ * F v θ * G v θ‖)
    (fun θ => ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖)
    (fun θ => ‖B θ‖ ^ 4)
    (continuous_finsetSum S (fun v hv => ((hB.mul (hF v hv)).mul (hG v hv)).norm))
    (continuous_finsetSum S (fun v hv => (hF v hv).norm.mul (hG v hv).norm))
    (hB.norm.pow 4) ε C
  intro θ
  simpa only [norm_mul] using hpoint θ

theorem fourier_region_bound {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v))
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * ∑ v ∈ S,
        Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
          Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) +
      (Bmax * Gmax * K / ε ^ 4) *
        ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  apply (circle_integrate_pointwise_split S B F G hB hF hG ε
    (Bmax * Gmax * K / ε ^ 4)
    (fourier_pointwise_split S B F G ε Bmax Gmax K hε hBmax hGmax hK
      hBbound hGbound hFsum)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (circle_integral_sum_mul_norm_le S F G hF hG) hε.le) le_rfl

end TwoPointCorrelations
end MBoundsFourierRegionBound

section MBoundsRoughShiftBoundary
namespace TwoPointCorrelations

open scoped BigOperators

def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)

noncomputable def translatedPrefixAverage (u : ℕ → ℂ) (Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D, positivePrefix (fun n => u (n + (m + 1))) Y

theorem positivePrefix_translate_identity (u : ℕ → ℂ) (Y m : ℕ) :
    positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y =
      positivePrefix (fun n => u (n + Y)) m - positivePrefix u m := by
  have hsplit : positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m =
      positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
    have h₁ : positivePrefix u (Y + m) =
        positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) Y m
    have h₂ : positivePrefix u (m + Y) =
        positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) m Y
    exact h₁.symm.trans ((congrArg (positivePrefix u) (Nat.add_comm Y m)).trans h₂)
  linear_combination -hsplit

theorem norm_positivePrefix_le (u : ℕ → ℂ) (Y : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) : ‖positivePrefix u Y‖ ≤ Y * B := by
  calc
    _ ≤ ∑ v ∈ Finset.range Y, ‖u (v + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ Finset.range Y, B :=
      Finset.sum_le_sum (fun v _ => hu (v + 1) (by omega))
    _ = _ := by simp

theorem norm_positivePrefix_translate_sub_le (u : ℕ → ℂ) (Y m : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y‖ ≤ 2 * m * B := by
  rw [positivePrefix_translate_identity]
  calc
    _ ≤ ‖positivePrefix (fun n => u (n + Y)) m‖ + ‖positivePrefix u m‖ :=
      norm_sub_le _ _
    _ ≤ (m : ℝ) * B + m * B := add_le_add
      (norm_positivePrefix_le _ _ _ (fun n hn => hu _ (by omega)))
      (norm_positivePrefix_le _ _ _ hu)
    _ = _ := by ring

theorem norm_translatedPrefixAverage_sub_le (u : ℕ → ℂ) (Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖translatedPrefixAverage u Y D - positivePrefix u Y‖ ≤ 2 * D * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : translatedPrefixAverage u Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D,
        (positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y) := by
    simp only [translatedPrefixAverage, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ Finset.range D,
        ‖positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ Finset.range D, (2 * D * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply Finset.sum_le_sum
      intro m hm
      apply (norm_positivePrefix_translate_sub_le u Y (m + 1) B hu).trans
      have hmD : ((m + 1 : ℕ) : ℝ) ≤ D := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

theorem norm_normalized_translation_error (u : ℕ → ℂ) (Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (norm_translatedPrefixAverage_sub_le u Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)

def weightedShiftProfile {ι : Type*} (Z : Finset ι) (w : ι → ℂ) (shift : ι → ℕ)
    (f g : ℕ → ℂ) (l b n : ℕ) : ℂ :=
  ∑ z ∈ Z, w z * (if n % l = b % l then f n * g (n + shift z) else 0)

theorem norm_weightedShiftProfile_le {ι : Type*} (Z : Finset ι) (w : ι → ℂ)
    (shift : ι → ℕ) (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (l b n : ℕ) (hn : 0 < n) :
    ‖weightedShiftProfile Z w shift f g l b n‖ ≤ ∑ z ∈ Z, ‖w z‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  by_cases hmod : n % l = b % l
  · simp only [hmod, ite_true, norm_mul]
    have hprod := mul_le_mul (hf n hn) (hg _ (by omega))
      (norm_nonneg (g (n + shift z))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (w z))
  · simp only [hmod, ite_false, mul_zero, norm_zero]
    exact norm_nonneg _

theorem weighted_rough_shift_boundary {ι : Type*} (Z : Finset ι) (w : ι → ℂ)
    (shift : ι → ℕ) (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (l b Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) :
    ‖(translatedPrefixAverage (weightedShiftProfile Z w shift f g l b) Y D -
        positivePrefix (weightedShiftProfile Z w shift f g l b) Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * ∑ z ∈ Z, ‖w z‖ := by
  exact norm_normalized_translation_error _ Y D hY hD _
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (fun n hn => norm_weightedShiftProfile_le Z w shift f g hf hg l b n hn)

end TwoPointCorrelations
end MBoundsRoughShiftBoundary

section MBoundsNearbyCutoffs
namespace TwoPointCorrelations

open Finset

lemma positivePrefix_sub_norm_le (f : ℕ → ℂ) (hf : OneBounded f)
    (N M : ℕ) (hNM : N ≤ M) :
    ‖positivePrefix f M - positivePrefix f N‖ ≤ (M - N : ℕ) := by
  have he : positivePrefix f M = positivePrefix f N +
      positivePrefix (fun n => f (N + n)) (M - N) := by
    unfold positivePrefix
    have hs := sum_range_add (fun n => f (n + 1)) N (M - N)
    rw [Nat.add_sub_of_le hNM] at hs
    simpa only [Nat.add_assoc] using hs
  rw [he, add_sub_cancel_left]
  simpa only [mul_one] using norm_positivePrefix_le (fun n => f (N + n)) (M - N) 1
    (fun n hn => hf _ (by omega))

lemma real_prefix_nearby (f : ℕ → ℂ) (hf : OneBounded f) (X Y : ℝ)
    (hY : 0 < Y) (hYX : Y ≤ X) :
    ‖positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ)‖ ≤
      2 * (X - Y) / X + 1 / X := by
  have hX : 0 < X := hY.trans_le hYX
  have hNM : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hYX
  have hN : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY.le
  have hM : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX.le
  have hlow := Nat.lt_floor_add_one Y
  have hdiff : ((⌊X⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ X - Y + 1 := by
    rw [Nat.cast_sub hNM]
    linarith
  have hnormN : ‖positivePrefix f ⌊Y⌋₊‖ ≤ (⌊Y⌋₊ : ℝ) := by
    simpa only [mul_one] using norm_positivePrefix_le f ⌊Y⌋₊ 1 hf
  have hnorm : ‖positivePrefix f ⌊Y⌋₊‖ ≤ Y := hnormN.trans hN
  have hinv : 0 ≤ 1 / Y - 1 / X := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hY hYX)
  have he : positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ) =
      positivePrefix f ⌊Y⌋₊ * (((1 / Y - 1 / X : ℝ) : ℂ)) -
        (positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊) / (X : ℂ) := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖positivePrefix f ⌊Y⌋₊ * (((1 / Y - 1 / X : ℝ) : ℂ))‖ +
        ‖(positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊) / (X : ℂ)‖ := norm_sub_le _ _
    _ = ‖positivePrefix f ⌊Y⌋₊‖ * (1 / Y - 1 / X) +
        ‖positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊‖ / X := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
    _ ≤ Y * (1 / Y - 1 / X) + (X - Y + 1) / X := by
      exact add_le_add (mul_le_mul_of_nonneg_right hnorm hinv)
        (div_le_div_of_nonneg_right
          ((positivePrefix_sub_norm_le f hf _ _ hNM).trans hdiff) hX.le)
    _ = _ := by field_simp; ring

lemma real_prefix_log_bin (f : ℕ → ℂ) (hf : OneBounded f) (X Y η : ℝ)
    (hX : 0 < X) (_hη : 0 ≤ η) (hYlow : X * Real.exp (-η) ≤ Y) (hYX : Y ≤ X) :
    ‖positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ)‖ ≤
      2 * η + 1 / X := by
  have hY : 0 < Y := (mul_pos hX (Real.exp_pos _)).trans_le hYlow
  apply (real_prefix_nearby f hf X Y hY hYX).trans
  have hexp : 1 - η ≤ Real.exp (-η) := by
    have he := Real.add_one_le_exp (-η)
    linarith
  have hy : X - Y ≤ X * η := by nlinarith
  have hd : (X - Y) / X ≤ η := (div_le_iff₀ hX).mpr (by nlinarith)
  calc
    _ = 2 * ((X - Y) / X) + 1 / X := by ring
    _ ≤ _ := by linarith

end TwoPointCorrelations
end MBoundsNearbyCutoffs

section MBoundsOverlapPrefix
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def edgeBlockSum {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0

noncomputable def fullBlockSum {E : Type*} (edges : Finset E)
    (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, c e (t + i + 2)

lemma edgeBlockSum_error {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M R t : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ e ∈ edges, r e ≤ R)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖edgeBlockSum edges r c M t - fullBlockSum edges c M t‖ ≤ R * D := by
  have hterm (i : ℕ) :
      ‖(∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
        ∑ e ∈ edges, c e (t + i + 2)‖ ≤ if M - R ≤ i then D else 0 := by
    by_cases hi : M - R ≤ i
    · rw [ite_eq_left hi, ← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (hc (t + i + 2) (by omega))
      apply sum_le_sum
      intro e _
      split_ifs <;> simp
    · rw [ite_eq_right hi]
      have he (e : E) (he : e ∈ edges) : i + 1 + r e ≤ M := by
        have := hr e he
        omega
      have hz : (∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) =
          ∑ e ∈ edges, c e (t + i + 2) := by
        apply sum_congr rfl
        intro e he'
        rw [ite_eq_left (he e he')]
      simp only [hz, sub_self, norm_zero, le_refl]
  have hfilter : (range M).filter (fun i => M - R ≤ i) = Ico (M - R) M := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ‖∑ i ∈ range M,
        ((∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
          ∑ e ∈ edges, c e (t + i + 2))‖ := by rw [sum_sub_distrib]; rfl
    _ ≤ ∑ i ∈ range M, ‖(∑ e ∈ edges,
        if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
          ∑ e ∈ edges, c e (t + i + 2)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range M, if M - R ≤ i then D else 0 := sum_le_sum (fun i _ => hterm i)
    _ = (M - (M - R) : ℕ) * D := by
      rw [← sum_filter, hfilter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show M - (M - R) ≤ R by omega)) hD

lemma fullBlockSum_prefix_identity {E : Type*} (edges : Finset E)
    (c : E → ℕ → ℂ) (M N : ℕ) :
    (M : ℂ)⁻¹ * ∑ t ∈ range N, fullBlockSum edges c M t =
      translatedPrefixAverage (fun n => ∑ e ∈ edges, c e n) N M := by
  unfold fullBlockSum translatedPrefixAverage positivePrefix
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  rw [show t + i + 2 = t + 1 + (i + 1) by omega]

lemma edgeBlockSum_prefix_error {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M R N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (D : ℝ) (hD : 0 ≤ D) (hr : ∀ e ∈ edges, r e ≤ R)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) / (N : ℂ) -
        positivePrefix (fun n => ∑ e ∈ edges, c e n) N / (N : ℂ)‖ ≤
      (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  let F := fun n => ∑ e ∈ edges, c e n
  let T := translatedPrefixAverage F N M
  have htranslate := norm_normalized_translation_error F N M hN hM D hD
    (fun n hn => (norm_sum_le _ _).trans (hc n hn))
  have hblock : ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
      (N : ℂ) - T / (N : ℂ)‖ ≤ (R : ℝ) / M * D := by
    have heq : ((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ) =
        ((∑ t ∈ range N, (edgeBlockSum edges r c M t - fullBlockSum edges c M t)) /
          (M : ℂ)) / (N : ℂ) := by
      dsimp [T, F]
      rw [← fullBlockSum_prefix_identity edges c M N, sum_sub_distrib]
      ring
    rw [heq, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hs : ‖∑ t ∈ range N, (edgeBlockSum edges r c M t - fullBlockSum edges c M t)‖ ≤
        (N : ℝ) * ((R : ℝ) * D) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _t ∈ range N, (R : ℝ) * D :=
          sum_le_sum (fun t _ => edgeBlockSum_error edges r c M R t D hD hr hc)
        _ = _ := by simp
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    calc
      _ ≤ ((N : ℝ) * ((R : ℝ) * D) / M) / N :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hMr.le) hNr.le
      _ = _ := by field_simp
  calc
    _ ≤ ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ)‖ + ‖(T - positivePrefix F N) / (N : ℂ)‖ := by
      have heq : ((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
          (N : ℂ) - positivePrefix F N / (N : ℂ) =
          (((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
            (N : ℂ) - T / (N : ℂ)) + (T - positivePrefix F N) / (N : ℂ) := by ring
      rw [heq]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add hblock htranslate

end TwoPointCorrelations
end MBoundsOverlapPrefix

section MBoundsRescaledPrefixSums
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma tendsto_nat_div_atTop (u : ℕ) (hu : 0 < u) :
    Tendsto (fun X : ℕ => X / u) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N * u)] with X hX
  exact (Nat.le_div_iff_mul_le hu).mpr hX

lemma prefix_norm_of_average_bound (F : ℕ → ℂ) (N : ℕ) (E : ℝ)
    (hF : ‖positivePrefix F N / (N : ℂ)‖ ≤ E) :
    ‖positivePrefix F N‖ ≤ (N : ℝ) * E := by
  by_cases hN : N = 0
  · simp [hN, positivePrefix]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [norm_div, Complex.norm_natCast] at hF
  have ht := (div_le_iff₀ hNp).mp hF
  nlinarith only [ht]

theorem finite_rescaled_prefix_bound {ι : Type*} (U : Finset ℕ)
    (a : ℕ → ℂ) (F : ℕ → ι → ℕ → ℂ) (Valid : ℕ → ι → Prop) (E : ℝ) (hE : 0 ≤ E)
    (hU : ∀ u ∈ U, 0 < u)
    (hF : ∀ u ∈ U, ∀ᶠ Y : ℕ in atTop,
      ∀ t : ι, Valid u t → ‖positivePrefix (F u t) Y / (Y : ℂ)‖ ≤ E) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ → ι, (∀ u ∈ U, Valid u (t u)) →
      ‖(∑ u ∈ U, a u * positivePrefix (F u (t u)) (X / u)) / (X : ℂ)‖ ≤
        E * ∑ u ∈ U, ‖a u‖ / (u : ℝ) := by
  have hall : ∀ᶠ X : ℕ in atTop, ∀ u ∈ U,
      ∀ t : ι, Valid u t → ‖positivePrefix (F u t) (X / u) / ((X / u : ℕ) : ℂ)‖ ≤ E := by
    apply (eventually_all_finset U).mpr
    intro u hu
    exact (tendsto_nat_div_atTop u (hU u hu)).eventually (hF u hu)
  filter_upwards [hall, eventually_ge_atTop 1] with X hX hX₁
  intro t ht
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [sum_div]
  calc
    _ ≤ ∑ u ∈ U, ‖a u * positivePrefix (F u (t u)) (X / u) / (X : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ u ∈ U, E * (‖a u‖ / (u : ℝ)) := by
      apply sum_le_sum
      intro u hu
      have hup : (0 : ℝ) < u := by exact_mod_cast hU u hu
      have hb := prefix_norm_of_average_bound (F u (t u)) (X / u) E (hX u hu (t u) (ht u hu))
      have hratio : ((X / u : ℕ) : ℝ) ≤ (X : ℝ) / u := Nat.cast_div_le
      have hprefix : ‖positivePrefix (F u (t u)) (X / u)‖ ≤ ((X : ℝ) / u) * E :=
        hb.trans (mul_le_mul_of_nonneg_right hratio hE)
      rw [norm_div, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (‖a u‖ * (((X : ℝ) / u) * E)) / X := by gcongr
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]

end TwoPointCorrelations
end MBoundsRescaledPrefixSums

section MBoundsRunPartition
namespace TwoPointCorrelations

variable {α : Type*}

def partitionColumnRuns (omitted : α → Bool) : List α → List (List α ⊕ α)
  | [] => []
  | a :: rest =>
      if omitted a then .inr a :: partitionColumnRuns omitted rest
      else match partitionColumnRuns omitted rest with
        | .inl segment :: tail => .inl (a :: segment) :: tail
        | tail => .inl [a] :: tail

theorem partitionColumnRuns_flatten (omitted : α → Bool) (runs : List α) :
    (partitionColumnRuns omitted runs).flatMap (Sum.elim id List.singleton) = runs := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [partitionColumnRuns, ha, List.singleton] using congrArg (List.cons a) ih
      | false =>
          cases ht : partitionColumnRuns omitted rest with
          | nil => simpa [partitionColumnRuns, ha, ht] using congrArg (List.cons a) ih
          | cons head tail =>
              cases head <;> simpa [partitionColumnRuns, ha, ht] using congrArg (List.cons a) ih

theorem partitionColumnRuns_omitted (omitted : α → Bool) (runs : List α) :
    (partitionColumnRuns omitted runs).filterMap (Sum.elim (fun _ => none) some) =
      runs.filter omitted := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [partitionColumnRuns, ha, List.filterMap_cons, Sum.elim] using
          congrArg (List.cons a) ih
      | false =>
          cases ht : partitionColumnRuns omitted rest with
          | nil => simpa [partitionColumnRuns, ha, ht, List.filterMap_cons, Sum.elim] using ih
          | cons head tail =>
              cases head <;> simpa [partitionColumnRuns, ha, ht, List.filterMap_cons, Sum.elim] using ih

theorem partitionColumnRuns_length_le (omitted : α → Bool) (runs : List α) :
    (partitionColumnRuns omitted runs).length ≤ runs.length := by
  induction runs with
  | nil => simp [partitionColumnRuns]
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [partitionColumnRuns, ha] using Nat.succ_le_succ ih
      | false =>
          cases ht : partitionColumnRuns omitted rest with
          | nil => simp [partitionColumnRuns, ha, ht]
          | cons head tail =>
              cases head with
              | inl segment =>
                  simp only [ht, List.length_cons] at ih
                  simpa [partitionColumnRuns, ha, ht] using ih.trans (Nat.le_succ _)
              | inr label => simpa [partitionColumnRuns, ha, ht] using Nat.succ_le_succ ih

def regularPieceCount (pieces : List (List α ⊕ α)) : ℕ :=
  (pieces.filterMap (Sum.elim some (fun _ => none))).length

def omittedPieceCount (pieces : List (List α ⊕ α)) : ℕ :=
  (pieces.filterMap (Sum.elim (fun _ => none) some)).length

def startsWithRegularPiece (pieces : List (List α ⊕ α)) : Bool :=
  (pieces.head?.map (Sum.elim (fun _ => true) (fun _ => false))).getD false

theorem partitionColumnRuns_count_strong (omitted : α → Bool) (runs : List α) :
    regularPieceCount (partitionColumnRuns omitted runs) ≤
      omittedPieceCount (partitionColumnRuns omitted runs) +
        if startsWithRegularPiece (partitionColumnRuns omitted runs) then 1 else 0 := by
  induction runs with
  | nil => simp [partitionColumnRuns, regularPieceCount, omittedPieceCount, startsWithRegularPiece]
  | cons a rest ih =>
      cases ht : partitionColumnRuns omitted rest with
      | nil =>
          cases ha : omitted a <;>
            simp [partitionColumnRuns, ha, ht, regularPieceCount, omittedPieceCount,
              startsWithRegularPiece, List.filterMap_cons, Sum.elim]
      | cons head tail =>
          cases head <;> cases ha : omitted a <;>
            simp [partitionColumnRuns, ha, ht, regularPieceCount, omittedPieceCount,
              startsWithRegularPiece, List.filterMap_cons, Sum.elim] at ih ⊢ <;> omega

theorem partitionColumnRuns_regular_count (omitted : α → Bool) (runs : List α) :
    regularPieceCount (partitionColumnRuns omitted runs) ≤ (runs.filter omitted).length + 1 := by
  have h := partitionColumnRuns_count_strong omitted runs
  have ho : omittedPieceCount (partitionColumnRuns omitted runs) = (runs.filter omitted).length := by
    exact congrArg List.length (partitionColumnRuns_omitted omitted runs)
  rw [ho] at h
  split_ifs at h <;> omega

end TwoPointCorrelations
end MBoundsRunPartition

section MBoundsRunPartitionProperties
namespace TwoPointCorrelations

variable {α β : Type*}

theorem partitionColumnRuns_regular_infix (omitted : α → Bool) (runs segment : List α)
    (hsegment : Sum.inl segment ∈ partitionColumnRuns omitted runs) :
    segment.IsInfix runs := by
  have hm : segment ∈ (partitionColumnRuns omitted runs).map (Sum.elim id List.singleton) :=
    List.mem_map.mpr ⟨.inl segment, hsegment, rfl⟩
  have hi : segment.IsInfix ((partitionColumnRuns omitted runs).map (Sum.elim id List.singleton)).flatten := by
    obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp hm
    exact ⟨u.flatten, v.flatten, by rw [huv]; simp⟩
  change segment.IsInfix ((partitionColumnRuns omitted runs).flatMap (Sum.elim id List.singleton)) at hi
  rwa [partitionColumnRuns_flatten] at hi

theorem partitionColumnRuns_regular_chain (R : α → α → Prop)
    (omitted : α → Bool) (runs segment : List α) (hchain : runs.IsChain R)
    (hsegment : Sum.inl segment ∈ partitionColumnRuns omitted runs) :
    segment.IsChain R :=
by
  obtain ⟨u, v, huv⟩ := partitionColumnRuns_regular_infix omitted runs segment hsegment
  rw [← huv] at hchain
  exact (List.isChain_append.mp (List.isChain_append.mp hchain).1).2.1

theorem partitionColumnRuns_regular_entries (omitted : α → Bool) (runs : List α) :
    ∀ segment, Sum.inl segment ∈ partitionColumnRuns omitted runs →
      segment ≠ [] ∧ ∀ a ∈ segment, omitted a = false := by
  induction runs with
  | nil => simp [partitionColumnRuns]
  | cons a rest ih =>
      intro segment hs
      cases ha : omitted a with
      | true =>
          simp only [partitionColumnRuns, ha, ↓reduceIte,
            List.mem_cons, Sum.inl_ne_inr, false_or] at hs
          exact ih segment hs
      | false =>
          cases ht : partitionColumnRuns omitted rest with
          | nil =>
              simp only [partitionColumnRuns, ha, Bool.false_eq_true, ↓reduceIte, ht,
                List.mem_singleton, Sum.inl.injEq] at hs
              subst segment
              simp [ha]
          | cons head tail =>
              cases head with
              | inl old =>
                  have hold := ih old (by rw [ht]; simp)
                  simp only [partitionColumnRuns, ha, Bool.false_eq_true, ↓reduceIte, ht,
                    List.mem_cons, Sum.inl.injEq] at hs
                  rcases hs with rfl | hs
                  · exact ⟨List.cons_ne_nil _ _, fun b hb => by
                      rcases List.mem_cons.mp hb with rfl | hb
                      · exact ha
                      · exact hold.2 b hb⟩
                  · exact ih segment (by rw [ht]; exact List.mem_cons_of_mem _ hs)
              | inr b =>
                  simp only [partitionColumnRuns, ha, Bool.false_eq_true, ↓reduceIte, ht,
                    List.mem_cons, Sum.inl.injEq, Sum.inl_ne_inr, false_or] at hs
                  rcases hs with rfl | hs
                  · simp [ha]
                  · exact ih segment (by rw [ht]; exact List.mem_cons_of_mem _ hs)

theorem partitionColumnRuns_map (f : α → β) (omitted : β → Bool) (runs : List α) :
    partitionColumnRuns omitted (runs.map f) =
      (partitionColumnRuns (fun a => omitted (f a)) runs).map (Sum.map (List.map f) f) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted (f a) with
      | true => simpa [partitionColumnRuns, ha] using congrArg (List.cons (.inr (f a))) ih
      | false =>
          cases ht : partitionColumnRuns (fun a => omitted (f a)) rest with
          | nil => simp [partitionColumnRuns, ha, ht, ih]
          | cons head tail =>
              cases head <;> simp [partitionColumnRuns, ha, ht, ih, Sum.map]

end TwoPointCorrelations
end MBoundsRunPartitionProperties

end DyadicChowlaOai007
