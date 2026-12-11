import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P024
import Conjectures.Erdos.EpsMrtShortExponential.P042

section U43_0
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma minor_arc_square_log_error (P : Finset ℕ) (X H : ℕ) (hHX : H ≤ X)
    (hlogH : 1 ≤ Real.log (H : ℝ)) (hloglogH : 1 ≤ Real.log (Real.log (H : ℝ)))
    (hP : ∀ p ∈ P, (Real.log (H : ℝ)) ^ 5 ≤ (p : ℝ) ∧ p ≤ H) :
    3 * (H : ℝ) * (X + H) * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤
      12 * (X : ℝ) * H * Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) := by
  let W := (Real.log (H : ℝ)) ^ 5
  have hL : 0 < Real.log (H : ℝ) := by linarith
  have hW : 0 < W := by dsimp [W]; positivity
  have hR : 0 < ⌈W⌉₊ := Nat.one_le_ceil_iff.mpr hW
  have htail := minor_arc_square_reciprocal_sum P ⌈W⌉₊ H hR
    (fun p hp => ⟨Nat.ceil_le.mpr (hP p hp).1, (hP p hp).2⟩)
  have hsum : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / W :=
    htail.trans (div_le_div_of_nonneg_left (by norm_num) hW (Nat.le_ceil W))
  have hpow : Real.log (H : ℝ) ≤ W := le_self_pow₀ hlogH (by norm_num : (5 : ℕ) ≠ 0)
  have hratio : 1 / W ≤ Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) := by
    exact (one_div_le_one_div_of_le hL hpow).trans
      (div_le_div_of_nonneg_right hloglogH hL.le)
  have hXH : (X : ℝ) + H ≤ 2 * X := by exact_mod_cast (by omega : X + H ≤ 2 * X)
  calc
    3 * (H : ℝ) * (X + H) * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤
        3 * (H : ℝ) * (X + H) * (2 / W) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 3 * (H : ℝ) * (2 * X) * (2 / W) := by gcongr
    _ = (12 * (X : ℝ) * H) * (1 / W) := by ring
    _ ≤ (12 * (X : ℝ) * H) * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U43_0

section U43_1
namespace OAI

namespace J970

section

namespace NumberTheoryLean.FundamentalBlockEstimate

open scoped BigOperators

theorem product_upper_estimate (B : Finset ℕ) (V U δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hUlo : ∀ j ∈ B, V j ≤ U j)
    (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j) :
    (∏ j ∈ B, V j) ≤ (∏ j ∈ B, U j) ∧
      (∏ j ∈ B, U j) ≤ (∏ j ∈ B, V j) * Real.exp (∑ j ∈ B, δ j) := by
  constructor
  · exact Finset.prod_le_prod₀ (fun j hj => (hV j hj).le) hUlo
  · calc
      (∏ j ∈ B, U j) ≤ ∏ j ∈ B, V j * Real.exp (δ j) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact (hV j hj).le.trans (hUlo j hj)
        · intro j hj
          apply (hUhi j hj).trans
          have h := Real.add_one_le_exp (δ j)
          simpa only [mul_comm, add_comm] using mul_le_mul_of_nonneg_left h (hV j hj).le
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]

theorem correction_upper_estimate (B : Finset ℕ) (V U G δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hδ : ∀ j ∈ B, 0 ≤ δ j)
    (hUlo : ∀ j ∈ B, V j ≤ U j) (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j)
    (hGhi : ∀ j ∈ B, G j ≤ δ j * V j) :
    (∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) ≤
      (∏ j ∈ B, V j) * (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := by
  classical
  have hVP : 0 < ∏ j ∈ B, V j := Finset.prod_pos hV
  calc
    _ ≤ ∑ j ∈ B, δ j * (∏ i ∈ B, V i) * Real.exp (∑ i ∈ B, δ i) := by
      apply Finset.sum_le_sum
      intro j hj
      have hEraseV : ∀ i ∈ B.erase j, 0 < V i := fun i hi => hV i (Finset.mem_of_mem_erase hi)
      have hEraseLo : ∀ i ∈ B.erase j, V i ≤ U i := fun i hi => hUlo i (Finset.mem_of_mem_erase hi)
      have hEraseHi : ∀ i ∈ B.erase j, U i ≤ (1 + δ i) * V i :=
        fun i hi => hUhi i (Finset.mem_of_mem_erase hi)
      have hEraseU := (product_upper_estimate (B.erase j) V U δ hEraseV hEraseLo hEraseHi).2
      have hEraseNonneg : 0 ≤ ∏ i ∈ B.erase j, U i :=
        Finset.prod_nonneg fun i hi => (hEraseV i hi).le.trans (hEraseLo i hi)
      have hS : (∑ i ∈ B.erase j, δ i) ≤ ∑ i ∈ B, δ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i hi _ => hδ i hi)
      calc
        G j * (∏ i ∈ B.erase j, U i) ≤
            (δ j * V j) * ((∏ i ∈ B.erase j, V i) * Real.exp (∑ i ∈ B.erase j, δ i)) :=
          mul_le_mul (hGhi j hj) hEraseU hEraseNonneg (mul_nonneg (hδ j hj) (hV j hj).le)
        _ = δ j * (∏ i ∈ B, V i) * Real.exp (∑ i ∈ B.erase j, δ i) := by
          rw [← Finset.mul_prod_erase B V hj]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS) (mul_nonneg (hδ j hj) hVP.le)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

theorem exp_sub_one_le_self_mul_exp (S : ℝ) : Real.exp S - 1 ≤ S * Real.exp S := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-S)) (Real.exp_pos S).le
  have hexp : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add]; simp
  rw [hexp] at h
  nlinarith

theorem global_relative_error (B : Finset ℕ) (V U G δ : ℕ → ℝ)
    (hV : ∀ j ∈ B, 0 < V j) (hδ : ∀ j ∈ B, 0 ≤ δ j)
    (hUlo : ∀ j ∈ B, V j ≤ U j) (hUhi : ∀ j ∈ B, U j ≤ (1 + δ j) * V j)
    (hGlo : ∀ j ∈ B, 0 ≤ G j) (hGhi : ∀ j ∈ B, G j ≤ δ j * V j) :
    |(∏ j ∈ B, U j) / (∏ j ∈ B, V j) - 1| ≤
        (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) ∧
      |((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) /
          (∏ j ∈ B, V j) - 1| ≤
        (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := by
  have hVP : 0 < ∏ j ∈ B, V j := Finset.prod_pos hV
  have hS : 0 ≤ ∑ j ∈ B, δ j := Finset.sum_nonneg hδ
  have hE : 0 ≤ (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) := mul_nonneg hS (Real.exp_pos _).le
  have hUpper := product_upper_estimate B V U δ hV hUlo hUhi
  have hCorr := correction_upper_estimate B V U G δ hV hδ hUlo hUhi hGhi
  have hCorr0 : 0 ≤ ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (hGlo j hj)
    apply Finset.prod_nonneg
    intro i hi
    exact (hV i (Finset.mem_of_mem_erase hi)).le.trans (hUlo i (Finset.mem_of_mem_erase hi))
  have hUpperQlo : 1 ≤ (∏ j ∈ B, U j) / (∏ j ∈ B, V j) :=
    (le_div_iff₀ hVP).mpr (by simpa using hUpper.1)
  have hUpperQhi : (∏ j ∈ B, U j) / (∏ j ∈ B, V j) ≤ Real.exp (∑ j ∈ B, δ j) :=
    (div_le_iff₀ hVP).mpr (by nlinarith [hUpper.2])
  have hExp := exp_sub_one_le_self_mul_exp (∑ j ∈ B, δ j)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    have hLowerQlo : 1 - (∑ j ∈ B, δ j) * Real.exp (∑ j ∈ B, δ j) ≤
        ((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) / (∏ j ∈ B, V j) := by
      apply (le_div_iff₀ hVP).mpr
      nlinarith [hUpper.1]
    have hLowerQhi : ((∏ j ∈ B, U j) - ∑ j ∈ B, G j * ∏ i ∈ B.erase j, U i) /
        (∏ j ∈ B, V j) ≤ Real.exp (∑ j ∈ B, δ j) := by
      apply (div_le_iff₀ hVP).mpr
      nlinarith [hUpper.2]
    constructor <;> nlinarith

noncomputable def baseError (m : ℕ) : ℝ := Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)

theorem baseError_nonneg (m : ℕ) : 0 ≤ baseError m := by unfold baseError; positivity

theorem baseError_add (m t : ℕ) : baseError (m + t) = baseError m * (1 / 4 : ℝ) ^ t := by
  unfold baseError
  have hidx : 2 * (m + t) + 1 = (2 * m + 1) + 2 * t := by omega
  rw [hidx, pow_add, pow_mul, div_pow]
  norm_num
  field_simp

theorem sum_scheduled_error_le (m J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 2 * baseError m := by
  simp only [PrimeDensityBlocks.reverseOrder, baseError_add, ← Finset.mul_sum]
  rw [Finset.sum_flip]
  have hgeom : (∑ j ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ j) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      _ ≤ _ := sum_geometric_two_le _
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hgeom (baseError_nonneg m)

theorem six_baseError_le_exp (m : ℕ) (hm : 20000 ≤ m) :
    6 * baseError m ≤ Real.exp (-(m : ℝ) / 2) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hmR : (20000 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (2 : ℝ) ^ (2 * m + 1) = Real.exp (((2 * m + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsix : (6 : ℝ) ≤ Real.exp 5 := by
    have h := Real.add_one_le_exp 5
    norm_num at h
    exact h
  unfold baseError
  calc
    6 * (Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)) ≤
        Real.exp 5 * (Real.exp (5 * 1532) / (2 : ℝ) ^ (2 * m + 1)) :=
      mul_le_mul_of_nonneg_right hsix (by positivity)
    _ = Real.exp (5 + 5 * 1532 - ((2 * m + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [← mul_div_assoc, ← Real.exp_add, hpow, ← Real.exp_sub]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (2 * m + 1))
      push_cast at hmul ⊢
      nlinarith

theorem scheduled_global_error_le_exp (m J : ℕ) (hm : 20000 ≤ m) :
    (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) *
      Real.exp (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤
      Real.exp (-(m : ℝ) / 2) := by
  have hS := sum_scheduled_error_le m J
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j) :=
    Finset.sum_nonneg fun _ _ => baseError_nonneg _
  have hb := six_baseError_le_exp m hm
  have he1 : Real.exp (-(m : ℝ) / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hS1 : (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 1 := by
    nlinarith [baseError_nonneg m]
  have hexp : Real.exp (∑ j ∈ Finset.range (J + 1), baseError (PrimeDensityBlocks.reverseOrder m J j)) ≤ 3 :=
    (Real.exp_le_exp.mpr hS1).trans Real.exp_one_lt_three.le
  calc
    _ ≤ (2 * baseError m) * 3 := mul_le_mul hS hexp (Real.exp_pos _).le (mul_nonneg (by norm_num) (baseError_nonneg m))
    _ = 6 * baseError m := by ring
    _ ≤ _ := hb

noncomputable def blockEuler (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ p ∈ PrimeDensityBlocks.primeBlock P j, (1 - g p)

noncomputable def blockUpperDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  BonferroniDensity.densityPolynomial (2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j)
    (PrimeDensityBlocks.primeBlock P j) g

noncomputable def blockOverflowDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  BonferroniDensity.elementarySum (PrimeDensityBlocks.primeBlock P j) g
    (2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j + 1)

theorem actual_local_density_inputs (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ)
    (hprime : ∀ p ∈ P, p.Prime) (hg0 : ∀ p ∈ P, 0 ≤ g p)
    (hdim : ∀ p ∈ P, g p ≤ 2 / p) (htwo : 2 ∈ P → g 2 ≤ 1 / 2) (j : ℕ) :
    0 < blockEuler P g j ∧
      blockEuler P g j ≤ blockUpperDensity V m P g j ∧
      blockUpperDensity V m P g j ≤
        (1 + baseError (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j)) * blockEuler P g j ∧
      0 ≤ blockOverflowDensity V m P g j ∧
      blockOverflowDensity V m P g j ≤
        baseError (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j) * blockEuler P g j := by
  let Q := PrimeDensityBlocks.primeBlock P j
  let t := PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j
  have hQ0 : ∀ p ∈ Q, 0 ≤ g p := fun p hp => hg0 p (Finset.mem_inter.mp hp).1
  have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
  have hQ2 : ∀ p ∈ Q, g p ≤ 2 / 3 := fun p hp => hcap p (Finset.mem_inter.mp hp).1
  have hsum : (∑ p ∈ Q, g p) ≤ 1532 := PrimeDensityBlocks.primeBlock_density_sum_le P j g hdim
  have heuler := BonferroniDensity.exp_neg_three_mul_le_eulerProduct Q g hQ0 hQ2 hsum
  have hpos : 0 < ∏ p ∈ Q, (1 - g p) := (Real.exp_pos _).trans_le heuler
  have hrel := BonferroniDensity.densityPolynomial_relative_error Q g hQ0 hQ2 (by norm_num) hsum t
  have hbound := BonferroniDensity.densityPolynomial_bounds Q g hQ0 (fun p hp => by linarith [hQ2 p hp]) t
  have htail := BonferroniDensity.relative_elementarySum_le_exponential Q g hQ0 hQ2 (by norm_num) hsum (2 * t + 1)
  refine ⟨hpos, hbound.2, ?_, BonferroniDensity.elementarySum_nonneg Q g hQ0 _, ?_⟩
  · change BonferroniDensity.densityPolynomial (2 * t) Q g ≤ (1 + baseError t) * (∏ p ∈ Q, (1 - g p))
    apply (div_le_iff₀ hpos).mp
    have h := (abs_le.mp hrel.1).2
    change BonferroniDensity.densityPolynomial (2 * t) Q g / (∏ p ∈ Q, (1 - g p)) - 1 ≤ baseError t at h
    linarith
  · exact (div_le_iff₀ hpos).mp htail

noncomputable def actualUpperDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ T ∈ P.powerset,
    DisjointBlockExpansion.upperCoefficient (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
      (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)) T * ∏ p ∈ T, g p

noncomputable def actualLowerDensity (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ T ∈ P.powerset, PrimeDensityBlocks.actualLowerCoefficient V m P T * ∏ p ∈ T, g p

theorem actual_global_density_error (V m : ℕ) (P : Finset ℕ) (g : ℕ → ℝ)
    (hm : 20000 ≤ m) (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |actualUpperDensity V m P g / (∏ p ∈ P, (1 - g p)) - 1| ≤ Real.exp (-(m : ℝ) / 2) ∧
      |actualLowerDensity V m P g / (∏ p ∈ P, (1 - g p)) - 1| ≤ Real.exp (-(m : ℝ) / 2) := by
  let B := PrimeDensityBlocks.blockIndices V
  let blocks := PrimeDensityBlocks.primeBlock P
  let orders := PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)
  have hdis := PrimeDensityBlocks.primeBlock_pairwise V P
  have hunion := PrimeDensityBlocks.primeBlock_union V P hprime hsize
  have hloc := actual_local_density_inputs V m P g hprime hg0 hdim htwo
  have hglob := global_relative_error B (blockEuler P g) (blockUpperDensity V m P g)
    (blockOverflowDensity V m P g) (fun j => baseError (orders j))
    (fun j _ => (hloc j).1) (fun j _ => baseError_nonneg _) (fun j _ => (hloc j).2.1)
    (fun j _ => (hloc j).2.2.1) (fun j _ => (hloc j).2.2.2.1) (fun j _ => (hloc j).2.2.2.2)
  have hError := scheduled_global_error_le_exp m (PrimeDensityBlocks.lastBlock V) hm
  have hEuler : (∏ j ∈ B, blockEuler P g j) = ∏ p ∈ P, (1 - g p) := by
    change (∏ j ∈ B, ∏ p ∈ blocks j, (1 - g p)) = _
    rw [← Finset.prod_biUnion hdis, hunion]
  have hUpper : actualUpperDensity V m P g = ∏ j ∈ B, blockUpperDensity V m P g j := by
    have h := DisjointBlockExpansion.upperCoefficient_density B blocks hdis orders g
    rw [hunion] at h
    exact h
  have hLower : actualLowerDensity V m P g =
      (∏ j ∈ B, blockUpperDensity V m P g j) -
        ∑ j ∈ B, blockOverflowDensity V m P g j * ∏ i ∈ B.erase j, blockUpperDensity V m P g i := by
    have h := DisjointBlockExpansion.lowerCoefficient_density B blocks hdis orders g
    rw [hunion] at h
    exact h
  rw [hUpper, hLower, ← hEuler]
  exact ⟨hglob.1.trans hError, hglob.2.trans hError⟩

noncomputable def actualUpperCoefficient (V m : ℕ) (P : Finset ℕ) (T : Finset ℕ) : ℝ :=
  DisjointBlockExpansion.upperCoefficient (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
    (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V)) T

theorem actualUpperCoefficient_support (V m : ℕ) (P : Finset ℕ) (hV : 2 ≤ V)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    {T : Finset ℕ} (hT : T ⊆ P) (hc : actualUpperCoefficient V m P T ≠ 0) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ V ^ (12 * (m + 1)) := by
  have hTu : T ⊆ (PrimeDensityBlocks.blockIndices V).biUnion (PrimeDensityBlocks.primeBlock P) := by
    simpa only [PrimeDensityBlocks.primeBlock_union V P hprime hsize] using hT
  have hbound := DisjointBlockExpansion.prime_product_support (PrimeDensityBlocks.blockIndices V)
    (PrimeDensityBlocks.primeBlock P) (PrimeDensityBlocks.primeBlock_pairwise V P)
    (fun j => 2 * PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V) j + 1)
    (fun j => 2 ^ (2 ^ (j + 1))) (fun j _ => Nat.one_le_pow _ _ (by norm_num))
    (fun j _ p hp => hprime p (Finset.mem_inter.mp hp).1)
    (fun j _ p hp => (PrimeDensityBlocks.mem_geometricPrimes.mp (Finset.mem_inter.mp hp).2).2.1.le)
    hTu (fun j hj => (DisjointBlockExpansion.upperCoefficient_card hc j hj).trans (Nat.le_succ _))
  exact ⟨hbound.1, hbound.2.trans (PrimeDensityBlocks.supportHeight_product_le V m hV)⟩

def levelSubsets (P : Finset ℕ) (L : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun T => (∏ p ∈ T, p) ≤ L

theorem coefficient_remainder_level_bound (P : Finset ℕ) (L : ℕ) (coeff E : Finset ℕ → ℝ)
    (hc : ∀ T ∈ P.powerset, |coeff T| ≤ 1)
    (hlevel : ∀ T ∈ P.powerset, coeff T ≠ 0 → (∏ p ∈ T, p) ≤ L) :
    |∑ T ∈ P.powerset, coeff T * E T| ≤ ∑ T ∈ levelSubsets P L, |E T| := by
  classical
  apply (DisjointBlockExpansion.supported_remainder_bound P coeff E hc).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨hTP, hnz⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTP, hlevel T hTP hnz⟩
  · intro T _ _
    exact abs_nonneg _

theorem additive_bounds_of_relative {D E ε : ℝ} (hE : 0 < E) (h : |D / E - 1| ≤ ε) :
    E - E * ε ≤ D ∧ D ≤ E + E * ε := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hDlo : (1 - ε) * E ≤ D := (le_div_iff₀ hE).mp (by linarith)
  have hDhi : D ≤ (1 + ε) * E := (div_le_iff₀ hE).mp (by linarith)
  constructor <;> nlinarith

theorem finite_fundamental_lemma {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (V m : ℕ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hV : 2 ≤ V) (hm : 20000 ≤ m) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-(m : ℝ) / 2) +
        ∑ T ∈ levelSubsets P (V ^ (12 * (m + 1))),
          |BonferroniBlocks.intersectionRemainder C weight hit X g T| := by
  let cU := actualUpperCoefficient V m P
  let cL := PrimeDensityBlocks.actualLowerCoefficient V m P
  let E := BonferroniBlocks.intersectionRemainder C weight hit X g
  have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
  have hEuler : 0 < ∏ p ∈ P, (1 - g p) := Finset.prod_pos (fun p hp => by linarith [hcap p hp])
  have hDensity := actual_global_density_error V m P g hm hprime hsize hg0 hdim htwo
  have hUmain := additive_bounds_of_relative hEuler hDensity.1
  have hLmain := additive_bounds_of_relative hEuler hDensity.2
  have hRU := coefficient_remainder_level_bound P (V ^ (12 * (m + 1))) cU E
    (fun T _ => DisjointBlockExpansion.upperCoefficient_abs_le _ _ _ _)
    (fun T hT hnz => (actualUpperCoefficient_support V m P hV hprime hsize
      (Finset.mem_powerset.mp hT) hnz).2)
  have hRL := coefficient_remainder_level_bound P (V ^ (12 * (m + 1))) cL E
    (fun T _ => DisjointBlockExpansion.lowerCoefficient_abs_le _ _ _ _)
    (fun T hT hnz => (PrimeDensityBlocks.actualLowerCoefficient_support V m P hV hprime hsize
      (Finset.mem_powerset.mp hT) hnz).2)
  have hUdecomp := DisjointBlockExpansion.global_main_remainder C weight hit P cU X g
  have hLdecomp := DisjointBlockExpansion.global_main_remainder C weight hit P cL X g
  have hcounts := DisjointBlockExpansion.weighted_global_coefficient_bounds C weight hweight hit
    (PrimeDensityBlocks.blockIndices V) (PrimeDensityBlocks.primeBlock P)
    (PrimeDensityBlocks.primeBlock_pairwise V P)
    (PrimeDensityBlocks.reverseOrder m (PrimeDensityBlocks.lastBlock V))
  rw [PrimeDensityBlocks.primeBlock_union V P hprime hsize] at hcounts
  change (∑ T ∈ P.powerset, cL T * BonferroniBlocks.intersectionMass C weight hit T) ≤ _ ∧
    _ ≤ (∑ T ∈ P.powerset, cU T * BonferroniBlocks.intersectionMass C weight hit T) at hcounts
  rw [hUdecomp, hLdecomp] at hcounts
  change X * actualLowerDensity V m P g + (∑ T ∈ P.powerset, cL T * E T) ≤ _ ∧
    _ ≤ X * actualUpperDensity V m P g + (∑ T ∈ P.powerset, cU T * E T) at hcounts
  have hLo := mul_le_mul_of_nonneg_left hLmain.1 hX
  have hHi := mul_le_mul_of_nonneg_left hUmain.2 hX
  have hRLo := (abs_le.mp hRL).1
  have hRHi := (abs_le.mp hRU).2
  rw [abs_le]
  constructor <;> nlinarith

def levelDivisors (P : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (∏ p ∈ P, p).divisors.filter fun d => d ≤ L

noncomputable def integerRemainder {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (X : ℝ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  BonferroniBlocks.intersectionRemainder C weight hit X g d.primeFactors

theorem remainder_sum_eq_divisors {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hit : ℕ → α → Prop) (X : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (L : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∑ T ∈ levelSubsets P L, |BonferroniBlocks.intersectionRemainder C weight hit X g T|) =
      ∑ d ∈ levelDivisors P L, |integerRemainder C weight hit X g d| := by
  classical
  have hsq : Squarefree (∏ p ∈ P, p) := IntervalBoundingSieve.squarefree_primeSet_product P hprime
  have hPfac : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hprime
  apply Finset.sum_bij (fun T _ => ∏ p ∈ T, p)
  · intro T hT
    obtain ⟨hTP, hTL⟩ := Finset.mem_filter.mp hT
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr
      ⟨Finset.prod_dvd_prod_of_subset T P id (Finset.mem_powerset.mp hTP), hsq.ne_zero⟩, hTL⟩
  · intro T hT U hU hEq
    exact DisjointBlockExpansion.prime_product_injective P hprime
      (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hU).1 hEq
  · intro d hd
    obtain ⟨hdP, hdL⟩ := Finset.mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hdP
    have hdsq := hsq.squarefree_of_dvd hdiv
    have hsub : d.primeFactors ⊆ P := by
      rw [← hPfac]
      exact Nat.primeFactors_mono hdiv hsq.ne_zero
    have hprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hdsq
    exact ⟨d.primeFactors, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub, by simpa only [hprod] using hdL⟩, hprod⟩
  · intro T hT
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hfac : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod (fun p hp => hprime p (hTP hp))
    simp only [integerRemainder, hfac]

theorem finite_fundamental_integer_level {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (V m : ℕ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hV : 2 ≤ V) (hm : 20000 ≤ m) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-(m : ℝ) / 2) +
        ∑ d ∈ levelDivisors P (V ^ (12 * (m + 1))), |integerRemainder C weight hit X g d| := by
  have h := finite_fundamental_lemma C weight hweight hit V m P X g hV hm hX hprime hsize hg0 hdim htwo
  rw [remainder_sum_eq_divisors C weight hit X g P _ hprime] at h
  exact h

theorem fundamental_integer_parameter {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (V s : ℕ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hV : 2 ≤ V) (hs : 240012 ≤ s) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ V)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-(s : ℝ) / 48) +
        ∑ d ∈ levelDivisors P (V ^ s), |integerRemainder C weight hit X g d| := by
  let m := s / 12 - 1
  have hm : 20000 ≤ m := by dsimp [m]; omega
  have hlevel : 12 * (m + 1) ≤ s := by dsimp [m]; omega
  have hms : s ≤ 24 * m := by dsimp [m]; omega
  have h := finite_fundamental_integer_level C weight hweight hit V m P X g hV hm hX hprime hsize hg0 hdim htwo
  apply h.trans
  apply add_le_add
  · have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
    have hEuler : 0 ≤ ∏ p ∈ P, (1 - g p) := Finset.prod_nonneg (fun p hp => by linarith [hcap p hp])
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hX hEuler)
    apply Real.exp_le_exp.mpr
    have hmsR : (s : ℝ) ≤ 24 * (m : ℝ) := by exact_mod_cast hms
    linarith
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdP, hdL⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdP, hdL.trans (Nat.pow_le_pow_right (by omega) hlevel)⟩
    · intro d _ _
      exact abs_nonneg _

end NumberTheoryLean.FundamentalBlockEstimate

end

end J970

end OAI
end U43_1

section U43_2
namespace OAI

namespace TwoPointCorrelations

open Complex Erdos970

lemma modFive_perron_normalization : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ ≤ 1 := by
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
  exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp

theorem modFive_smoothed_contour_bound : ∃ a C D : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧ 0 < D ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T x δ : ℝ,
      2 ≤ T → 1 ≤ x → 0 < δ → δ ≤ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveSmoothedPsi χ x‖ ≤
        4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
          4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 +
          2 * (1 / δ + D) * x ^ (1 + δ) / T := by
  obtain ⟨a, C, ha, ha4, hC, hfinite⟩ := modFive_finite_perron_shift
  obtain ⟨D, hD, htail⟩ := modFive_perron_tail_bound
  refine ⟨a, C, D, ha, ha4, hC, hD, ?_⟩
  intro χ hχ T x δ hT hx hδ hδ1 hxnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hH : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hleft : 1 - a / Real.log (T + 2) ≤ 1 + δ := by
    have hd := div_nonneg ha.le hH.le
    linarith
  have hfin := hfinite χ hχ T x (1 + δ) hT hx hleft (by linarith)
  have hta := htail χ hχ δ x T hδ hxpos (by linarith)
  have hlength : 1 + δ - (1 - a / Real.log (T + 2)) ≤ 2 := by
    have hlog : 1 / 2 ≤ Real.log (T + 2) := by
      simpa only [abs_of_nonneg (by linarith : 0 ≤ T)] using modFive_log_height_ge_half T
    have hdiv : a / Real.log (T + 2) ≤ 1 := (div_le_one hH).mpr (by linarith)
    linarith
  have hfin' : ‖VIntegral (modFivePerronIntegrand χ x) (1 + δ) (-T) T‖ ≤
      4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
        4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 := by
    apply hfin.trans
    apply add_le_add le_rfl
    calc
      _ ≤ 2 * 2 * (C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlength (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hvert : ‖VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ ≤
      ‖VIntegral (modFivePerronIntegrand χ x) (1 + δ) (-T) T‖ +
        2 * (1 / δ + D) * x ^ (1 + δ) / T := by
    exact (norm_le_insert' _ _).trans (add_le_add le_rfl hta)
  rw [modFiveSmoothedPsi_perron χ hxpos (by linarith : 1 < 1 + δ) hxnat]
  change ‖(1 / (2 * Real.pi * Complex.I)) •
    VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖VerticalIntegral (modFivePerronIntegrand χ x) (1 + δ)‖ :=
      (mul_le_mul_of_nonneg_right modFive_perron_normalization (norm_nonneg _)).trans_eq
        (one_mul _)
    _ ≤ _ := hvert.trans (add_le_add hfin' le_rfl)

end TwoPointCorrelations

end OAI
end U43_2

section U43_3
namespace OAI

namespace TwoPointCorrelations

def halaszIterationRootThreshold (R₀ k : ℕ) : ℕ := R₀+(2*(k^2*k)+1)^2+k+2

def halaszIterationThreshold (R₀ k : ℕ) : ℕ :=
  (halaszIterationRootThreshold R₀ k)^k+(4*k^2)^2+2^k+1

lemma halasz_iteration_threshold_pos (R₀ k : ℕ) : 0<halaszIterationThreshold R₀ k := by
  unfold halaszIterationThreshold
  exact Nat.zero_lt_succ _

lemma halasz_iteration_scale {R₀ k N : ℕ} (hk : 2≤k)
    (hN : halaszIterationThreshold R₀ k<N) :
    2^k≤N ∧ (4*(k:ℝ)^2)^2<(N:ℝ) ∧ R₀≤halaszRootScale N k ∧
      (2*(k^2*k)+1)^2≤halaszRootScale N k ∧ k<halaszRootScale N k := by
  have hparts : (halaszIterationRootThreshold R₀ k)^k<N ∧
      (4*k^2)^2<N ∧ 2^k<N := by
    unfold halaszIterationThreshold at hN
    generalize (halaszIterationRootThreshold R₀ k)^k=a at *
    generalize (4*k^2)^2=b at *
    generalize 2^k=c at *
    omega
  have hsmall := hparts.2.1
  have htwo := hparts.2.2.le
  have hT := hparts.1.le
  have hroot := halasz_root_scale_large (by omega : 0<k) hT
  have hR0 : R₀≤halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  have hm : (2*(k^2*k)+1)^2≤halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  have hkt : k<halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  exact ⟨htwo,by exact_mod_cast hsmall,hR0.trans hroot.le,hm.trans hroot.le,hkt.trans hroot⟩

end TwoPointCorrelations

end OAI
end U43_3

section U43_4
namespace OAI

namespace TwoPointCorrelations

def halaszStepExponent (s k : ℕ) : ℕ := 2*s+k*(k-1)/2

theorem halasz_normalize_classical_bound {s k N R : ℕ} {A e : ℝ}
    (hN : 0<N) (hR : 0<R) (hRN : R≤N)
    (hroot : (R:ℝ)≤2*(N:ℝ)^(1/(k:ℝ))) (hA : 0≤A)
    (he : 0≤e) (hea : e≤(halaszStepExponent s k:ℝ))
    (hshort : (halaszVinogradovCount s k (N/R+1):ℝ)≤A*((N/R+1:ℕ):ℝ)^e)
    (hstep : halaszVinogradovCount (k+s) k N ≤
      2*(2*(k^2*k)+1)*((16*R)^(2*s)*((k^k*(16*R)^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/R+1))))) :
    (halaszVinogradovCount (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent s k)))*
        (N:ℝ)^((k:ℝ)+e+((halaszStepExponent s k:ℝ)-e)/(k:ℝ)) := by
  let a := halaszStepExponent s k
  let C : ℝ := 2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a
  have hC : 0≤C := by dsimp [C]; positivity
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hR0 : (0:ℝ)<R := by exact_mod_cast hR
  have hnat : halaszVinogradovCount (k+s) k N ≤
      (2*(2*(k^2*k)+1)*k^k*16^a)*R^a*N^k*halaszVinogradovCount s k (N/R+1) := by
    convert hstep using 1
    simp only [a,halaszStepExponent,pow_add,mul_pow]
    ring
  have hreal : (halaszVinogradovCount (k+s) k N:ℝ) ≤
      C*(R:ℝ)^a*(N:ℝ)^k*(halaszVinogradovCount s k (N/R+1):ℝ) := by
    dsimp only [C]
    exact_mod_cast hnat
  have hscale := halasz_scale_factor hN0 hR0 (by positivity : (0:ℝ)≤(N/R+1:ℕ))
    he hea (halasz_division_endpoint hR hRN) hroot
  rw [Real.rpow_natCast] at hscale
  have hmul := mul_le_mul_of_nonneg_left hscale (mul_nonneg hA hC)
  have h32 : (16:ℝ)^a*2^a=(32:ℝ)^a := by rw [← mul_pow]; norm_num
  calc
    (halaszVinogradovCount (k+s) k N:ℝ)
        ≤ C*(R:ℝ)^a*(N:ℝ)^k*(A*((N/R+1:ℕ):ℝ)^e) :=
      hreal.trans (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = (A*C)*((R:ℝ)^a*(N:ℝ)^k*((N/R+1:ℕ):ℝ)^e) := by ring
    _ ≤ (A*C)*(2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) := by
      simpa only [Real.rpow_natCast] using hmul
    _ = _ := by
      dsimp only [C]
      rw [show A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a)*
          (2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) =
          (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k)*(16^a*2^a))*
            (N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ)) by ring,h32]
      dsimp only [a]
      ring

theorem halasz_normalized_classical_step : ∃ R₀ : ℕ, ∀ s k N : ℕ, ∀ A e : ℝ,
    0<s → 2≤k → 2^k≤N → (4*(k:ℝ)^2)^2<(N:ℝ) →
    R₀≤halaszRootScale N k → (2*(k^2*k)+1)^2≤halaszRootScale N k →
    k<halaszRootScale N k → 0≤A → 0≤e → e≤(halaszStepExponent s k:ℝ) →
    ((halaszVinogradovCount s k (N/halaszRootScale N k+1):ℝ)≤
      A*((N/halaszRootScale N k+1:ℕ):ℝ)^e) →
    (halaszVinogradovCount (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent s k)))*
        (N:ℝ)^((k:ℝ)+e+((halaszStepExponent s k:ℝ)-e)/(k:ℝ)) := by
  obtain ⟨R₀,hstep⟩ := halasz_classical_step
  refine ⟨R₀,?_⟩
  intro s k N A e hs hk hN hsize hR0 hmany hkR hA he hea hshort
  have hN0 : 0<N := (pow_pos (by omega : 0<(2:ℕ)) k).trans_le hN
  have h := hstep s k N (halaszRootScale N k) hs hk hsize hkR
    (halasz_root_scale_lt (by omega)) hR0 hmany
  exact halasz_normalize_classical_bound hN0 (halasz_root_scale_pos N k)
    (halasz_root_scale_le_endpoint hk hN) (halasz_root_scale_upper (by omega)) hA he hea hshort h

end TwoPointCorrelations

end OAI
end U43_4

section U43_5
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

noncomputable def mrtDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) f

lemma mrtDiskZeros_finite (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) : (mrtDiskZeros f).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num) f hf
  exact ⟨0, by simp, by rw [h0]; exact one_ne_zero⟩

private lemma mrt_disk_factorization (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ → ℂ, ∀ ρ ∈ mrtDiskZeros f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ mrtDiskZeros f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ mrtDiskZeros f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [h0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hfactor ρ), fun ρ hρ =>
    ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩⟩

theorem mrt_disk_logderiv (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0) :
    ‖deriv f z / f z -
      ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      mrtCharacterLogDerivativeConstant * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f :=
    ⟨by simpa using hz, fun h => hn h.2⟩
  have h := Erdos970.final_ineq1 (Real.exp B) (Real.one_lt_exp_iff.mpr hB)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf h0 (mrtDiskZeros_finite f hf h0) hg hbound z hz'
  simpa only [mrtDiskZeros, Real.log_exp, mrtCharacterLogDerivativeConstant] using h

theorem mrt_disk_zero_count (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B) :
    (∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      ((analyticOrderAt f ρ).toNat : ℝ)) ≤
      (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have h := Erdos970.lem_sum_m_rho_bound (Real.exp B) (15 / 16) (7 / 8)
    (Real.one_lt_exp_iff.mpr hB) (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [h0]; exact one_ne_zero) h0 (mrtDiskZeros_finite f hf h0) g (fun z hz => hbound z (by simpa using hz)) hg
  simpa only [mrtDiskZeros, Real.log_exp] using h

theorem mrt_disk_logderiv_norm (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros f, η ≤ ‖z - ρ‖) :
    ‖deriv f z / f z‖ ≤
      (mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B := by
  let S := (mrtDiskZeros_finite f hf h0).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt f ρ).toNat
  have hs : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hc := div_le_div_of_nonneg_right (mrt_disk_zero_count f hf h0 hB hbound) hη.le
  have he := mrt_disk_logderiv f hf h0 hB hbound hz hn
  have ht := norm_add_le
    (deriv f z / f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at ht
  calc
    _ ≤ mrtCharacterLogDerivativeConstant * B +
        ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B) / η :=
      ht.trans (add_le_add he (hs.trans hc))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U43_5

section U43_6
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma mrt_character_principal_neg_logderiv_re {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s).re ≤
        (-deriv riemannZeta s / riemannZeta s).re + Real.log (q : ℝ) := by
  have h := (Complex.abs_re_le_norm _).trans (mrt_principal_logderiv_error (q := q) hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).1
  simp only [logDeriv_apply] at this
  simp only [neg_div, Complex.neg_re]
  linarith

lemma mrt_character_square_logderiv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (t delta : ℝ),
      2 < |t| → 0 < delta → delta < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * mrtCharacterHeight q t := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  have hZ0 : 0 < Z := zero_lt_one.trans hZ
  refine ⟨2 * C + Z + 1, by linarith, ?_⟩
  intro q _ χ t delta ht hd hd1
  have hH : 0 < mrtCharacterHeight q t := mrt_character_height_pos q t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + delta : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := mrt_character_principal_neg_logderiv_re (q := q) hs
    have hz := hzeta t ht delta ⟨hd, hd1⟩
    have hpoint : s = (1 : ℂ) + (delta : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have hz' := mul_le_mul_of_nonneg_left (mrt_character_height_ge q t) hZ0.le
    have hq := mrt_character_log_modulus_le_height q t
    change _ ≤ (2 * C + Z + 1) * mrtCharacterHeight q t
    linarith [mul_pos hC hH]
  · have hc := (hchar q (χ ^ 2) hχ (2 * t) (1 + delta)
      (by linarith) (by linarith)).1
    have hm := mul_le_mul_of_nonneg_left (mrt_character_height_double q t) hC.le
    linarith [mul_pos hZ0 hH]

lemma mrt_character_zero_free_arithmetic {D H delta eps : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hd : delta = 1 / (10 * D * H))
    (he : 0 ≤ eps) (heu : eps ≤ delta / 4) :
    3 / delta + D * H - 4 / (delta + eps) < 0 := by
  have hdp : 0 < delta := by rw [hd]; positivity
  have hde : 0 < delta + eps := by linarith
  have hinv : 16 / (5 * delta) ≤ 4 / (delta + eps) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * delta) hde).mpr
    nlinarith
  have heq : 3 / delta + D * H - 16 / (5 * delta) = -(D * H) := by
    rw [hd]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / delta + D * H - 4 / (delta + eps) ≤
      3 / delta + D * H - 16 / (5 * delta) := by linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))

theorem mrt_character_nonprincipal_high_zero_free : ∃ c : ℝ, 0 < c ∧
    ∃ T : ℝ, 2 < T ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (t beta : ℝ), T ≤ |t| →
      1 - c / mrtCharacterHeight q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨S, hS, hsquare⟩ := mrt_character_square_logderiv_bound
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / delta0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / delta0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro q _ χ hχ t beta ht hbeta hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := mrtCharacterHeight q t
  have hHlarge : 1 + b / delta0 < H := by
    apply lt_of_lt_of_le _ (mrt_character_height_ge q t)
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hd0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hd0).mp (show b / delta0 < H by linarith)
    simpa only [mul_comm] using hm
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs := hsquare q χ t delta ht2 hd hd1
  have hz := hzeta delta hd hdelta0
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * mrtCharacterHeight q t - 1 / (delta + eps)) +
        S * mrtCharacterHeight q t =
        3 / delta + (3 * Z + (4 * C + S) * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (mrt_character_zero_free_arithmetic hD hH hdeq he heu)

end TwoPointCorrelations

end OAI
end U43_6

section U43_7
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem minor_arc_typical_short_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ {ι : Type*} (I : Finset ι) (P : ι → Finset ℕ),
      (∀ i ∈ I, ∀ p ∈ P i, p.Prime) → Set.PairwiseDisjoint (I : Set ι) P →
      ∀ i ∈ I, ∀ (X H : ℕ), 2 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → 1 ≤ Real.log (Real.log (H : ℝ)) →
      (∀ p ∈ P i, p ≠ 2 ∧ 2 * R₀ ≤ p ∧
        2 * (Real.log (H : ℝ)) ^ 5 ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5) →
      ∀ (F : ℕ → ℂ), Multiplicative F → OneBounded F →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      (Real.log (H : ℝ)) ^ 5 ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 5 →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      shortExponentialIntegral (mrtTypicalCoefficient I P F) X H α ≤
        C * (X : ℝ) * H * Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) := by
  obtain ⟨C, hC, R₀, hbound⟩ := minor_arc_typical_prime_range_saving
  refine ⟨C + 12, by positivity, R₀, ?_⟩
  intro ι I P hP hdis i hi X H hH hHX hlogH hloglog hrange F hF hFb
    r q hq hWq hqH α hcop happ
  have ht := hbound I P hP hdis i hi X H hH hHX hlogH hloglog hrange
    F hF hFb r q hq hWq hqH α hcop happ
  have hW : 1 ≤ (Real.log (H : ℝ)) ^ 5 := one_le_pow₀ hlogH
  have hr : ∀ p ∈ P i, (Real.log (H : ℝ)) ^ 5 ≤ (p : ℝ) ∧ p ≤ H := by
    intro p hp
    have hlow := (hrange p hp).2.2.1
    have hhigh := (hrange p hp).2.2.2
    refine ⟨by linarith, ?_⟩
    have hh : (p : ℝ) ≤ H := hhigh.trans (div_le_self (Nat.cast_nonneg H) hW)
    exact_mod_cast hh
  have he := minor_arc_square_log_error (P i) X H hHX hlogH hloglog hr
  apply ht.trans
  convert add_le_add (le_refl (C * (X : ℝ) * H * Real.log (Real.log (H : ℝ)) /
    Real.log (H : ℝ))) he using 1
  ring

end TwoPointCorrelations

end OAI
end U43_7

section U43_8
namespace OAI

namespace J970

section

namespace ErdosVarianceMoments
open scoped Classical
open scoped Classical

theorem prime_residue_choices_card (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    [NeZero (∏ p ∈ P,p)] (E : ∀ p : ℕ,Finset (ZMod p)) :
    (Finset.univ.filter (fun r : ZMod (∏ p ∈ P,p) => ∀ p ∈ P,(r.val : ZMod p) ∈ E p)).card =
      ∏ p ∈ P,(E p).card := by
  have hcop : Pairwise (fun i j : P => Nat.Coprime i.val j.val) := by
    intro i j hij
    exact (Nat.coprime_primes (hP i i.property) (hP j j.property)).mpr
      (fun he => hij (Subtype.ext he))
  have he : (∏ i : P,(i : ℕ)) = ∏ p ∈ P,p := Finset.prod_coe_sort P (fun p => p)
  let : NeZero (∏ i : P,(i : ℕ)) := ⟨by rw [he];exact NeZero.ne _⟩
  have hc := literal_residue_choices_card (fun i : P => (i : ℕ)) hcop (fun i => E i)
  have hn := (canonical_filter_card (∏ i : P,(i : ℕ))
    (fun n => ∀ i : P,(n : ZMod i.val) ∈ E i.val)).symm.trans hc
  calc
    _ = ((Finset.range (∏ p ∈ P,p)).filter (fun n => ∀ p ∈ P,(n : ZMod p) ∈ E p)).card :=
      canonical_filter_card _ _
    _ = _ := by
      simpa only [he,Finset.prod_coe_sort P (fun p => (E p).card),Subtype.forall] using hn

theorem prime_unit_avoidance_card (P S : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    [NeZero (∏ p ∈ P,p)] (u : ∀ p : ℕ,(ZMod p)ˣ) (c : ∀ p : ℕ,ZMod p) :
    (Finset.univ.filter (fun r : ZMod (∏ p ∈ P,p) =>
      ∀ p ∈ P,∀ j ∈ S,(r.val : ZMod p)+(u p : ZMod p)*(j : ZMod p) ≠ c p)).card =
      ∏ p ∈ P,(p-(positionResidues S p).card) := by
  let E (p : ℕ) : Finset (ZMod p) :=
    if hp : p = 0 then ∅ else @allowedClasses S p ⟨hp⟩ (u p) (c p)
  have hmem (p : ℕ) (hp : p ∈ P) (x : ZMod p) :
      x ∈ E p ↔ ∀ j ∈ S,x+(u p : ZMod p)*(j : ZMod p) ≠ c p := by
    have hn := (hP p hp).ne_zero
    let : NeZero p := ⟨hn⟩
    simp only [E,dite_eq_right hn,mem_allowedClasses]
  have hcard (p : ℕ) (hp : p ∈ P) : (E p).card = p-(positionResidues S p).card := by
    have hn := (hP p hp).ne_zero
    let : NeZero p := ⟨hn⟩
    simp only [E,dite_eq_right hn,allowedClasses_card]
  have hf : Finset.univ.filter (fun r : ZMod (∏ p ∈ P,p) =>
      ∀ p ∈ P,∀ j ∈ S,(r.val : ZMod p)+(u p : ZMod p)*(j : ZMod p) ≠ c p) =
      Finset.univ.filter (fun r : ZMod (∏ p ∈ P,p) => ∀ p ∈ P,(r.val : ZMod p) ∈ E p) := by
    apply Finset.filter_congr
    intro r _hr
    exact forall_congr' (fun p => forall_congr' (fun hp => (hmem p hp _).symm))
  rw [hf,prime_residue_choices_card P hP E]
  exact Finset.prod_congr rfl hcard

theorem product_allowed_eq_density (P S : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    ((∏ p ∈ P,(p-(positionResidues S p).card) : ℕ) : ℝ) =
      ((∏ p ∈ P,p : ℕ) : ℝ)*jointDensity P S := by
  rw [Nat.cast_prod,Nat.cast_prod,jointDensity,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  let : NeZero p := ⟨(hP p hp).ne_zero⟩
  have hle := positionResidues_le_modulus S p
  rw [Nat.cast_sub hle,positionDensity]
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  field_simp

end ErdosVarianceMoments

end

section

namespace ErdosVarianceMoments
open scoped Classical
open scoped Classical

noncomputable def primeResidueSet (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (E : ∀ p : ℕ,Finset (ZMod p)) : Finset (ZMod (∏ p ∈ P,p)) := by
  letI : NeZero (∏ p ∈ P,p) := ⟨(Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'⟩
  exact Finset.univ.filter (fun r => ∀ p ∈ P,(r.val : ZMod p) ∈ E p)

theorem primeResidueSet_card (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (E : ∀ p : ℕ,Finset (ZMod p)) :
    (primeResidueSet P hP E).card = ∏ p ∈ P,(E p).card := by
  let : NeZero (∏ p ∈ P,p) := ⟨(Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'⟩
  exact prime_residue_choices_card P hP E

theorem cast_int_residue (M t : ℕ) [NeZero M] (htM : t ∣ M) (n : ℤ) :
    (((n : ZMod M).val : ℕ) : ZMod t) = (n : ZMod t) := by
  have hh := congrArg (ZMod.castHom htM (ZMod t)) (ZMod.natCast_zmod_val (n : ZMod M))
  simpa only [map_natCast,map_intCast] using hh

theorem int_mem_primeResidueSet (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (E : ∀ p : ℕ,Finset (ZMod p)) (n : ℤ) :
    (n : ZMod (∏ p ∈ P,p)) ∈ primeResidueSet P hP E ↔ ∀ p ∈ P,(n : ZMod p) ∈ E p := by
  let : NeZero (∏ p ∈ P,p) := ⟨(Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'⟩
  change ((n : ZMod (∏ p ∈ P,p)) ∈ Finset.univ.filter (fun r => ∀ p ∈ P,(r.val : ZMod p) ∈ E p)) ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact forall_congr' (fun p => forall_congr' (fun hp => by
    rw [cast_int_residue _ p (Finset.dvd_prod_of_mem _ hp) n]))

noncomputable def integerPrimeIntersection (H : ℕ) (P : Finset ℕ)
    (E : ∀ p : ℕ,Finset (ZMod p)) (b c : ℝ) : Finset ℤ :=
  (Finset.Ico ⌈b⌉ ⌈c⌉).filter (fun n => H.Coprime n.natAbs ∧ ∀ p ∈ P,(n : ZMod p) ∈ E p)

theorem integerPrimeIntersection_error (H : ℕ) (hH : 0 < H) (P : Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hHP : ∀ p ∈ P,H.Coprime p)
    (E : ∀ p : ℕ,Finset (ZMod p)) (b c : ℝ) (hbc : b ≤ c) :
    |((integerPrimeIntersection H P E b c).card : ℝ)-
      (c-b)*((H.totient : ℝ)/(H : ℝ))*(∏ p ∈ P,((E p).card : ℝ)/(p : ℝ))| ≤
      2*(H.divisors.card : ℝ)*(∏ p ∈ P,((E p).card : ℝ)) := by
  have hL : 0 < ∏ p ∈ P,p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hcop : H.Coprime (∏ p ∈ P,p) := Nat.coprime_prod_right_iff.mpr hHP
  have he : integerPrimeIntersection H P E b c =
      ErdosCoprimeResidueInterval.realCoprimeResidues H (∏ p ∈ P,p) (primeResidueSet P hP E) b c := by
    ext n
    simp only [integerPrimeIntersection,Finset.mem_filter,Finset.mem_Ico,Int.ceil_le,Int.lt_ceil,
      ErdosCoprimeResidueInterval.mem_realCoprimeResidues,int_mem_primeResidueSet,and_assoc]
  rw [he]
  have hh := ErdosCoprimeResidueInterval.real_coprime_residue_count H _ hH hL hcop
    (primeResidueSet P hP E) b c hbc
  simpa only [primeResidueSet_card,Nat.cast_prod,Finset.prod_div_distrib] using hh

end ErdosVarianceMoments

end

section

namespace NumberTheoryLean.RealFundamentalSieve

open scoped BigOperators

noncomputable def levelDivisors (P : Finset ℕ) (v s : ℝ) : Finset ℕ := by
  classical
  exact (∏ p ∈ P, p).divisors.filter fun d => (d : ℝ) ≤ v ^ s

theorem floor_level_le (v s : ℝ) (hv : 1 ≤ v) (hs : 0 ≤ s) :
    (((⌊v⌋₊ ^ ⌊s⌋₊ : ℕ) : ℝ)) ≤ v ^ s := by
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  calc
    (⌊v⌋₊ : ℝ) ^ (⌊s⌋₊ : ℝ) ≤ v ^ (⌊s⌋₊ : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv (Nat.floor_le hs)

theorem fundamental_lemma {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (v s : ℝ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hv : 2 ≤ v) (hs : 480024 ≤ s) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p : ℝ) ≤ v)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-s / 96) +
        ∑ d ∈ levelDivisors P v s, |FundamentalBlockEstimate.integerRemainder C weight hit X g d| := by
  have hv0 : 0 ≤ v := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hV : 2 ≤ ⌊v⌋₊ := (Nat.le_floor_iff hv0).mpr (by exact_mod_cast hv)
  have hS : 240012 ≤ ⌊s⌋₊ := (Nat.le_floor_iff hs0).mpr (by norm_num; linarith)
  have hPsize : ∀ p ∈ P, p ≤ ⌊v⌋₊ := fun p hp => (Nat.le_floor_iff hv0).mpr (hsize p hp)
  have h := FundamentalBlockEstimate.fundamental_integer_parameter C weight hweight hit
    ⌊v⌋₊ ⌊s⌋₊ P X g hV hS hX hprime hPsize hg0 hdim htwo
  apply h.trans
  apply add_le_add
  · have hcap := BonferroniDensity.prime_density_le_two_thirds P g hprime hdim htwo
    have hEuler : 0 ≤ ∏ p ∈ P, (1 - g p) := Finset.prod_nonneg (fun p hp => by linarith [hcap p hp])
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hX hEuler)
    apply Real.exp_le_exp.mpr
    have hfloor := Nat.lt_floor_add_one s
    linarith
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdP, hdL⟩ := Finset.mem_filter.mp hd
      apply Finset.mem_filter.mpr
      refine ⟨hdP, ?_⟩
      have hdLReal : (d : ℝ) ≤ ((⌊v⌋₊ ^ ⌊s⌋₊ : ℕ) : ℝ) := by exact_mod_cast hdL
      exact hdLReal.trans (floor_level_le v s (by linarith) hs0)
    · intro d _ _
      exact abs_nonneg _

end NumberTheoryLean.RealFundamentalSieve

end

section

namespace ErdosVarianceMoments
open NumberTheoryLean
open scoped Classical
open scoped Classical

noncomputable def unitIntervalIntegers (H : ℕ) (b c : ℝ) : Finset ℤ :=
  (Finset.Ico ⌈b⌉ ⌈c⌉).filter (fun n => H.Coprime n.natAbs)

noncomputable def residueDensity (E : ∀ p : ℕ,Finset (ZMod p)) (p : ℕ) : ℝ :=
  ((E p).card : ℝ)/(p : ℝ)

theorem actual_intersection_mass (H : ℕ) (P : Finset ℕ)
    (E : ∀ p : ℕ,Finset (ZMod p)) (b c : ℝ) :
    BonferroniBlocks.intersectionMass (unitIntervalIntegers H b c) (fun _ => 1)
      (fun p n => (n : ZMod p) ∈ E p) P = (integerPrimeIntersection H P E b c).card := by
  have he : integerPrimeIntersection H P E b c =
      (unitIntervalIntegers H b c).filter (fun n => ∀ p ∈ P,(n : ZMod p) ∈ E p) := by
    ext n
    simp only [integerPrimeIntersection,unitIntervalIntegers,Finset.mem_filter,and_assoc]
  rw [he,Finset.card_filter,Nat.cast_sum]
  simp only [BonferroniBlocks.intersectionMass,BonferroniBlocks.intersectionValue,one_mul,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro n _hn
  split_ifs <;> rfl

theorem integerRemainder_bound (H : ℕ) (hH : 0 < H) (P : Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hHP : ∀ p ∈ P,H.Coprime p)
    (E : ∀ p : ℕ,Finset (ZMod p)) (b c : ℝ) (hbc : b ≤ c)
    (d : ℕ) (hd : d ∣ ∏ p ∈ P,p) :
    |FundamentalBlockEstimate.integerRemainder (unitIntervalIntegers H b c) (fun _ => 1)
      (fun p n => (n : ZMod p) ∈ E p) ((c-b)*((H.totient : ℝ)/(H : ℝ))) (residueDensity E) d| ≤
      2*(H.divisors.card : ℝ)*(d : ℝ) := by
  have hsq : Squarefree (∏ p ∈ P,p) := IntervalBoundingSieve.squarefree_primeSet_product P hP
  have hdsq := hsq.squarefree_of_dvd hd
  have hsub : d.primeFactors ⊆ P := by
    rw [← Nat.primeFactors_prod hP]
    exact Nat.primeFactors_mono hd hsq.ne_zero
  have hprime (p : ℕ) (hp : p ∈ d.primeFactors) : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have herr := integerPrimeIntersection_error H hH d.primeFactors hprime
    (fun p hp => hHP p (hsub hp)) E b c hbc
  have hcard : (∏ p ∈ d.primeFactors,((E p).card : ℝ)) ≤ d := by
    calc
      _ ≤ ∏ p ∈ d.primeFactors,(p : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro p hp
        let : NeZero p := ⟨(hprime p hp).ne_zero⟩
        have hh := Finset.card_le_univ (E p)
        rw [ZMod.card] at hh
        exact_mod_cast hh
      _ = d := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hdsq]
  unfold FundamentalBlockEstimate.integerRemainder BonferroniBlocks.intersectionRemainder
  rw [actual_intersection_mass]
  exact herr.trans (mul_le_mul_of_nonneg_left hcard (by positivity))

theorem remainder_sum_bound (H : ℕ) (hH : 0 < H) (P : Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hHP : ∀ p ∈ P,H.Coprime p)
    (E : ∀ p : ℕ,Finset (ZMod p)) (b c : ℝ) (hbc : b ≤ c)
    (v s : ℝ) (hD : 1 ≤ v^s) :
    (∑ d ∈ RealFundamentalSieve.levelDivisors P v s,
      |FundamentalBlockEstimate.integerRemainder (unitIntervalIntegers H b c) (fun _ => 1)
        (fun p n => (n : ZMod p) ∈ E p) ((c-b)*((H.totient : ℝ)/(H : ℝ))) (residueDensity E) d|) ≤
      4*(H.divisors.card : ℝ)*(v^s)^2 := by
  let D := v^s
  let F := RealFundamentalSieve.levelDivisors P v s
  have hsize (d : ℕ) (hd : d ∈ F) : (d : ℝ) ≤ D := (Finset.mem_filter.mp hd).2
  have hsub : F ⊆ Finset.range (⌊D⌋₊+1) := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by dsimp [D];linarith)).mpr (hsize d hd)))
  have hcard : (F.card : ℝ) ≤ 2*D := by
    have hc : (F.card : ℝ) ≤ ((⌊D⌋₊+1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hf := Nat.floor_le (show 0 ≤ D by dsimp [D];linarith)
    push_cast at hc
    dsimp [D] at *
    linarith
  have hsum : (∑ d ∈ F,
      |FundamentalBlockEstimate.integerRemainder (unitIntervalIntegers H b c) (fun _ => 1)
        (fun p n => (n : ZMod p) ∈ E p) ((c-b)*((H.totient : ℝ)/(H : ℝ))) (residueDensity E) d|) ≤
      (F.card : ℝ)*(2*(H.divisors.card : ℝ)*D) := by
    calc
      _ ≤ ∑ _d ∈ F,2*(H.divisors.card : ℝ)*D := by
        apply Finset.sum_le_sum
        intro d hd
        exact (integerRemainder_bound H hH P hP hHP E b c hbc d
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).trans
            (mul_le_mul_of_nonneg_left (hsize d hd) (by positivity))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hnon : 0 ≤ 2*(H.divisors.card : ℝ)*D := by dsimp [D];positivity
  have hh := mul_le_mul_of_nonneg_right hcard hnon
  exact hsum.trans (by dsimp [D] at hh ⊢;nlinarith)

end ErdosVarianceMoments

end

section

namespace NumberTheoryLean.SmallSieveFinite

open scoped BigOperators

noncomputable def smallEuler (z : ℕ) : ℝ :=
  ∏ p ∈ LargePrimeDeletion.cutoffPrimes z, (1 - (p : ℝ)⁻¹)

theorem squarefree_dvd_iff_primeFactors {d x : ℕ} (hd : Squarefree d) :
    d ∣ x ↔ ∀ p ∈ d.primeFactors, p ∣ x := by
  constructor
  · intro h p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans h
  · intro h
    by_cases hx : x = 0
    · simp [hx]
    · rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hx]
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hx⟩

theorem intersectionValue_divisibility (A i d : ℕ) (hd : Squarefree d) :
    BonferroniBlocks.intersectionValue d.primeFactors (fun p => p ∣ A + i) =
      (if d ∣ A + i then 1 else 0 : ℝ) := by
  classical
  unfold BonferroniBlocks.intersectionValue
  simp only [← squarefree_dvd_iff_primeFactors hd]

theorem reciprocal_primeFactors_product {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (p : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

theorem integerRemainder_eq_interval_rem (A N D : ℕ) (hD : Squarefree D)
    {d : ℕ} (hd : d ∣ D) :
    FundamentalBlockEstimate.integerRemainder (Finset.range N) (fun _ => 1)
      (fun p i => p ∣ A + i) (N : ℝ) (fun p => (p : ℝ)⁻¹) d =
      (IntervalBoundingSieve.intervalSieve A N D hD).rem d := by
  classical
  have hdsq : Squarefree d := hD.squarefree_of_dvd hd
  unfold FundamentalBlockEstimate.integerRemainder BonferroniBlocks.intersectionRemainder
    BonferroniBlocks.intersectionMass
  simp_rw [one_mul, intersectionValue_divisibility A _ d hdsq]
  rw [reciprocal_primeFactors_product hdsq]
  change (∑ i ∈ Finset.range N, if d ∣ A + i then (1 : ℝ) else 0) -
      (N : ℝ) * (d : ℝ)⁻¹ = _
  rw [BoundingSieve.rem, IntervalBoundingSieve.interval_multSum]
  simp only [LargePrimeDeletion.deletionCell, ← Nat.cast_add, Int.natCast_dvd_natCast,
    Finset.sum_boole, IntervalBoundingSieve.intervalSieve, IntervalBoundingSieve.reciprocalDensity_apply]
  ring

theorem integerRemainder_abs_le_two (A N D : ℕ) (hD : Squarefree D)
    {d : ℕ} (hd : d ∣ D) (J : ℝ) (hNJ : |(N : ℝ) - J| ≤ 1) :
    |FundamentalBlockEstimate.integerRemainder (Finset.range N) (fun _ => 1)
      (fun p i => p ∣ A + i) J (fun p => (p : ℝ)⁻¹) d| ≤ 2 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hD.ne_zero)
  have hdsq : Squarefree d := hD.squarefree_of_dvd hd
  have hEq : FundamentalBlockEstimate.integerRemainder (Finset.range N) (fun _ => 1)
      (fun p i => p ∣ A + i) J (fun p => (p : ℝ)⁻¹) d =
      (IntervalBoundingSieve.intervalSieve A N D hD).rem d + ((N : ℝ) - J) * (d : ℝ)⁻¹ := by
    rw [← integerRemainder_eq_interval_rem A N D hD hd]
    unfold FundamentalBlockEstimate.integerRemainder BonferroniBlocks.intersectionRemainder
    rw [reciprocal_primeFactors_product hdsq]
    ring
  rw [hEq]
  have hInv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hdpos)
  have hErr : |((N : ℝ) - J) * (d : ℝ)⁻¹| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg d))]
    simpa only [one_mul] using mul_le_mul hNJ hInv (inv_nonneg.mpr (Nat.cast_nonneg d)) zero_le_one
  exact (abs_add_le _ _).trans (by linarith [IntervalBoundingSieve.interval_rem_abs_le_one A N D hD hdpos])

theorem survives_sum_eq_coprimeOffsets (A N : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∑ i ∈ Finset.range N, (1 : ℝ) * BonferroniBlocks.survives P (fun p => p ∣ A + i)) =
      ((LargePrimeDeletion.coprimeOffsets N (∏ p ∈ P, p) (A : ℤ)).card : ℝ) := by
  classical
  have hD : Squarefree (∏ p ∈ P, p) := IntervalBoundingSieve.squarefree_primeSet_product P hprime
  have hfac : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hprime
  have hpoint : ∀ i : ℕ, BonferroniBlocks.survives P (fun p => p ∣ A + i) =
      if (A + i).Coprime (∏ p ∈ P, p) then 1 else 0 := by
    intro i
    unfold BonferroniBlocks.survives
    have hcop := LargePrimeDeletion.coprime_iff_avoid_primeFactors
      (Nat.pos_of_ne_zero hD.ne_zero) ((A + i : ℕ) : ℤ)
    simp only [hfac, Int.natAbs_natCast, Int.natCast_dvd_natCast] at hcop
    simp only [← hcop]
  simp_rw [one_mul, hpoint]
  simp only [LargePrimeDeletion.coprimeOffsets, ← Nat.cast_add, Int.natAbs_natCast, Finset.sum_boole]

theorem realLevelDivisors_card_le (P : Finset ℕ) (u s : ℝ) (hu : 0 ≤ u) :
    ((RealFundamentalSieve.levelDivisors P u s).card : ℝ) ≤ u ^ s := by
  classical
  have hpow : 0 ≤ u ^ s := Real.rpow_nonneg hu s
  have hsub : RealFundamentalSieve.levelDivisors P u s ⊆ Finset.Icc 1 ⌊u ^ s⌋₊ := by
    intro d hd
    obtain ⟨hdP, hdL⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, (Nat.le_floor_iff hpow).mpr hdL⟩
  have hcard : (RealFundamentalSieve.levelDivisors P u s).card ≤ ⌊u ^ s⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  exact (show ((RealFundamentalSieve.levelDivisors P u s).card : ℝ) ≤ (⌊u ^ s⌋₊ : ℝ) by exact_mod_cast hcard).trans
    (Nat.floor_le hpow)

theorem cutoffSurvivors_eq_residueAvoidingOffsets (N z : ℕ) (residue : ℕ → ℕ) :
    LargePrimeDeletion.cutoffSurvivors N z residue =
      IntervalBoundingSieve.residueAvoidingOffsets N (IntervalBoundingSieve.cutoffProduct z) residue := by
  classical
  ext i
  simp only [LargePrimeDeletion.mem_cutoffSurvivors, IntervalBoundingSieve.residueAvoidingOffsets,
    Finset.mem_filter, Finset.mem_range, IntervalBoundingSieve.cutoffProduct_primeFactors,
    LargePrimeDeletion.mem_cutoffPrimes]
  tauto

theorem finite_small_sieve_bound (N : ℕ) (u s J : ℝ) (residue : ℕ → ℕ)
    (hu : 2 ≤ u) (hs : 480024 ≤ s) (hJ : 0 ≤ J) (hNJ : |(N : ℝ) - J| ≤ 1) :
    |((LargePrimeDeletion.cutoffSurvivors N ⌊u⌋₊ residue).card : ℝ) - J * smallEuler ⌊u⌋₊| ≤
      J * smallEuler ⌊u⌋₊ * Real.exp (-s / 96) + 2 * u ^ s := by
  classical
  let z := ⌊u⌋₊
  let P := LargePrimeDeletion.cutoffPrimes z
  let D := IntervalBoundingSieve.cutoffProduct z
  have hD : Squarefree D := IntervalBoundingSieve.cutoffProduct_squarefree z
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (LargePrimeDeletion.mem_cutoffPrimes.mp hp).1
  have hsize : ∀ p ∈ P, (p : ℝ) ≤ u := by
    intro p hp
    have hpz := (LargePrimeDeletion.mem_cutoffPrimes.mp hp).2
    exact (show (p : ℝ) ≤ (z : ℝ) by exact_mod_cast hpz).trans (Nat.floor_le (by linarith))
  obtain ⟨A, hA⟩ := IntervalBoundingSieve.exists_residue_count_translation N D
    (Nat.pos_of_ne_zero hD.ne_zero) residue
  have hcount : (LargePrimeDeletion.cutoffSurvivors N z residue).card =
      (LargePrimeDeletion.coprimeOffsets N D (A : ℤ)).card := by
    rw [cutoffSurvivors_eq_residueAvoidingOffsets, hA]
  have h := RealFundamentalSieve.fundamental_lemma (Finset.range N) (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) (fun p i => p ∣ A + i) u s P J (fun p => (p : ℝ)⁻¹)
    hu hs hJ hprime hsize (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun p _ => by simpa only [one_div] using
      div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg p))
    (fun _ => by norm_num)
  rw [survives_sum_eq_coprimeOffsets A N P hprime] at h
  change |((LargePrimeDeletion.coprimeOffsets N D (A : ℤ)).card : ℝ) - J * smallEuler z| ≤ _ at h
  rw [← hcount] at h
  apply h.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _d ∈ RealFundamentalSieve.levelDivisors P u s, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact integerRemainder_abs_le_two A N D hD
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) J hNJ
    _ = 2 * ((RealFundamentalSieve.levelDivisors P u s).card : ℝ) := by simp [mul_comm]
    _ ≤ 2 * u ^ s := mul_le_mul_of_nonneg_left (realLevelDivisors_card_le P u s (by linarith)) (by norm_num)

theorem all_integer_euler_product (z : ℕ) (hz : 1 ≤ z) :
    (∏ n ∈ Finset.Icc 2 z, (1 - (n : ℝ)⁻¹)) = (z : ℝ)⁻¹ := by
  induction z, hz using Nat.le_induction with
  | base => simp
  | succ z hz ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
      have hzs : ((z + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem smallEuler_ge_inv (z : ℕ) (hz : 2 ≤ z) : (z : ℝ)⁻¹ ≤ smallEuler z := by
  have hsubset : LargePrimeDeletion.cutoffPrimes z ⊆ Finset.Icc 2 z := by
    intro p hp
    obtain ⟨hprime, hpz⟩ := LargePrimeDeletion.mem_cutoffPrimes.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, hpz⟩
  rw [← all_integer_euler_product z (by omega)]
  apply Finset.prod_le_prod_of_subset_of_le_one₀ hsubset
  · intro n hn
    apply sub_nonneg.mpr
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega))
  · intro n _ _
    have h := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
    linarith

theorem smallEuler_floor_ge_inv (u : ℝ) (hu : 2 ≤ u) : u⁻¹ ≤ smallEuler ⌊u⌋₊ := by
  have hz : 2 ≤ ⌊u⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu)
  have hzpos : (0 : ℝ) < (⌊u⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊u⌋₊ by omega)
  exact ((inv_le_inv₀ (by linarith) hzpos).mpr (Nat.floor_le (by linarith))).trans (smallEuler_ge_inv _ hz)

end NumberTheoryLean.SmallSieveFinite

end

section

namespace NumberTheoryLean.EulerProductRatio

open scoped BigOperators

theorem restricted_block_union (z K : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ z)
    (hlower : ∀ p ∈ P, 2 ^ (2 ^ K) ≤ p) :
    (Finset.Icc K (PrimeDensityBlocks.lastBlock z)).biUnion (PrimeDensityBlocks.primeBlock P) = P := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_inter.mp hpj).1
  · intro hp
    have hfull := PrimeDensityBlocks.primeBlock_union z P hprime hsize
    have hpFull : p ∈ (PrimeDensityBlocks.blockIndices z).biUnion (PrimeDensityBlocks.primeBlock P) := by
      simpa only [hfull] using hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpFull
    have hjJ : j ≤ PrimeDensityBlocks.lastBlock z := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hKj : K ≤ j := by
      by_contra hnot
      have hjK : j + 1 ≤ K := by omega
      have he : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
      have htop : 2 ^ (2 ^ (j + 1)) ≤ 2 ^ (2 ^ K) := Nat.pow_le_pow_right (by norm_num) he
      have hbelow := (PrimeDensityBlocks.mem_geometricPrimes.mp (Finset.mem_inter.mp hpj).2).2.1
      have habove := hlower p hp
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hKj, hjJ⟩, hpj⟩

theorem tail_euler_lower (z h : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, p ≤ z)
    (hlower : ∀ p ∈ P, 2 ^ (2 ^ (PrimeDensityBlocks.lastBlock z - h)) ≤ p) :
    Real.exp (-4596 * ((h + 1 : ℕ) : ℝ)) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  let J := PrimeDensityBlocks.lastBlock z
  let B := Finset.Icc (J - h) J
  have hdim : ∀ p ∈ P, (p : ℝ)⁻¹ ≤ 2 / p := by
    intro p _
    simpa only [one_div] using div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg p)
  have hcap := BonferroniDensity.prime_density_le_two_thirds P (fun p => (p : ℝ)⁻¹)
    hprime hdim (fun _ => by norm_num)
  have heach : ∀ j ∈ B, Real.exp (-4596) ≤
      ∏ p ∈ PrimeDensityBlocks.primeBlock P j, (1 - (p : ℝ)⁻¹) := by
    intro j _
    have hsum := PrimeDensityBlocks.primeBlock_density_sum_le P j (fun p => (p : ℝ)⁻¹) hdim
    have he := BonferroniDensity.exp_neg_three_mul_le_eulerProduct (PrimeDensityBlocks.primeBlock P j)
      (fun p => (p : ℝ)⁻¹) (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
      (fun p hp => hcap p (Finset.mem_inter.mp hp).1) hsum
    norm_num at he
    exact he
  have hcard : B.card ≤ h + 1 := by
    dsimp [B]
    rw [Nat.card_Icc]
    omega
  have hdis : (B : Set ℕ).PairwiseDisjoint (PrimeDensityBlocks.primeBlock P) := by
    intro i _ j _ hij
    exact (PrimeDensityBlocks.geometricPrimes_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    Real.exp (-4596 * ((h + 1 : ℕ) : ℝ)) ≤ Real.exp (-4596 * (B.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hc : (B.card : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      linarith
    _ = ∏ _j ∈ B, Real.exp (-4596) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ ∏ j ∈ B, ∏ p ∈ PrimeDensityBlocks.primeBlock P j, (1 - (p : ℝ)⁻¹) :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) heach
    _ = _ := by rw [← Finset.prod_biUnion hdis, restricted_block_union z (J - h) P hprime hsize hlower]

theorem smallEuler_nonneg (z : ℕ) : 0 ≤ SmallSieveFinite.smallEuler z := by
  apply Finset.prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  have hprime := (LargePrimeDeletion.mem_cutoffPrimes.mp hp).1
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hprime.one_lt.le)

theorem smallEuler_ratio_nat (z t h : ℕ) (htz : t ≤ z)
    (hlower : 2 ^ (2 ^ (PrimeDensityBlocks.lastBlock z - h)) ≤ t) :
    SmallSieveFinite.smallEuler t ≤ Real.exp (4596 * ((h + 1 : ℕ) : ℝ)) * SmallSieveFinite.smallEuler z := by
  classical
  let Pz := LargePrimeDeletion.cutoffPrimes z
  let Pt := LargePrimeDeletion.cutoffPrimes t
  let Q := Pz \ Pt
  have hsub : Pt ⊆ Pz := by
    intro p hp
    obtain ⟨hpp, hpt⟩ := LargePrimeDeletion.mem_cutoffPrimes.mp hp
    exact LargePrimeDeletion.mem_cutoffPrimes.mpr ⟨hpp, hpt.trans htz⟩
  have hprime : ∀ p ∈ Q, p.Prime := fun p hp =>
    (LargePrimeDeletion.mem_cutoffPrimes.mp (Finset.mem_sdiff.mp hp).1).1
  have hsize : ∀ p ∈ Q, p ≤ z := fun p hp =>
    (LargePrimeDeletion.mem_cutoffPrimes.mp (Finset.mem_sdiff.mp hp).1).2
  have hQlow : ∀ p ∈ Q, 2 ^ (2 ^ (PrimeDensityBlocks.lastBlock z - h)) ≤ p := by
    intro p hp
    have hn := (Finset.mem_sdiff.mp hp).2
    have hpp := hprime p hp
    have htp : t < p := by
      by_contra hnot
      exact hn (LargePrimeDeletion.mem_cutoffPrimes.mpr ⟨hpp, Nat.le_of_not_lt hnot⟩)
    exact hlower.trans htp.le
  have he := tail_euler_lower z h Q hprime hsize hQlow
  have hprod : SmallSieveFinite.smallEuler z =
      SmallSieveFinite.smallEuler t * ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) := by
    unfold SmallSieveFinite.smallEuler
    rw [← Finset.prod_sdiff hsub]
    ring
  have hmul : SmallSieveFinite.smallEuler t * Real.exp (-4596 * ((h + 1 : ℕ) : ℝ)) ≤
      SmallSieveFinite.smallEuler z := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left he (smallEuler_nonneg t)
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (4596 * ((h + 1 : ℕ) : ℝ))).le
  have hcancel : Real.exp (4596 * ((h + 1 : ℕ) : ℝ)) *
      (SmallSieveFinite.smallEuler t * Real.exp (-4596 * ((h + 1 : ℕ) : ℝ))) = SmallSieveFinite.smallEuler t := by
    calc
      _ = SmallSieveFinite.smallEuler t *
          (Real.exp (4596 * ((h + 1 : ℕ) : ℝ)) * Real.exp (-4596 * ((h + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  rw [hcancel] at hfinal
  exact hfinal

noncomputable def rootCutoff (u : ℝ) (h : ℕ) : ℝ := u ^ (((2 ^ h : ℕ) : ℝ)⁻¹)

theorem rootExponent_pos (h : ℕ) : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ)⁻¹ := by positivity

theorem rootExponent_le_one (h : ℕ) : ((2 ^ h : ℕ) : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow h 2 (by norm_num))

theorem rootCutoff_le (u : ℝ) (h : ℕ) (hu : 1 ≤ u) : rootCutoff u h ≤ u :=
  Real.rpow_le_self_of_one_le hu (rootExponent_le_one h)

theorem rootCutoff_ge_two (u : ℝ) (h : ℕ) (hu : (2 : ℝ) ^ (2 ^ h : ℕ) ≤ u) :
    2 ≤ rootCutoff u h := by
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ h : ℕ)) hu (rootExponent_pos h).le
  rw [Real.pow_rpow_inv_natCast (by norm_num) (pow_ne_zero h (by norm_num : (2 : ℕ) ≠ 0))] at hroot
  exact hroot

theorem geometric_endpoint_le_rootCutoff (u : ℝ) (h : ℕ) (hu : 2 ≤ u) (hw : 2 ≤ rootCutoff u h) :
    ((2 ^ (2 ^ (PrimeDensityBlocks.lastBlock ⌊u⌋₊ - h)) : ℕ) : ℝ) ≤ rootCutoff u h := by
  let z := ⌊u⌋₊
  let J := PrimeDensityBlocks.lastBlock z
  have hz : 2 ≤ z := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu)
  by_cases hhJ : h ≤ J
  · let n := 2 ^ (2 ^ (J - h))
    have hpow : n ^ (2 ^ h) = 2 ^ (2 ^ J) := by
      dsimp [n]
      have he : 2 ^ (J - h) * 2 ^ h = 2 ^ J := by rw [← pow_add, Nat.sub_add_cancel hhJ]
      rw [← pow_mul, he]
    have hbaseN : n ^ (2 ^ h) ≤ z := hpow ▸ PrimeDensityBlocks.lastBlock_lower_le z hz
    have hbaseR : (n : ℝ) ^ (2 ^ h : ℕ) ≤ u := by
      have hcast : (n : ℝ) ^ (2 ^ h : ℕ) ≤ (z : ℝ) := by exact_mod_cast hbaseN
      exact hcast.trans (Nat.floor_le (by linarith))
    have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hbaseR (rootExponent_pos h).le
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (pow_ne_zero h (by norm_num : (2 : ℕ) ≠ 0))] at hroot
    exact hroot
  · have hJh : J ≤ h := by omega
    have hzero : J - h = 0 := Nat.sub_eq_zero_of_le hJh
    change ((2 ^ (2 ^ (J - h)) : ℕ) : ℝ) ≤ _
    simpa only [hzero, pow_zero, pow_one, Nat.cast_ofNat] using hw

theorem smallEuler_ratio_rootCutoff (u : ℝ) (h : ℕ) (hu : 2 ≤ u) (hw : 2 ≤ rootCutoff u h) :
    SmallSieveFinite.smallEuler ⌊rootCutoff u h⌋₊ ≤
      Real.exp (4596 * ((h + 1 : ℕ) : ℝ)) * SmallSieveFinite.smallEuler ⌊u⌋₊ := by
  apply smallEuler_ratio_nat
  · exact Nat.floor_mono (rootCutoff_le u h (by linarith))
  · apply (Nat.le_floor_iff (by linarith : 0 ≤ rootCutoff u h)).mpr
    exact geometric_endpoint_le_rootCutoff u h hu hw

end NumberTheoryLean.EulerProductRatio

end

end J970

end OAI
end U43_8

section U43_9
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma modFive_perron_height {y : ℝ} (hy : 2 ≤ y) :
    2 ≤ Real.exp y ∧ y ≤ Real.log (Real.exp y + 2) ∧
      Real.log (Real.exp y + 2) ≤ 2 * y := by
  have he : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  refine ⟨he, ?_, ?_⟩
  · simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos y) (by linarith : Real.exp y ≤ Real.exp y + 2)
  · have hh : Real.exp y + 2 ≤ Real.exp (2 * y) := by
      rw [show 2 * y = y + y by ring, Real.exp_add]
      nlinarith
    simpa only [Real.log_exp] using Real.log_le_log (by positivity) hh

lemma modFive_perron_right_power {y : ℝ} (hy : 0 < y) :
    (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) = Real.exp (y ^ 2 + 1) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp

lemma modFive_perron_left_power {a y H : ℝ} (ha : 0 ≤ a) (hy : 0 < y)
    (hH : 0 < H) (hHle : H ≤ 2 * y) :
    (Real.exp (y ^ 2)) ^ (1 - a / H) ≤ Real.exp (y ^ 2 - a * y / 2) := by
  have hq : y / 2 ≤ y ^ 2 / H := (le_div_iff₀ hH).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left hq ha
  have he : a * (y ^ 2 / H) = y ^ 2 * (a / H) := by ring
  rw [he] at hm
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma modFive_perron_polynomial_absorption (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, K * y ^ 2 * Real.exp (1 - c * y) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).const_mul
    (K * Real.exp 1)
  simp only [mul_zero] at ht
  have he : (fun y : ℝ => K * y ^ 2 * Real.exp (1 - c * y)) =
      (fun y : ℝ => (K * Real.exp 1) * (y ^ (2 : ℝ) * Real.exp (-c * y))) := by
    funext y
    rw [Real.rpow_two, show 1 - c * y = 1 + (-c * y) by ring, Real.exp_add]
    ring
  rw [← he] at ht
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le

end TwoPointCorrelations

end OAI
end U43_9

section U43_10
namespace OAI

namespace TwoPointCorrelations

def halaszIterationBase (R₀ k : ℕ) : ℕ :=
  k.factorial+(halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)+
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)+1

def halaszIterationConstant (R₀ k n : ℕ) : ℕ :=
  (halaszIterationBase R₀ k)^(n+1)*32^(k*n*(n+1))

lemma halasz_iteration_base_bounds (R₀ k : ℕ) :
    1≤halaszIterationBase R₀ k ∧ k.factorial≤halaszIterationBase R₀ k ∧
    (halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)≤halaszIterationBase R₀ k ∧
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤halaszIterationBase R₀ k := by
  unfold halaszIterationBase
  omega

lemma halasz_iteration_constant_ge_base (R₀ k n : ℕ) :
    halaszIterationBase R₀ k≤halaszIterationConstant R₀ k n := by
  have hb := (halasz_iteration_base_bounds R₀ k).1
  have hp : halaszIterationBase R₀ k≤(halaszIterationBase R₀ k)^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by omega : 1≤n+1)
  have h32 : 1≤(32:ℕ)^(k*n*(n+1)) := Nat.one_le_pow _ _ (by decide)
  exact hp.trans (Nat.le_mul_of_pos_right _ (by omega))

lemma halasz_iteration_constant_zero (R₀ k : ℕ) :
    halaszIterationConstant R₀ k 0=halaszIterationBase R₀ k := by
  simp [halaszIterationConstant]

theorem halasz_iteration_constant_step (R₀ k n : ℕ) :
    halaszIterationConstant R₀ k n *
      (2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2)) ≤
        halaszIterationConstant R₀ k (n+1) := by
  have hc := (halasz_iteration_base_bounds R₀ k).2.2.2
  have hfactor : 2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2) =
      (2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2))*32^(2*((n+1)*k)) := by
    rw [pow_add]
    ring
  rw [hfactor]
  calc
    _ ≤ halaszIterationConstant R₀ k n *
        (halaszIterationBase R₀ k*32^(2*((n+1)*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = halaszIterationConstant R₀ k (n+1) := by
      unfold halaszIterationConstant
      rw [pow_succ]
      have he : k*n*(n+1)+2*((n+1)*k)=k*(n+1)*(n+1+1) := by ring
      rw [← he,pow_add]
      ring

end TwoPointCorrelations

end OAI
end U43_10

section U43_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_vinogradov_trivial (s k N : ℕ) : halaszVinogradovCount s k N≤N^(2*s) := by
  have hf (x : Fin s → Fin N) : (halaszVinogradovFiber x k).card≤N^s := by
    calc
      _ ≤ (univ : Finset (Fin s → Fin N)).card := card_le_card (subset_univ _)
      _ = _ := by simp
  unfold halaszVinogradovCount
  calc
    _ ≤ ∑ _x : Fin s → Fin N, N^s := sum_le_sum (fun x _ => hf x)
    _ = _ := by simp [← pow_add,two_mul]

theorem halasz_small_moment {s k N H K : ℕ} {e : ℝ}
    (hN : 1≤N) (hNH : N≤H) (he : (2*s:ℕ)≤e+(K:ℝ)) :
    (halaszVinogradovCount s k N:ℝ)≤(H:ℝ)^K*(N:ℝ)^e := by
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℝ)<N := lt_of_lt_of_le zero_lt_one hN1
  have hcount : (halaszVinogradovCount s k N:ℝ)≤(N:ℝ)^(2*s) := by
    exact_mod_cast halasz_vinogradov_trivial s k N
  calc
    _ ≤ (N:ℝ)^(2*s) := hcount
    _ = (N:ℝ)^((2*s:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (N:ℝ)^(e+(K:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 he
    _ = (N:ℝ)^e*(N:ℝ)^K := by rw [Real.rpow_add hN0,Real.rpow_natCast]
    _ ≤ (N:ℝ)^e*(H:ℝ)^K := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNH) K)
      (Real.rpow_nonneg hN0.le _)
    _ = _ := mul_comm _ _

end TwoPointCorrelations

end OAI
end U43_11

section U43_12
namespace OAI

namespace TwoPointCorrelations

def halaszTriangularDegree (k : ℕ) : ℕ := k*(k-1)/2

def halaszTotalDegree (k : ℕ) : ℕ := k+halaszTriangularDegree k

noncomputable def halaszClassicalDefect (k n : ℕ) : ℝ :=
  (halaszTriangularDegree k:ℝ)*(1-1/(k:ℝ))^n

noncomputable def halaszClassicalExponent (k n : ℕ) : ℝ :=
  2*(((n+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+halaszClassicalDefect k n

lemma halasz_triangular_degree_cast {k : ℕ} (hk : 0<k) :
    (halaszTriangularDegree k:ℝ)=(k:ℝ)*(k-1)/2 := by
  have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
  have hR : (2:ℝ)*(halaszTriangularDegree k:ℝ)=(k:ℝ)*((k-1:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hk,Nat.cast_one] at hR
  linarith

lemma halasz_total_degree_cast {k : ℕ} (hk : 0<k) :
    (halaszTotalDegree k:ℝ)=(k:ℝ)*(k+1)/2 := by
  simp only [halaszTotalDegree,Nat.cast_add,halasz_triangular_degree_cast hk]
  ring

lemma halasz_classical_ratio_bounds {k : ℕ} (hk : 0<k) :
    0≤1-1/(k:ℝ) ∧ 1-1/(k:ℝ)≤1 := by
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by exact_mod_cast hk
  have hi : 1/(k:ℝ)≤1 := (div_le_one hk0).mpr hk1
  constructor <;> linarith [one_div_pos.mpr hk0]

lemma halasz_classical_defect_bounds {k : ℕ} (hk : 0<k) (n : ℕ) :
    0≤halaszClassicalDefect k n ∧
      halaszClassicalDefect k n≤(halaszTriangularDegree k:ℝ) := by
  have hr := halasz_classical_ratio_bounds hk
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1 _)
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hr.1 hr.2)

lemma halasz_classical_defect_successor (k n : ℕ) :
    halaszClassicalDefect k (n+1)=(1-1/(k:ℝ))*halaszClassicalDefect k n := by
  simp only [halaszClassicalDefect,pow_succ]
  ring

lemma halasz_classical_exponent_zero (k : ℕ) : halaszClassicalExponent k 0=k := by
  simp only [halaszClassicalExponent,halaszClassicalDefect,pow_zero,mul_one,
    zero_add,one_mul,halaszTotalDegree,Nat.cast_add]
  ring

lemma halasz_classical_exponent_successor (k n : ℕ) :
    halaszClassicalExponent k (n+1)=halaszClassicalExponent k n+2*k-
      halaszClassicalDefect k n/(k:ℝ) := by
  simp only [halaszClassicalExponent,halasz_classical_defect_successor,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma halasz_classical_exponent_bounds {k : ℕ} (hk : 0<k) (n : ℕ) :
    (k:ℝ)≤halaszClassicalExponent k n ∧
      halaszClassicalExponent k n≤(halaszStepExponent ((n+1)*k) k:ℝ) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast hk
  have hd (n : ℕ) : halaszClassicalDefect k n/(k:ℝ)≤k := by
    apply (div_le_iff₀ hk0).mpr
    have hh := (halasz_classical_defect_bounds hk n).2
    rw [halasz_triangular_degree_cast hk] at hh
    nlinarith
  constructor
  · induction n with
    | zero => exact (halasz_classical_exponent_zero k).ge
    | succ n ih =>
      rw [halasz_classical_exponent_successor]
      linarith [hd n]
  · have hh := (halasz_classical_defect_bounds hk n).2
    simp only [halaszClassicalExponent,halaszTotalDegree,Nat.cast_add,
      halaszStepExponent,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change 2*(((n:ℝ)+1)*k)-((k:ℝ)+(halaszTriangularDegree k:ℝ))+
      halaszClassicalDefect k n ≤ 2*(((n:ℝ)+1)*k)+(halaszTriangularDegree k:ℝ)
    linarith [show (0:ℝ)≤(halaszTriangularDegree k:ℝ) from Nat.cast_nonneg _]

lemma halasz_classical_exponent_normalization {k : ℕ} (hk : 0<k) (n : ℕ) :
    (k:ℝ)+halaszClassicalExponent k n +
      ((halaszStepExponent ((n+1)*k) k:ℝ)-halaszClassicalExponent k n)/(k:ℝ) =
      halaszClassicalExponent k (n+1) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have ha : (halaszStepExponent ((n+1)*k) k:ℝ) =
      2*(((n+1)*k:ℕ):ℝ)+(halaszTriangularDegree k:ℝ) := by
    simp only [halaszStepExponent,halaszTriangularDegree,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
  rw [ha]
  simp only [halaszClassicalExponent,halasz_classical_defect_successor,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [halasz_total_degree_cast hk,halasz_triangular_degree_cast hk]
  field_simp
  ring

end TwoPointCorrelations

end OAI
end U43_12

section U43_13
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped BigOperators Classical Topology

variable {q : ℕ} [NeZero q]

noncomputable def mrtMovingPoint (r t : ℝ) (z : ℂ) : ℂ :=
  ((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ) + ((3 * r : ℝ) : ℂ) * z

noncomputable def mrtMovingLFunction (χ : DirichletCharacter ℂ q) (r t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ (mrtMovingPoint r t z) /
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0)

lemma mrt_moving_point_ne_one {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : mrtMovingPoint r t z ≠ 1 := by
  intro he
  have him := congrArg Complex.im he
  have him' : t + 3 * r * z.im = 0 := by
    simpa [mrtMovingPoint, Complex.mul_im] using him
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have heq : t = -(3 * r * z.im) := by linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)] at ht
  nlinarith

lemma mrt_moving_point_center_ne_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) ≠ 0 := by
  apply χ.LFunction_ne_zero_of_one_le_re
  · right
    intro h
    have hh := congrArg Complex.re h
    simp [mrtMovingPoint] at hh
    linarith
  · simp [mrtMovingPoint]
    linarith

lemma mrt_moving_LFunction_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : mrtMovingLFunction χ r t 0 = 1 :=
  div_self (mrt_moving_point_center_ne_zero χ hr t)

lemma mrt_moving_LFunction_analytic (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ (mrtMovingLFunction χ r t) z := by
  intro z hz
  have hn := mrt_moving_point_ne_one hr ht (by simpa using hz)
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hn)
  have hp : AnalyticAt ℂ (mrtMovingPoint r t) z := by
    apply Differentiable.analyticAt
    unfold mrtMovingPoint
    fun_prop
  exact (ha.comp hp).div_const

lemma mrt_moving_LFunction_growth (χ : DirichletCharacter ℂ q)
    {r t A V B : ℝ}
    (hA : 0 ≤ A)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤ A)
    (hi : ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ V)
    (hB : A * V ≤ Real.exp B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B := by
  intro z hz
  unfold mrtMovingLFunction
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hg z hz) hi (norm_nonneg _) hA).trans hB

lemma mrt_moving_LFunction_deriv (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (mrtMovingLFunction χ r t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) *
        ((3 * r : ℝ) : ℂ)) /
        DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) := by
  have hp : HasDerivAt (mrtMovingPoint r t) ((3 * r : ℝ) : ℂ) z := by
    exact (hasDerivAt_const_mul ((3 * r : ℝ) : ℂ)).const_add
      (((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ))
  have hn := mrt_moving_point_ne_one hr ht hz
  exact (((χ.differentiableAt_LFunction _ (Or.inl hn)).hasDerivAt.comp z hp).div_const
    (DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))).deriv

lemma mrt_moving_logderiv_eq (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0) :
    deriv (mrtMovingLFunction χ r t) z / mrtMovingLFunction χ r t z =
      ((3 * r : ℝ) : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
          DirichletCharacter.LFunction χ (mrtMovingPoint r t z)) := by
  rw [mrt_moving_LFunction_deriv χ hr ht hz]
  unfold mrtMovingLFunction
  field_simp [hn, mrt_moving_point_center_ne_zero χ hr t]

theorem mrt_moving_logderiv_norm (χ : DirichletCharacter ℂ q)
    {r t B η : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0)
    (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t), η ≤ ‖z - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
      DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤
      ((mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B) / (3 * r) := by
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hfn : mrtMovingLFunction χ r t z ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have hh := mrt_disk_logderiv_norm _ hf h0 hB hg hz hfn hη hd
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r)] at hh
  exact (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr (by nlinarith only [hh])

end TwoPointCorrelations

end OAI
end U43_13

section U43_14
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem mrt_character_nonreal_zero_free : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
    ∀ t beta : ℝ, 1 - c / mrtCharacterHeight q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 6 * Z + 6 * C + 1 + 2 / delta0
  have hD1 : 1 ≤ D := by
    have hdiv : 0 ≤ 2 / delta0 := by positivity
    dsimp only [D]
    linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hDdelta : 2 ≤ delta0 * D := by
    have he : delta0 * (2 / delta0) = 2 := by field_simp
    have hm : 0 ≤ delta0 * (6 * Z + 6 * C + 1) := by positivity
    dsimp only [D]
    nlinarith only [he, hm]
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  have hbdelta : b < delta0 / 4 := by
    dsimp [b]
    apply (div_lt_iff₀ (by positivity : 0 < 10 * D)).mpr
    nlinarith [hDdelta]
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ2 t beta hbeta hzero
  have hχ : χ ≠ 1 := by intro he; simp [he] at hχ2
  let H := mrtCharacterHeight q t
  have hHhalf : 1 / 2 ≤ H := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    exact hlog2.trans ((Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ 2 * b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs0 := (hchar q (χ ^ 2) hχ2 (2 * t) (1 + delta)
    (by linarith) (by linarith)).1
  have hh := mul_le_mul_of_nonneg_left (mrt_character_height_double q t) hC.le
  have hs : (-deriv (DirichletCharacter.LFunction (χ ^ 2))
      ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
      DirichletCharacter.LFunction (χ ^ 2)
        ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤ 2 * C * H := by
    calc
      _ ≤ C * (2 * H) := hs0.trans hh
      _ = _ := by ring
  have hz := hzeta delta hd hdelta0
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + 6 * C * H ≤ D * H := by
    have hZm := mul_nonneg hZ (show 0 ≤ 2 * H - 1 by linarith)
    have hdm : 0 ≤ (2 / delta0) * H := by positivity
    dsimp only [D]
    nlinarith
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * mrtCharacterHeight q t - 1 / (delta + eps)) + 2 * C * H =
        3 / delta + (3 * Z + 6 * C * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hbound := hp.trans hm
    linarith only [hbound, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (mrt_character_zero_free_arithmetic hD hH hdeq he heu)

end TwoPointCorrelations

end OAI
end U43_14

section U43_15
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

variable {q : ℕ} [NeZero q]

lemma mrt_character_physical_zero_height (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    |(mrtCharacterPhysicalPoint t rho).im| ≤ |t| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : (mrtCharacterPhysicalPoint t rho).im = t + (3 / 2 : ℝ) * rho.im := by
    simp [mrtCharacterPhysicalPoint, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * rho.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |rho.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith

lemma mrt_character_physical_zero_height_lower (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    |t| ≤ |(mrtCharacterPhysicalPoint t rho).im| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : t = (mrtCharacterPhysicalPoint t rho).im - (3 / 2 : ℝ) * rho.im := by
    simp [mrtCharacterPhysicalPoint, Complex.mul_im]
  calc
    _ = |(mrtCharacterPhysicalPoint t rho).im - (3 / 2 : ℝ) * rho.im| := congrArg abs he
    _ ≤ |(mrtCharacterPhysicalPoint t rho).im| + |(3 / 2 : ℝ) * rho.im| := abs_sub _ _
    _ = |(mrtCharacterPhysicalPoint t rho).im| + (3 / 2 : ℝ) * |rho.im| := by
      rw [abs_mul]; norm_num
    _ ≤ _ := by linarith

lemma mrt_character_physical_zero_log_height (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    mrtCharacterHeight q (mrtCharacterPhysicalPoint t rho).im ≤
      2 * mrtCharacterHeight q t := by
  have hh : Real.log (|(mrtCharacterPhysicalPoint t rho).im| + 2) ≤
      2 * Real.log (|t| + 2) := by
    calc
      _ ≤ Real.log ((|t| + 2) ^ 2) := by
        apply Real.log_le_log (by positivity)
        have h := mrt_character_physical_zero_height χ t hrho
        nlinarith [abs_nonneg t, sq_nonneg (|t|)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  rw [mrt_character_height_split, mrt_character_height_split]
  linarith

lemma mrt_character_zero_distance_of_strip {c T : ℝ} (hc : 0 < c)
    (χ : DirichletCharacter ℂ q)
    (hfree : ∀ t beta : ℝ, T ≤ |t| →
      1 - c / mrtCharacterHeight q t ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (t sigma : ℝ) (ht : T + 2 ≤ |t|)
    (hsigma : 1 - c / (4 * mrtCharacterHeight q t) ≤ sigma)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    c / (6 * mrtCharacterHeight q t) ≤ ‖mrtCharacterRealDiskPoint sigma - rho‖ := by
  let v := mrtCharacterPhysicalPoint t rho
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact mrtCharacterNormalizedZeros_physical_zero χ t hrho
  have hvt : T ≤ |v.im| := by
    have hh := mrt_character_physical_zero_height_lower χ t hrho
    change |t| ≤ |v.im| + 2 at hh
    linarith
  have hv : v.re < 1 - c / mrtCharacterHeight q v.im := by
    by_contra! h
    exact hfree v.im v.re hvt h hzero
  have hH := mrt_character_height_pos q t
  have hvH := mrt_character_height_pos q v.im
  have hlog := mrt_character_physical_zero_log_height χ t hrho
  have hinv : c / (2 * mrtCharacterHeight q t) ≤ c / mrtCharacterHeight q v.im :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * mrtCharacterHeight q t) ≤ sigma - v.re := by
    have he : c / (2 * mrtCharacterHeight q t) =
        2 * (c / (4 * mrtCharacterHeight q t)) := by ring
    rw [he] at hinv
    linarith
  have hre : (mrtCharacterRealDiskPoint sigma - rho).re =
      (2 / 3 : ℝ) * (sigma - v.re) := by
    dsimp [mrtCharacterRealDiskPoint, v, mrtCharacterPhysicalPoint]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * mrtCharacterHeight q t)) := by ring
    _ ≤ (2 / 3 : ℝ) * (sigma - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (mrtCharacterRealDiskPoint sigma - rho).re := hre.symm
    _ ≤ |(mrtCharacterRealDiskPoint sigma - rho).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _

end TwoPointCorrelations

end OAI
end U43_15
