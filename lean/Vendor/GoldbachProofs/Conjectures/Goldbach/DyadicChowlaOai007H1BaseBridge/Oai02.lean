import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Tree.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai02: 19 source units.
-/

namespace DyadicChowlaOai007

section MCircuitsCircuitRestrictionFourier
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma restricted_walshCoefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (L T : Finset (Fin n)) (y : BooleanCube n) :
    walshCoefficient (fun x => f (restrictCube L y x)) T =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T),
        walshCoefficient f S * walsh (S \ L) y := by
  have hf : (fun x => f (restrictCube L y x)) = fun x =>
      ∑ S : Finset (Fin n),
        (walshCoefficient f S * walsh (S \ L) y) * walsh (S ∩ L) x := by
    funext x
    rw [← walsh_inversion f (restrictCube L y x)]
    apply sum_congr rfl
    intro S _
    rw [walsh_restrictCube]
    ring
  rw [hf]
  change cubeAverage (fun x => (∑ S : Finset (Fin n),
      (walshCoefficient f S * walsh (S \ L) y) * walsh (S ∩ L) x) * walsh T x) = _
  simp only [sum_mul]
  rw [cubeAverage_sum, sum_filter]
  apply sum_congr rfl
  intro S _
  simp only [mul_assoc, cubeAverage_mul_const, cubeAverage_walsh_mul]
  split_ifs <;> simp

lemma restriction_support_injective {n : ℕ} (L T S U : Finset (Fin n))
    (hS : S ∩ L = T) (hU : U ∩ L = T) (h : S \ L = U \ L) : S = U := by
  calc
    S = S \ L ∪ S ∩ L := (sdiff_union_inter S L).symm
    _ = U \ L ∪ U ∩ L := by rw [h, hS, hU]
    _ = U := sdiff_union_inter U L

theorem restricted_walshCoefficient_mean_sq {n : ℕ} (f : BooleanCube n → ℝ)
    (L T : Finset (Fin n)) :
    cubeAverage (fun y => (walshCoefficient (fun x => f (restrictCube L y x)) T) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T),
        (walshCoefficient f S) ^ 2 := by
  let I := (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T)
  have heq : (fun y => (walshCoefficient (fun x => f (restrictCube L y x)) T) ^ 2) =
      fun y => ∑ S ∈ I, ∑ U ∈ I,
        (walshCoefficient f S * walshCoefficient f U) *
          (walsh (S \ L) y * walsh (U \ L) y) := by
    funext y
    rw [restricted_walshCoefficient, pow_two, sum_mul]
    apply sum_congr rfl
    intro S _
    rw [mul_sum]
    apply sum_congr rfl
    intro U _
    ring
  rw [heq, cubeAverage_sum]
  apply sum_congr rfl
  intro S hS
  rw [cubeAverage_sum]
  simp_rw [cubeAverage_mul_const, cubeAverage_walsh_mul]
  rw [sum_eq_single S]
  · simp [pow_two]
  · intro U hU hUS
    have hd : S \ L ≠ U \ L := by
      intro hd
      apply hUS
      exact (restriction_support_injective L T S U
        (mem_filter.mp hS).2 (mem_filter.mp hU).2 hd).symm
    simp [hd]
  · exact fun h => (h hS).elim

theorem restricted_fourier_tail_mean {n : ℕ} (f : BooleanCube n → ℝ)
    (L : Finset (Fin n)) (t : ℕ) :
    cubeAverage (fun y => cubeAverage (fun x =>
      (f (restrictCube L y x) - walshTruncation (fun z => f (restrictCube L y z)) t x) ^ 2)) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => t < (S ∩ L).card),
        (walshCoefficient f S) ^ 2 := by
  simp_rw [walshTruncation_error]
  rw [cubeAverage_sum]
  simp_rw [restricted_walshCoefficient_mean_sq, sum_filter]
  have hsum (T : Finset (Fin n)) :
      (if t < T.card then ∑ S : Finset (Fin n),
        if S ∩ L = T then (walshCoefficient f S) ^ 2 else 0 else 0) =
      ∑ S : Finset (Fin n), if t < T.card then
        (if S ∩ L = T then (walshCoefficient f S) ^ 2 else 0) else 0 := by
    by_cases h : t < T.card <;> simp [h]
  simp_rw [hsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (S ∩ L)]
  · simp
  · intro T _ hT
    by_cases ht : t < T.card <;> simp [ht, Ne.symm hT]
  · intro h
    exact (h (mem_univ _)).elim

end TwoPointCorrelations
end MCircuitsCircuitRestrictionFourier

section MBoundsCenterDegree
namespace TwoPointCorrelations

open Finset

lemma nonneg_product_le_power_card {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (C : ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, b i ≤ C * Fintype.card ι) :
    ∏ i, b i ≤ C ^ Fintype.card ι := by
  classical
  by_cases hn : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ => (1 : ℝ)) b
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i _ => hb i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at hmean
  have hbound : (∏ i, b i) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ C :=
    hmean.trans ((div_le_iff₀ hp).mpr hsum)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun i _ => hb i)) _) hbound
    (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun i _ => hb i)) hn] at hpow
  exact hpow

noncomputable def centerMagnitude (θ : ℝ) (lit : Bool) : ℝ :=
  |(if lit then 1 else 0) - θ|

lemma centerMagnitude_nonneg (θ : ℝ) (lit : Bool) : 0 ≤ centerMagnitude θ lit :=
  abs_nonneg _

lemma centerMagnitude_le_one (θ : ℝ) (lit : Bool) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    centerMagnitude θ lit ≤ 1 := by
  cases lit <;> simp [centerMagnitude, abs_of_nonneg, abs_of_nonpos, hθ, sub_nonneg.mpr hθ1]
  all_goals linarith

lemma centerMagnitude_le_indicator_add (θ : ℝ) (lit : Bool) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    centerMagnitude θ lit ≤ (if lit then 1 else 0) + θ := by
  cases lit <;> simp [centerMagnitude, abs_of_nonneg, abs_of_nonpos, hθ, sub_nonneg.mpr hθ1]
  all_goals linarith

lemma center_family_sum_le {α : Type*} [Fintype α]
    (θ : α → ℝ) (lit : α → Bool) (hθ : ∀ p, 0 ≤ θ p) (hθ1 : ∀ p, θ p ≤ 1) :
    (∑ p, centerMagnitude (θ p) (lit p)) ≤
      (∑ p, if lit p then (1 : ℝ) else 0) + ∑ p, θ p := by
  rw [← sum_add_distrib]
  exact sum_le_sum (fun p _ => centerMagnitude_le_indicator_add _ _ (hθ p) (hθ1 p))

lemma squared_center_products_le_product
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*} [∀ i, Fintype (P i)]
    (θ : (i : ι) → P i → ℝ) (lit : (i : ι) → P i → Bool)
    (hθ : ∀ i p, 0 ≤ θ i p) (hθ1 : ∀ i p, θ i p ≤ 1) :
    (∑ x : (i : ι) → P i, (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ^ 2) ≤
      ∏ i, ((∑ p : P i, if lit i p then (1 : ℝ) else 0) + ∑ p, θ i p) := by
  classical
  calc
    _ ≤ ∑ x : (i : ι) → P i, ∏ i, centerMagnitude (θ i (x i)) (lit i (x i)) := by
      apply sum_le_sum
      intro x _
      have h0 : 0 ≤ ∏ i, centerMagnitude (θ i (x i)) (lit i (x i)) :=
        prod_nonneg (fun i _ => centerMagnitude_nonneg _ _)
      have h1 : (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ≤ 1 :=
        prod_le_one₀ (fun i _ => centerMagnitude_nonneg _ _) (fun i _ =>
          centerMagnitude_le_one _ _ (hθ i _) (hθ1 i _))
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h1 h0
    _ = ∏ i, ∑ p, centerMagnitude (θ i p) (lit i p) :=
      (Fintype.prod_sum (fun i p => centerMagnitude (θ i p) (lit i p))).symm
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg (fun p _ => centerMagnitude_nonneg _ _)
      · intro i _
        exact center_family_sum_le (θ i) (lit i) (hθ i) (hθ1 i)

lemma sum_degree_budget {ι : Type*} [Fintype ι] (ω V : ι → ℝ) (W : ℝ)
    (hV : ∀ i, V i ≤ 2 * W)
    (hdegree : ∑ i, ω i ≤ 6 * W * Fintype.card ι) :
    ∑ i, (ω i + V i) ≤ (8 * W) * Fintype.card ι := by
  have hv : (∑ i, V i) ≤ (2 * W) * Fintype.card ι := by
    calc
      _ ≤ ∑ _i : ι, 2 * W := sum_le_sum (fun i _ => hV i)
      _ = _ := by simp; ring
  rw [sum_add_distrib]
  exact (add_le_add hdegree hv).trans_eq (by ring)

theorem squared_center_products_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*} [∀ i, Fintype (P i)]
    (θ : (i : ι) → P i → ℝ) (lit : (i : ι) → P i → Bool)
    (W : ℝ)
    (hθ : ∀ i p, 0 ≤ θ i p) (hθ1 : ∀ i p, θ i p ≤ 1)
    (hV : ∀ i, ∑ p, θ i p ≤ 2 * W)
    (hdegree : (∑ i, ∑ p : P i, if lit i p then (1 : ℝ) else 0) ≤
      6 * W * Fintype.card ι) :
    (∑ x : (i : ι) → P i, (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ^ 2) ≤
      (8 * W) ^ Fintype.card ι := by
  classical
  apply (squared_center_products_le_product θ lit hθ hθ1).trans
  apply nonneg_product_le_power_card
  · intro i
    exact add_nonneg (sum_nonneg (fun p _ => by split_ifs <;> norm_num))
      (sum_nonneg (fun p _ => hθ i p))
  · exact sum_degree_budget (fun i => ∑ p : P i, if lit i p then (1 : ℝ) else 0)
      (fun i => ∑ p, θ i p) W hV hdegree

end TwoPointCorrelations
end MBoundsCenterDegree

section MBoundsDeletionErrorScale
namespace TwoPointCorrelations

open Filter

lemma deletion_comparison_error_bound (L C b d q S V : ℝ)
    (hL : 4800 ≤ L) (hC : 0 ≤ C) (hCL : C + 104 ≤ L)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hq0 : 0 ≤ q)
    (hb : b ≤ Real.exp (C * Real.log L)) (hd : d ≤ Real.exp (2 * L))
    (hq : q ≤ Real.exp (100 * L ^ 2)) (hS : 1 ≤ S) (hV : 1 ≤ V) :
    ((3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9))) /
      (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcLog := mul_le_mul_of_nonneg_left hlog hC
  have hcL := mul_le_mul_of_nonneg_right hCL hL0
  have h101 := mul_le_mul_of_nonneg_right (show (101 : ℝ) ≤ L by linarith) (sq_nonneg L)
  have hp1 : C * Real.log L + 2 * L + 100 * L ^ 2 ≤ L ^ 3 := by nlinarith
  have hp2 : C * Real.log L + 101 * L ≤ L ^ 3 := by nlinarith
  have hprod : b * d * q ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ Real.exp (C * Real.log L) * Real.exp (2 * L) * Real.exp (100 * L ^ 2) :=
        mul_le_mul (mul_le_mul hb hd hd0 (Real.exp_pos _).le) hq hq0
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (C * Real.log L + 2 * L + 100 * L ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hp1
  have hother : b * Real.exp (101 * L) ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ Real.exp (C * Real.log L) * Real.exp (101 * L) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = Real.exp (C * Real.log L + 101 * L) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hp2
  have h34 : L ^ 3 + 3 ≤ L ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (pow_nonneg hL0 3)
    have hp : 3 ≤ L ^ 3 := (show (3 : ℝ) ≤ L by linarith).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (show 1 ≤ 3 by norm_num))
    nlinarith
  have hcoefficient : 3 * b * d * q + b * Real.exp (101 * L) ≤ Real.exp (L ^ 4) := by
    calc
      _ ≤ 4 * Real.exp (L ^ 3) := by nlinarith
      _ ≤ Real.exp 3 * Real.exp (L ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (L ^ 3 + 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr h34
  have hpower : L ^ 4 + L ≤ L ^ 9 := by
    have h45 : 2 * L ^ 4 ≤ L ^ 5 := by
      have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (pow_nonneg hL0 4)
      nlinarith
    have h59 : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
    have h14 : L ≤ L ^ 4 := by
      have hh : L ^ 1 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      simpa only [pow_one] using hh
    linarith
  have hsmall : L ^ (9 / 10 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
      (show (9 / 10 : ℝ) ≤ 1 by norm_num)
  have hSV : 1 ≤ S * V := by nlinarith
  have hnonneg : 0 ≤ (3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9)) := by
    positivity
  calc
    _ ≤ (3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9)) :=
      div_le_self hnonneg hSV
    _ ≤ Real.exp (L ^ 4) * Real.exp (-(L ^ 9)) :=
      mul_le_mul_of_nonneg_right hcoefficient (Real.exp_pos _).le
    _ = Real.exp (L ^ 4 - L ^ 9) := by rw [← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem eventually_deletion_comparison_error (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ b d q S V : ℝ,
      0 ≤ b → 0 ≤ d → 0 ≤ q →
      b ≤ Real.exp (C * Real.log L) → d ≤ Real.exp (2 * L) →
      q ≤ Real.exp (100 * L ^ 2) → 1 ≤ S → 1 ≤ V →
      ((3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 4800 (C + 104))] with L hL
  intro b d q S V hb0 hd0 hq0 hb hd hq hS hV
  exact deletion_comparison_error_bound L C b d q S V
    ((le_max_left _ _).trans hL) hC ((le_max_right _ _).trans hL)
    hb0 hd0 hq0 hb hd hq hS hV

end TwoPointCorrelations
end MBoundsDeletionErrorScale

section MBoundsDeletionNormalization
namespace TwoPointCorrelations

lemma normalize_three_deletion_costs
    (F pad deg rare S V T α β δ ep ed er : ℝ)
    (hS : 1 ≤ S) (hV : 1 ≤ V) (hδ : 0 ≤ δ)
    (hF : F ≤ pad + deg + rare)
    (hpad : pad ≤ S * V * T * α + ep)
    (hdeg : deg ≤ S * V * T * β + ed)
    (hrare : rare ≤ δ + er) :
    F / (S * V) ≤ T * (α + β) + δ + (ep + ed + er) / (S * V) := by
  have hSV : 1 ≤ S * V := by nlinarith
  have hSVpos : 0 < S * V := by linarith
  have hrare' : δ ≤ S * V * δ := by nlinarith
  have hb : F ≤ S * V * (T * (α + β) + δ) + (ep + ed + er) := by nlinarith
  calc
    _ ≤ (S * V * (T * (α + β) + δ) + (ep + ed + er)) / (S * V) :=
      div_le_div_of_nonneg_right hb hSVpos.le
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hSVpos.ne']

lemma normalize_endpoint_deletion_costs
    (F pad deg rare S V T α β δ ep ed er : ℝ)
    (hS : 1 ≤ S) (hV : 1 ≤ V) (hδ : 0 ≤ δ)
    (hF : F ≤ 2 * (pad + deg + rare))
    (hpad : pad ≤ S * V * T * α + ep)
    (hdeg : deg ≤ S * V * T * β + ed)
    (hrare : rare ≤ δ + er) :
    F / (S * V) ≤ 2 * (T * (α + β) + δ + (ep + ed + er) / (S * V)) := by
  have hSVpos : 0 < S * V := mul_pos (by linarith) (by linarith)
  have hb := normalize_three_deletion_costs (pad + deg + rare) pad deg rare S V T α β δ ep ed er
    hS hV hδ le_rfl hpad hdeg hrare
  calc
    _ ≤ (2 * (pad + deg + rare)) / (S * V) := div_le_div_of_nonneg_right hF hSVpos.le
    _ = 2 * ((pad + deg + rare) / (S * V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

end TwoPointCorrelations
end MBoundsDeletionNormalization

section MBoundsFiniteProbability
namespace TwoPointCorrelations

open Finset

structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteLaw

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

noncomputable def average (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

noncomputable def probability (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)

lemma average_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))

lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]

lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]

lemma average_mul_const (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]

lemma average_comm (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → β → ℝ) :
    μ.average (fun x => ν.average (f x)) = ν.average (fun y => μ.average (fun x => f x y)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  congr 1
  funext y
  apply sum_congr rfl
  intro x _
  ring

lemma square_average_le (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 ≤ μ.average (fun x => f x ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (r := fun x => μ.weight x * f x)
    (fun x _ => μ.nonneg x)
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  simpa only [average, μ.total, one_mul] using h

lemma square_average_eq (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 = μ.average (fun x => μ.average (fun y => f x * f y)) := by
  simp only [average, pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem two_sample_bound (μ : FiniteLaw α) (ν : FiniteLaw β)
    (E : α → β → Prop) (D : α → β → β → Prop)
    (hD : ∀ c y z, E c y → E c z → D c y z) :
    (μ.average (fun c => ν.probability (E c))) ^ 2 ≤
      μ.average (fun c => ν.average (fun y => ν.probability (D c y))) := by
  classical
  apply (μ.square_average_le _).trans
  apply μ.average_mono
  intro c
  rw [probability, ν.square_average_eq]
  apply ν.average_mono
  intro y
  apply ν.average_mono
  intro z
  by_cases hy : E c y <;> by_cases hz : E c z
  · simp [hy, hz, hD c y z hy hz]
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num

noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]

lemma average_product (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.product ν).average f = μ.average (fun x => ν.average (fun y => f (x, y))) := by
  simp only [average, product, Fintype.sum_prod_type, mul_sum, mul_assoc]

noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]

lemma independent_average_product [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm

lemma probability_nonneg (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num

lemma probability_le_one (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num

lemma probability_le_atom_bound (μ : FiniteLaw α) (E : α → Prop) (a : ℝ)
    (ha : 0 ≤ a) (hatom : ∀ x, μ.weight x ≤ a)
    (hunique : ∀ x y, E x → E y → x = y) : μ.probability E ≤ a := by
  classical
  by_cases he : ∃ x, E x
  · obtain ⟨x, hx⟩ := he
    have hE (y : α) : E y ↔ y = x := ⟨fun hy => hunique y x hy hx, fun hy => hy ▸ hx⟩
    simpa [probability, average, hE] using hatom x
  · have hE (x : α) : ¬ E x := fun hx => he ⟨x, hx⟩
    simpa [probability, average, hE] using ha

end FiniteLaw

end TwoPointCorrelations
end MBoundsFiniteProbability

section MBoundsBonferroni
namespace TwoPointCorrelations

open Finset
open scoped Classical

def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x

def eventIntersection {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x

noncomputable def eventIntersectionCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if eventIntersection E S x then 1 else 0

noncomputable def truncatedEventCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionCount P E j x

lemma eventIntersectionCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    eventIntersectionCount P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => eventIntersection E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [eventIntersection]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold eventIntersectionCount
  rw [← sum_filter, hfilter]
  simp

lemma truncatedEventCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [truncatedEventCount, eventIntersectionCount_eq_choose]

lemma avoidsEvents_iff_card_zero {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]

lemma real_alternating_choose (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))

lemma alternating_choose_zero (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))

lemma even_binomial_lower (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity

lemma odd_binomial_upper (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)

theorem bonferroni_even_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ truncatedEventCount P E (2 * r) x := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using even_binomial_lower (P.filter (fun i => E i x)).card r

theorem bonferroni_odd_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using odd_binomial_upper (P.filter (fun i => E i x)).card r

lemma truncatedEventCount_odd {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x =
      truncatedEventCount P E (2 * r) x - eventIntersectionCount P E (2 * r + 1) x := by
  unfold truncatedEventCount
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring

theorem bonferroni_remainder_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        eventIntersectionCount P E (2 * r + 1) x := by
  have hh := bonferroni_odd_pointwise P E r x
  rw [truncatedEventCount_odd] at hh
  linarith

noncomputable def eventIntersectionMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (eventIntersection E S)

noncomputable def truncatedEventMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionMass μ P E j

lemma average_eventIntersectionCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (eventIntersectionCount P E j) = eventIntersectionMass μ P E j := by
  unfold eventIntersectionCount eventIntersectionMass FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]

lemma average_truncatedEventCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (truncatedEventCount P E r) = truncatedEventMass μ P E r := by
  unfold truncatedEventCount truncatedEventMass FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (eventIntersectionCount P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [average_eventIntersectionCount]

theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ truncatedEventMass μ P E (2 * r) := by
  rw [← average_truncatedEventCount]
  exact μ.average_mono (bonferroni_even_pointwise P E r)

theorem bonferroni_remainder {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    truncatedEventMass μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      eventIntersectionMass μ P E (2 * r + 1) := by
  rw [← average_truncatedEventCount, ← average_eventIntersectionCount]
  have hh := μ.average_mono (bonferroni_remainder_pointwise P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh

noncomputable def sieveIntersectionError {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S

lemma truncatedEventMass_comparison {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    truncatedEventMass μ P E r ≤ truncatedEventMass ν P F r +
      sieveIntersectionError P err r := by
  have heq : truncatedEventMass μ P E r - truncatedEventMass ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)) := by
    simp only [truncatedEventMass, eventIntersectionMass, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : truncatedEventMass μ P E r - truncatedEventMass ν P F r ≤
      sieveIntersectionError P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S))| := le_abs_self _
      _ = |μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith

theorem bonferroni_transfer {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      eventIntersectionMass ν P F (2 * r + 1) + sieveIntersectionError P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := truncatedEventMass_comparison μ ν P E F (2 * r) err herr
  have h₃ := bonferroni_remainder ν P F r
  linarith

end TwoPointCorrelations
end MBoundsBonferroni

section MBoundsLabeledForest
namespace TwoPointCorrelations

open BinaryTree

variable {V : Type*}

def forestNodes : BinaryTree V → List V
  | .nil => []
  | .node v children siblings => v :: (forestNodes children ++ forestNodes siblings)

def forestRoots : BinaryTree V → List V
  | .nil => []
  | .node v _ siblings => v :: forestRoots siblings

def forestAdjacent : BinaryTree V → V → V → Prop
  | .nil, _, _ => False
  | .node v children siblings, x, y =>
      (x = v ∧ y ∈ forestRoots children) ∨ (y = v ∧ x ∈ forestRoots children) ∨
        forestAdjacent children x y ∨ forestAdjacent siblings x y

@[simp] lemma forestNodes_length (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]

lemma forestRoots_subset (t : BinaryTree V) : forestRoots t ⊆ forestNodes t := by
  induction t with
  | nil => simp [forestRoots, forestNodes]
  | node v l r hl hr =>
      intro x hx
      simp only [forestRoots, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [forestNodes]
      · simp [forestNodes, hr hx]

lemma forestAdjacent_symm (t : BinaryTree V) (x y : V) :
    forestAdjacent t x y ↔ forestAdjacent t y x := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp only [forestAdjacent, hl, hr]; tauto

lemma forestAdjacent_mem (t : BinaryTree V) {x y : V} (h : forestAdjacent t x y) :
    x ∈ forestNodes t ∧ y ∈ forestNodes t := by
  induction t with
  | nil => exact h.elim
  | node v l r hl hr =>
      rcases h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | h | h
      · simp [forestNodes, forestRoots_subset l hy]
      · simp [forestNodes, forestRoots_subset l hx]
      · obtain ⟨hx, hy⟩ := hl h
        simp [forestNodes, hx, hy]
      · obtain ⟨hx, hy⟩ := hr h
        simp [forestNodes, hx, hy]

lemma forestAdjacent_irrefl (t : BinaryTree V) (ht : (forestNodes t).Nodup) (x : V) :
    ¬forestAdjacent t x x := by
  induction t with
  | nil => exact id
  | node v l r hl hr =>
      have hnodup := List.nodup_cons.mp ht
      have hparts := List.nodup_append.mp hnodup.2
      intro h
      rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | h | h
      · exact hnodup.1 (List.mem_append_left _ (forestRoots_subset l hx))
      · exact hnodup.1 (List.mem_append_left _ (forestRoots_subset l hx))
      · exact hl hparts.1 h
      · exact hr hparts.2.1 h

def attachForestLeaf [DecidableEq V] (parent leaf : V) : BinaryTree V → BinaryTree V
  | .nil => .nil
  | .node v children siblings =>
      if v = parent then .node v (.node leaf .nil children) siblings
      else .node v (attachForestLeaf parent leaf children) (attachForestLeaf parent leaf siblings)

lemma attachForestLeaf_of_not_mem [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (hp : parent ∉ forestNodes t) : attachForestLeaf parent leaf t = t := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      have hv : v ≠ parent := by intro h; subst v; exact hp (by simp [forestNodes])
      have hpl : parent ∉ forestNodes l := by intro h; exact hp (by simp [forestNodes, h])
      have hpr : parent ∉ forestNodes r := by intro h; exact hp (by simp [forestNodes, h])
      simp only [attachForestLeaf, ite_eq_right hv, hl hpl, hr hpr]

@[simp] lemma attachForestLeaf_roots [DecidableEq V] (parent leaf : V) (t : BinaryTree V) :
    forestRoots (attachForestLeaf parent leaf t) = forestRoots t := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      by_cases hv : v = parent <;> simp [attachForestLeaf, hv, forestRoots, hr]

lemma attachForestLeaf_nodes_perm [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) :
    (forestNodes (attachForestLeaf parent leaf t)).Perm (leaf :: forestNodes t) := by
  induction t with
  | nil => simp [forestNodes] at hp
  | node v l r hl hr =>
      have hnodup := List.nodup_cons.mp ht
      have hparts := List.nodup_append.mp hnodup.2
      by_cases hv : v = parent
      · simp only [attachForestLeaf, ite_eq_left hv, forestNodes, List.nil_append]
        exact List.Perm.swap _ _ _
      · have hp' : parent ∈ forestNodes l ∨ parent ∈ forestNodes r := by
          simpa only [forestNodes, List.mem_cons, List.mem_append, Ne.symm hv, false_or] using hp
        rcases hp' with hp' | hp'
        · have hpr : parent ∉ forestNodes r := by
            intro hpr
            exact hparts.2.2 parent hp' parent hpr rfl
          rw [attachForestLeaf, ite_eq_right hv, attachForestLeaf_of_not_mem parent leaf r hpr]
          simp only [forestNodes]
          exact ((hl hparts.1 hp').append_right _).cons v |>.trans (List.Perm.swap _ _ _)
        · have hpl : parent ∉ forestNodes l := by
            intro hpl
            exact hparts.2.2 parent hpl parent hp' rfl
          rw [attachForestLeaf, ite_eq_right hv, attachForestLeaf_of_not_mem parent leaf l hpl]
          simp only [forestNodes]
          have hperm := ((hr hparts.2.1 hp').append_left (forestNodes l)).cons v
          exact hperm.trans ((List.perm_middle.cons v).trans (List.Perm.swap _ _ _))

private lemma move_two_disjuncts (A B C D E F : Prop) :
    (A ∨ B ∨ (C ∨ E ∨ F) ∨ D) ↔ (A ∨ B ∨ C ∨ D) ∨ E ∨ F := by
  tauto

lemma attachForestLeaf_adjacent [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) (x y : V) :
    forestAdjacent (attachForestLeaf parent leaf t) x y ↔
      forestAdjacent t x y ∨ (x = parent ∧ y = leaf) ∨ (y = parent ∧ x = leaf) := by
  induction t with
  | nil => simp [forestNodes] at hp
  | node v l r hl hr =>
      have hnodup := List.nodup_cons.mp ht
      have hparts := List.nodup_append.mp hnodup.2
      by_cases hv : v = parent
      · subst v
        rw [attachForestLeaf, ite_eq_left rfl]
        simp only [forestAdjacent, forestRoots, List.mem_cons,
          List.not_mem_nil, and_false, false_or, and_or_left]
        constructor
        · rintro ((h | h) | (h | h) | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · rintro ((h | h | h | h) | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
      · have hp' : parent ∈ forestNodes l ∨ parent ∈ forestNodes r := by
          simpa only [forestNodes, List.mem_cons, List.mem_append, Ne.symm hv, false_or] using hp
        rcases hp' with hp' | hp'
        · have hpr : parent ∉ forestNodes r := by
            intro hpr
            exact hparts.2.2 parent hp' parent hpr rfl
          rw [attachForestLeaf, ite_eq_right hv, attachForestLeaf_of_not_mem parent leaf r hpr]
          simp only [forestAdjacent, attachForestLeaf_roots, hl hparts.1 hp']
          exact move_two_disjuncts _ _ _ _ _ _
        · have hpl : parent ∉ forestNodes l := by
            intro hpl
            exact hparts.2.2 parent hpl parent hp' rfl
          rw [attachForestLeaf, ite_eq_right hv, attachForestLeaf_of_not_mem parent leaf l hpl]
          simp only [forestAdjacent, hr hparts.2.1 hp', or_assoc]

lemma attachForestLeaf_nodup [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) (hf : leaf ∉ forestNodes t) :
    (forestNodes (attachForestLeaf parent leaf t)).Nodup := by
  exact (attachForestLeaf_nodes_perm parent leaf t ht hp).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hf, ht⟩)

@[simp] lemma forestNodes_map {W : Type*} (f : V → W) (t : BinaryTree V) :
    forestNodes (t.map f) = (forestNodes t).map f := by
  induction t <;> simp [BinaryTree.map, forestNodes, *]

@[simp] lemma forestRoots_map {W : Type*} (f : V → W) (t : BinaryTree V) :
    forestRoots (t.map f) = (forestRoots t).map f := by
  induction t <;> simp [BinaryTree.map, forestRoots, *]

lemma forestAdjacent_map {W : Type*} (f : V → W) (hf : Function.Injective f)
    (t : BinaryTree V) (x y : V) :
    forestAdjacent (t.map f) (f x) (f y) ↔ forestAdjacent t x y := by
  induction t <;> simp [BinaryTree.map, forestAdjacent, hf.eq_iff, *]

end TwoPointCorrelations
end MBoundsLabeledForest

section MBoundsLinearPivots
namespace TwoPointCorrelations

open Finset Submodule

theorem exists_pivot_coordinates {K ι κ : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : (ι → K) →ₗ[K] (κ → K)) (hT : Function.Surjective T) :
    ∃ S : Finset ι, S.card = Fintype.card κ ∧
      ∀ x y : ι → K, (∀ i ∉ S, x i = y i) → T x = T y → x = y := by
  classical
  let v : ι → κ → K := fun i => T (Pi.basisFun K ι i)
  have hv : span K (Set.range v) = ⊤ := by
    change span K (Set.range (T ∘ Pi.basisFun K ι)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun K ι).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hT]
  obtain ⟨η, a, ha, hspan, hind⟩ := exists_linearIndependent' K v
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K (κ → K) := Module.Basis.mk hind (by rw [hspan, hv])
  let S : Finset ι := univ.image a
  have hcard : S.card = Fintype.card κ := by
    rw [show S.card = Fintype.card η by simp [S, card_image_of_injective _ ha]]
    exact (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_pi _)
  refine ⟨S, hcard, ?_⟩
  have hreconstruct (z : ι → K) (hz : ∀ i ∉ S, z i = 0) :
      ∑ j, z (a j) • Pi.basisFun K ι (a j) = z := by
    ext i
    by_cases hi : i ∈ S
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      simp [Pi.basisFun_apply, Pi.single_apply, ha.eq_iff]
    · have hne (j : η) : a j ≠ i := by
        intro heq
        exact hi (mem_image.mpr ⟨j, mem_univ _, heq⟩)
      simp [Pi.basisFun_apply, hne, hz i hi]
  intro x y hxy hTx
  let z := x - y
  have hz (i : ι) (hi : i ∉ S) : z i = 0 := sub_eq_zero.mpr (hxy i hi)
  have hTz : T z = 0 := by simp [z, hTx]
  have hsum : ∑ j, z (a j) • (v ∘ a) j = 0 := by
    rw [show (∑ j, z (a j) • (v ∘ a) j) = T (∑ j, z (a j) • Pi.basisFun K ι (a j)) by
      simp only [map_sum, map_smul, Function.comp_apply, v]]
    rw [hreconstruct z hz, hTz]
  have hc := Fintype.linearIndependent_iff.mp hind (fun j => z (a j)) hsum
  have hz0 : z = 0 := by
    rw [← hreconstruct z hz]
    simp [hc]
  exact sub_eq_zero.mp hz0

end TwoPointCorrelations
end MBoundsLinearPivots

section MBoundsIndependentSampling
namespace TwoPointCorrelations

open Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩

omit [Fintype ι] in
@[simp] lemma joinCoordinates_mem (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]

omit [Fintype ι] in
@[simp] lemma joinCoordinates_notMem (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]

namespace FiniteLaw

variable [Fintype A]

lemma independent_probability_all (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := independent_average_product μ (fun i x => if E i x then 1 else 0)

lemma independent_weight_join (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinCoordinates_mem, joinCoordinates_notMem, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]

lemma independent_average_split (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i : {i // i ∉ S} => μ i)).average (fun y =>
        (independent (fun i : S => μ i)).average (fun x => f (joinCoordinates S x y))) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  calc
    _ = ∑ z : (S → A) × ({i // i ∉ S} → A),
        (independent μ).weight (joinCoordinates S z.1 z.2) *
          f (joinCoordinates S z.1 z.2) := by
      exact (e.symm.sum_comp (fun z => (independent μ).weight z * f z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [independent_weight_join, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring

theorem probability_le_of_determined_coordinates (μ : ι → FiniteLaw A)
    (S : Finset ι) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α)
    (E : (ι → A) → Prop)
    (hunique : ∀ x y, E x → E y → (∀ i ∉ S, x i = y i) → x = y) :
    (independent μ).probability E ≤ α ^ S.card := by
  classical
  rw [probability, independent_average_split μ S]
  apply (average_mono _ (g := fun _ => α ^ S.card) ?_).trans_eq (average_const _ _)
  intro y
  apply probability_le_atom_bound
  · exact pow_nonneg hα _
  · intro x
    change (∏ i : S, (μ i).weight (x i)) ≤ _
    simpa only [prod_const, card_univ, Fintype.card_coe] using
      prod_le_prod₀ (s := univ) (fun (i : S) _ => (μ i.val).nonneg (x i))
        (fun (i : S) _ => hatom i.val (x i))
  · intro x x' hx hx'
    have hj := hunique (joinCoordinates S x y) (joinCoordinates S x' y) hx hx'
      (fun i hi => by simp [joinCoordinates, hi])
    funext i
    simpa only [joinCoordinates_mem] using congrFun hj i

theorem probability_linear_equations {K κ : Type*} [Field K] [Fintype κ]
    (μ : ι → FiniteLaw A) (val : A → K) (hval : Function.Injective val)
    (T : (ι → K) →ₗ[K] (κ → K)) (hT : Function.Surjective T)
    (b : κ → K) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α) :
    (independent μ).probability (fun x => T (fun i => val (x i)) = b) ≤
      α ^ Fintype.card κ := by
  obtain ⟨S, hcard, hpivot⟩ := exists_pivot_coordinates T hT
  rw [← hcard]
  apply probability_le_of_determined_coordinates μ S α hα hatom
  intro x y hx hy hxy
  have heq := hpivot (fun i => val (x i)) (fun i => val (y i))
    (fun i hi => congrArg val (hxy i hi)) (hx.trans hy.symm)
  funext i
  exact hval (congrFun heq i)

end FiniteLaw

end TwoPointCorrelations
end MBoundsIndependentSampling

section MBoundsFiniteLawMapping
namespace TwoPointCorrelations.FiniteLaw

open Finset
open scoped Classical

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

lemma average_fibers (μ : FiniteLaw α) (g : α → β) (F : β → ℝ) :
    μ.average (fun x => F (g x)) = ∑ y, μ.probability (fun x => g x = y) * F y := by
  calc
    _ = μ.average (fun x => ∑ y, if g x = y then F y else 0) := by
      congr 1
      funext x
      simp
    _ = _ := by
      rw [average_sum]
      apply sum_congr rfl
      intro y _
      simp [average, probability, sum_mul, mul_ite, ite_mul]

lemma independent_average_map [DecidableEq ι] (μ : ι → FiniteLaw α)
    (ν : ι → FiniteLaw β) (g : ι → α → β)
    (hg : ∀ i y, (μ i).probability (fun x => g i x = y) = (ν i).weight y)
    (F : (ι → β) → ℝ) :
    (independent μ).average (fun x => F (fun i => g i (x i))) =
      (independent ν).average F := by
  rw [average_fibers]
  unfold average
  apply sum_congr rfl
  intro y _
  congr 1
  have he : (fun x : ι → α => (fun i => g i (x i)) = y) =
      (fun x => ∀ i, g i (x i) = y i) := by
    funext x
    exact propext funext_iff
  rw [he, independent_probability_all μ (fun i x => g i x = y i)]
  simp only [hg, independent]

noncomputable def dependentProduct (μ : FiniteLaw α) (ν : α → FiniteLaw β) :
    FiniteLaw (α × β) where
  weight x := μ.weight x.1 * (ν x.1).weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, total, mul_one]

lemma average_dependentProduct (μ : FiniteLaw α) (ν : α → FiniteLaw β)
    (F : α × β → ℝ) :
    (μ.dependentProduct ν).average F =
      μ.average (fun x => (ν x).average (fun y => F (x, y))) := by
  simp only [average, dependentProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]

end TwoPointCorrelations.FiniteLaw
end MBoundsFiniteLawMapping

section MBoundsMatrixAction
namespace TwoPointCorrelations

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixOperator (A : ι → ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

@[simp] lemma matrixOperator_apply (A : ι → ι → ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    matrixOperator A v i = ∑ j, A i j * v j := rfl

lemma matrixOperator_selfAdjoint (A : ι → ι → ℂ)
    (hA : ∀ i j, A i j = star (A j i)) : IsSelfAdjoint (matrixOperator A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  change (Matrix.toEuclideanLin A).IsSymmetric
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  ext i j
  exact (hA i j).symm

end TwoPointCorrelations
end MBoundsMatrixAction

section MBoundsMixedDifference
namespace TwoPointCorrelations

open Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

def forceCoordinates (S : Finset ι) (a x : ι → A) : ι → A := S.piecewise a x

omit [Fintype ι] [Fintype A] [DecidableEq A] in
@[simp] lemma forceCoordinates_apply (S : Finset ι) (a x : ι → A) (i : ι) :
    forceCoordinates S a x i = if i ∈ S then a i else x i := rfl

noncomputable def mixedDifference (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x)

namespace FiniteLaw

omit [DecidableEq A] in
lemma average_const_mul (μ : FiniteLaw A) (c : ℝ) (f : A → ℝ) :
    μ.average (fun x => c * f x) = c * μ.average f := by
  simp only [average, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring

omit [DecidableEq A] in
lemma abs_average_le (μ : FiniteLaw A) (f : A → ℝ) :
    |μ.average f| ≤ μ.average (fun x => |f x|) := by
  unfold average
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (μ.nonneg x)]

lemma average_singleton_pin (μ : FiniteLaw A) (a : A) (F : A → ℝ) :
    μ.average (fun x => (if x = a then (1 : ℝ) else 0) * F x) = μ.weight a * F a := by
  simp [average]

lemma singleton_centering (μ : FiniteLaw A) (a : A) (F : A → ℝ) :
    μ.average (fun x => ((if x = a then (1 : ℝ) else 0) - μ.weight a) * F x) =
      μ.weight a * μ.average (fun x => F a - F x) := by
  have hexp : μ.average (fun x => ((if x = a then (1 : ℝ) else 0) - μ.weight a) * F x) =
      μ.average (fun x => (if x = a then (1 : ℝ) else 0) * F x) - μ.weight a * μ.average F := by
    simp only [average, mul_sub, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  rw [hexp, average_singleton_pin]
  have hsub : μ.average (fun x => F a - F x) = F a - μ.average F := by
    simp only [average, mul_sub, sum_sub_distrib, ← sum_mul, μ.total, one_mul]
  rw [hsub]
  ring

lemma independent_average_pin (μ : ι → FiniteLaw A) (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x => (∏ i, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i, (μ i).weight (a i)) * F a := by
  have hpin (x : ι → A) : (∏ i, if x i = a i then (1 : ℝ) else 0) =
      if x = a then (1 : ℝ) else 0 := by
    by_cases hx : x = a
    · simp [hx]
    · have hn : ¬∀ i, x i = a i := fun h => hx (funext h)
      simp [Fintype.prod_boole, hx, hn]
  simp only [hpin]
  exact average_singleton_pin (independent μ) a F

omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma force_join (S : Finset ι) (a : ι → A)
    (x : S → A) (y : {i // i ∉ S} → A) :
    forceCoordinates S a (joinCoordinates S x y) =
      joinCoordinates S (fun i : S => a i) y := by
  funext i
  by_cases hi : i ∈ S <;> simp [forceCoordinates, piecewise, joinCoordinates, hi]

theorem independent_forcing (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x => F (forceCoordinates S a x)) := by
  rw [independent_average_split μ S]
  have hin (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x =>
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) *
          F (joinCoordinates S x y)) =
        (∏ i ∈ S, (μ i).weight (a i)) * F (joinCoordinates S (fun i : S => a i) y) := by
    have hpin := independent_average_pin (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) =
          ∏ i : S, if x i = a i then (1 : ℝ) else 0 := by
      rw [← Finset.prod_coe_sort S]
      simp only [joinCoordinates_mem]
    simp_rw [hp]
    rw [← Finset.prod_coe_sort S]
    exact hpin
  simp_rw [hin]
  rw [average_const_mul, independent_average_split μ S (fun x => F (forceCoordinates S a x))]
  congr 1
  apply congrArg (independent (fun i : {i // i ∉ S} => μ i)).average
  funext y
  simp only [force_join, average_const]

theorem exact_mixed_centering (μ : ι → FiniteLaw A) (a : ι → A)
    (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i, (μ i).weight (a i)) * (independent μ).average (mixedDifference a F) := by
  have hexp (x : ι → A) :
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
        ∏ i ∈ S, if x i = a i then (1 : ℝ) else 0 := by
    simp only [sub_eq_add_neg, Fintype.prod_add, prod_neg]
    apply sum_congr rfl
    intro S _
    ring
  have hm : (independent μ).average (mixedDifference a F) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card *
        (independent μ).average (fun x => F (forceCoordinates S a x)) := by
    unfold mixedDifference
    rw [average_sum]
    simp_rw [average_const_mul]
  simp_rw [hexp, sum_mul]
  rw [average_sum, hm, mul_sum]
  apply sum_congr rfl
  intro S _
  have hc : (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
      (∏ i ∈ S, (μ i).weight (a i)) = ∏ i, (μ i).weight (a i) := by
    rw [mul_comm, prod_mul_prod_compl]
  calc
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        (independent μ).average (fun x =>
          (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) := by
      rw [← average_const_mul]
      congr 1
      funext x
      ring
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        ((∏ i ∈ S, (μ i).weight (a i)) *
          (independent μ).average (fun x => F (forceCoordinates S a x))) := by
      rw [independent_forcing]
    _ = (-1 : ℝ) ^ Sᶜ.card *
        ((∏ i ∈ Sᶜ, (μ i).weight (a i)) * (∏ i ∈ S, (μ i).weight (a i))) *
          (independent μ).average (fun x => F (forceCoordinates S a x)) := by ring
    _ = _ := by rw [hc]; ring

theorem mixed_centering_bound (μ : ι → FiniteLaw A) (a : ι → A)
    (F : (ι → A) → ℝ) :
    |(independent μ).average (fun x =>
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)| ≤
      (∏ i, (μ i).weight (a i)) *
        (independent μ).average (fun x => |mixedDifference a F x|) := by
  rw [exact_mixed_centering, abs_mul, abs_of_nonneg
    (prod_nonneg (fun i _ => (μ i).nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_average_le _ _)
    (prod_nonneg (fun i _ => (μ i).nonneg _))

theorem exact_designated_centering {κ C : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype C] [DecidableEq C]
    (μ : ι → FiniteLaw A) (ν : κ → FiniteLaw C) (a : ι → A) (b : κ → C)
    (s : ℝ) (F : (ι → A) → (κ → C) → ℝ) :
    (independent μ).average (fun x => (independent ν).average (fun y =>
      s * (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) *
        (∏ j, if y j = b j then (1 : ℝ) else 0) * F x y)) =
      s * (∏ j, (ν j).weight (b j)) * (∏ i, (μ i).weight (a i)) *
        (independent μ).average (mixedDifference a (fun x => F x b)) := by
  have hpin (x : ι → A) :
      (independent ν).average (fun y =>
        s * (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) *
          (∏ j, if y j = b j then (1 : ℝ) else 0) * F x y) =
        s * (∏ j, (ν j).weight (b j)) *
          ((∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x b) := by
    calc
      _ = (s * (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)))) *
          (independent ν).average (fun y =>
            (∏ j, if y j = b j then (1 : ℝ) else 0) * F x y) := by
        rw [← average_const_mul]
        congr 1
        funext y
        ring
      _ = _ := by rw [independent_average_pin]; ring
  simp_rw [hpin]
  rw [average_const_mul, exact_mixed_centering]
  ring

end FiniteLaw

omit [Fintype A] [DecidableEq A] in
theorem abs_mixedDifference_le (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |mixedDifference a F x| ≤ 2 ^ Fintype.card ι := by
  unfold mixedDifference
  calc
    _ ≤ ∑ S : Finset ι, |(-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset ι, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hF (forceCoordinates S a x)
    _ = _ := by simp

omit [Fintype A] [DecidableEq A] in

theorem exists_forced_value_ne_zero (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (h : mixedDifference a F x ≠ 0) :
    ∃ S : Finset ι, F (forceCoordinates S a x) ≠ 0 := by
  by_contra! hc
  apply h
  unfold mixedDifference
  apply sum_eq_zero
  intro S _
  rw [hc S, mul_zero]

end TwoPointCorrelations
end MBoundsMixedDifference

section MBoundsNonbacktracking
open scoped BigOperators

namespace TwoPointCorrelations

section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup E] [Module ℂ E]

def nonbacktracking (B : ι → E →ₗ[ℂ] E) : (ι → E) →ₗ[ℂ] (ι → E) where
  toFun z i := ∑ j ∈ Finset.univ.erase i, B j (z j)
  map_add' x y := by
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.smul_sum, smul_sub]

theorem resolvent_transfer_injective (B : ι → E →ₗ[ℂ] E) (u : ℂ)
    (R : ι → E →ₗ[ℂ] E)
    (hR : ∀ i v, R i v + u • B i (R i v) = v)
    (hinj : Function.Injective (fun z : ι → E => z - u • nonbacktracking B z)) :
    Function.Injective (fun v : E => v - ∑ i, u • B i (R i v)) := by
  intro v w hvw
  let z : ι → E := fun i => R i (v - w)
  have hsum : ∑ i, u • B i (z i) = v - w := by
    have hs : (∑ i, u • B i (R i v)) - (∑ i, u • B i (R i w)) = v - w := by
      exact (sub_eq_sub_iff_sub_eq_sub.mp hvw).symm
    simpa only [z, map_sub, smul_sub, Finset.sum_sub_distrib] using hs
  have hkernel : z - u • nonbacktracking B z = 0 := by
    funext i
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun j => u • B j (z j)) (Finset.mem_univ i)
    have hri := hR i (v - w)
    change z i - u • (∑ j ∈ Finset.univ.erase i, B j (z j)) = 0
    rw [Finset.smul_sum]
    change z i - (∑ j ∈ Finset.univ.erase i, u • B j (z j)) = 0
    change z i + u • B i (z i) = v - w at hri
    rw [hsum] at hsplit
    exact sub_eq_zero.mpr (add_right_cancel (hri.trans hsplit.symm))
  have hz : z = 0 := hinj (by simpa using hkernel)
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hzi : R i (v - w) = 0 := by
      simpa [z] using congrFun hz i
    have hvwzero := hR i (v - w)
    rw [hzi, map_zero, smul_zero, add_zero] at hvwzero
    exact sub_eq_zero.mp hvwzero.symm
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simpa using hvw

end

end TwoPointCorrelations
end MBoundsNonbacktracking

section MBoundsPaddedListCode
namespace TwoPointCorrelations

variable {α : Type*} {N : ℕ}

def paddedListCode (l : List α) (h : l.length ≤ N) (default : α) : Fin N → α :=
  fun i => (l ++ List.replicate (N - l.length) default)[i.val]'(by
    simp only [List.length_append, List.length_replicate]
    omega)

@[simp] theorem paddedListCode_ofFn (l : List α) (h : l.length ≤ N) (default : α) :
    List.ofFn (paddedListCode l h default) = l ++ List.replicate (N - l.length) default := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, paddedListCode]

end TwoPointCorrelations
end MBoundsPaddedListCode

section MBoundsPaddingSum
open scoped BigOperators

namespace TwoPointCorrelations

def paddingMass (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) : ℕ → ℕ → ℤ → ℝ
  | 0, _, _ => 1
  | m + 1, i, n => ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q)

theorem paddingMass_le (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ i n q, q ∈ Q → 0 ≤ weight i n q)
    (hrow : ∀ i n, ∑ q ∈ Q, weight i n q ≤ K)
    (m i : ℕ) (n : ℤ) : paddingMass Q weight next m i n ≤ K ^ m := by
  induction m generalizing i n with
  | zero => simp [paddingMass]
  | succ m ih =>
    calc
      paddingMass Q weight next (m + 1) i n =
          ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q) := rfl
      _ ≤ ∑ q ∈ Q, weight i n q * K ^ m := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (ih _ _) (hweight i n q hq)
      _ = (∑ q ∈ Q, weight i n q) * K ^ m := by rw [Finset.sum_mul]
      _ ≤ K * K ^ m := mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK _)
      _ = K ^ (m + 1) := by ring

noncomputable def cutPaddingWeight (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (i : ℕ) (n : ℤ) (q : ℕ) : ℝ :=
  if (∑ r ∈ Q, raw i n r) ≤ K then raw i n q else 0

theorem cutPaddingWeight_nonneg (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (hraw : ∀ i n q, q ∈ Q → 0 ≤ raw i n q)
    (i : ℕ) (n : ℤ) (q : ℕ) (hq : q ∈ Q) :
    0 ≤ cutPaddingWeight Q raw K i n q := by
  unfold cutPaddingWeight
  split_ifs
  · exact hraw i n q hq
  · exact le_rfl

theorem cutPaddingWeight_row (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (i : ℕ) (n : ℤ) :
    ∑ q ∈ Q, cutPaddingWeight Q raw K i n q ≤ K := by
  by_cases h : (∑ r ∈ Q, raw i n r) ≤ K
  · simp [cutPaddingWeight, h]
  · simp [cutPaddingWeight, h, hK]

theorem cut_paddingMass_le (Q : Finset ℕ) (raw : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hraw : ∀ i n q, q ∈ Q → 0 ≤ raw i n q)
    (m i : ℕ) (n : ℤ) :
    paddingMass Q (cutPaddingWeight Q raw K) next m i n ≤ K ^ m := by
  exact paddingMass_le Q _ next K hK (cutPaddingWeight_nonneg Q raw K hraw)
    (cutPaddingWeight_row Q raw K hK) m i n

end TwoPointCorrelations
end MBoundsPaddingSum

section MBoundsPartialCentering
namespace TwoPointCorrelations

open Finset

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

noncomputable def selectedMixedDifference (S : Finset ι) (a : ι → A)
    (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  mixedDifference (fun i : S => a i)
    (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i)

omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma selectedMixedDifference_join (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (x : S → A) (y : {i // i ∉ S} → A) :
    selectedMixedDifference S a F (joinCoordinates S x y) =
      mixedDifference (fun i : S => a i) (fun z => F (joinCoordinates S z y)) x := by
  simp only [selectedMixedDifference, joinCoordinates_mem, joinCoordinates_notMem]

omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma selectedMixedDifference_bound (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |selectedMixedDifference S a F x| ≤ 2 ^ S.card := by
  simpa only [selectedMixedDifference, Fintype.card_coe] using
    abs_mixedDifference_le (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun z => hF _) (fun i : S => x i)

namespace FiniteLaw

theorem exact_selected_centering (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (selectedMixedDifference S a F) := by
  rw [independent_average_split μ S]
  have hinner (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x : S → A =>
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) * F (joinCoordinates S x y)) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent (fun i : S => μ i)).average
          (mixedDifference (fun i : S => a i) (fun x => F (joinCoordinates S x y))) := by
    have hh := exact_mixed_centering (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) =
        ∏ i : S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
      rw [← prod_coe_sort S]
      simp only [joinCoordinates_mem]
    simp_rw [hp]
    rw [← prod_coe_sort S]
    exact hh
  simp_rw [hinner]
  rw [average_const_mul, independent_average_split μ S (selectedMixedDifference S a F)]
  simp only [selectedMixedDifference_join]

theorem exact_selected_designation (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)) =
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average
          (selectedMixedDifference S a (fun x => F (forceCoordinates T b x))) := by
  rw [independent_forcing μ T b]
  have hp (x : ι → A) :
      (∏ i ∈ S, ((if forceCoordinates T b x i = a i then (1 : ℝ) else 0) -
        (μ i).weight (a i))) =
      ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
    apply prod_congr rfl
    intro i hi
    have hiT : i ∉ T := fun hiT => (disjoint_left.mp hST hi hiT)
    simp only [forceCoordinates_apply, hiT, ite_false]
  simp_rw [hp]
  rw [exact_selected_centering μ S a]
  ring

theorem selected_designation_bound (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    |(independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))| ≤
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x =>
          |selectedMixedDifference S a (fun x => F (forceCoordinates T b x)) x|) := by
  rw [exact_selected_designation μ S T hST a b F, abs_mul,
    abs_of_nonneg (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))]
  exact mul_le_mul_of_nonneg_left (abs_average_le _ _)
    (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))

end FiniteLaw

end TwoPointCorrelations
end MBoundsPartialCentering

section MBoundsPreorderNumbering
namespace TwoPointCorrelations

open BinaryTree

variable {V W : Type*}

lemma forest_map_congr (t : BinaryTree V) (f g : V → W)
    (h : ∀ x ∈ forestNodes t, f x = g x) : t.map f = t.map g := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      simp only [BinaryTree.map]
      congr 1
      · exact h v (by simp [forestNodes])
      · exact hl (fun x hx => h x (by simp [forestNodes, hx]))
      · exact hr (fun x hx => h x (by simp [forestNodes, hx]))

@[simp] lemma forest_numNodes_map (f : V → W) (t : BinaryTree V) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [BinaryTree.map, *]

def numberForest : BinaryTree V → ℕ → BinaryTree ℕ
  | .nil, _ => .nil
  | .node _ l r, start =>
      .node start (numberForest l (start + 1)) (numberForest r (start + 1 + l.numNodes))

@[simp] lemma numberForest_map (f : V → W) (t : BinaryTree V) (start : ℕ) :
    numberForest (t.map f) start = numberForest t start := by
  induction t generalizing start <;> simp [BinaryTree.map, numberForest, *]

lemma numberForest_eq_map_idxOf [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (start : ℕ) :
    numberForest t start = t.map (fun v => start + (forestNodes t).idxOf v) := by
  induction t generalizing start with
  | nil => rfl
  | node v l r hl hr =>
      have hn := List.nodup_cons.mp ht
      have hp := List.nodup_append.mp hn.2
      simp only [numberForest, BinaryTree.map]
      congr 1
      · simp [forestNodes]
      · rw [hl hp.1 (start + 1)]
        apply forest_map_congr
        intro x hx
        have hv : v ≠ x := by intro heq; subst x; exact hn.1 (List.mem_append_left _ hx)
        simp only [forestNodes, List.idxOf_cons_ne _ hv, List.idxOf_append_of_mem hx]
        omega
      · rw [hr hp.2.1 (start + 1 + l.numNodes)]
        apply forest_map_congr
        intro x hx
        have hv : v ≠ x := by intro heq; subst x; exact hn.1 (List.mem_append_right _ hx)
        have hxl : x ∉ forestNodes l := by
          intro hxl
          exact hp.2.2 x hxl x hx rfl
        simp only [forestNodes, List.idxOf_cons_ne _ hv, List.idxOf_append_of_notMem hxl,
          forestNodes_length]
        omega

theorem numberForest_eq_of_same_shape (t : BinaryTree V) (s : BinaryTree W)
    (hts : t.map (fun _ => ()) = s.map (fun _ => ())) (start : ℕ) :
    numberForest t start = numberForest s start := by
  have h := congrArg (fun a => numberForest a start) hts
  simpa only [numberForest_map] using h

lemma preorder_index_injective [DecidableEq V] (t : BinaryTree V)
    (hcover : ∀ v, v ∈ forestNodes t) :
    Function.Injective (fun v => (forestNodes t).idxOf v) := by
  intro x y hxy
  exact (List.idxOf_inj (hcover x)).mp hxy

theorem numberForest_adjacent [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) (x y : V) :
    forestAdjacent (numberForest t 0) ((forestNodes t).idxOf x) ((forestNodes t).idxOf y) ↔
      forestAdjacent t x y := by
  rw [numberForest_eq_map_idxOf t ht 0]
  simpa only [zero_add] using forestAdjacent_map
    (fun v => (forestNodes t).idxOf v) (preorder_index_injective t hcover) t x y

end TwoPointCorrelations
end MBoundsPreorderNumbering

section MBoundsPrimeReciprocalLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeHarmonicMass (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹

noncomputable def primeReciprocalLaw (P : Finset ℕ) (hV : 0 < primeHarmonicMass P) : FiniteLaw P where
  weight p := (p.val : ℝ)⁻¹ / primeHarmonicMass P
  nonneg p := div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hV.le
  total := by
    rw [← sum_div]
    exact div_self hV.ne'

lemma primeReciprocalLaw_atom_le (P : Finset ℕ) (hV : 0 < primeHarmonicMass P)
    (H : ℕ) (hH : 0 < H) (hlo : ∀ p ∈ P, H ≤ p) (p : P) :
    (primeReciprocalLaw P hV).weight p ≤ (primeHarmonicMass P * H)⁻¹ := by
  have hp : (H : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hlo _ p.property
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ (H : ℝ)⁻¹ / primeHarmonicMass P :=
      div_le_div_of_nonneg_right (inv_anti₀ hH' hp) hV.le
    _ = _ := by rw [div_eq_mul_inv, mul_inv_rev]

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma primeReciprocalLaw_mass_product (P : Finset ℕ) (hV : 0 < primeHarmonicMass P)
    (x : α → P) :
    primeHarmonicMass P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => primeReciprocalLaw P hV)).weight x =
      ∏ z, ((x z).val : ℝ)⁻¹ := by
  change primeHarmonicMass P ^ Fintype.card α *
    (∏ z, ((x z).val : ℝ)⁻¹ / primeHarmonicMass P) = _
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hV.ne')

lemma primeReciprocalLaw_restore (P : Finset ℕ) (hV : 0 < primeHarmonicMass P)
    (E : (α → P) → Prop) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) =
      primeHarmonicMass P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => primeReciprocalLaw P hV)).probability E := by
  classical
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx, ite_true, mul_one]
    exact (primeReciprocalLaw_mass_product P hV x).symm
  · simp only [hx, ite_false, mul_zero]

lemma primeReciprocalLaw_restore_bound (P : Finset ℕ) (hV : 0 < primeHarmonicMass P)
    (E : (α → P) → Prop) (B : ℝ)
    (hB : (FiniteLaw.independent (fun _ : α => primeReciprocalLaw P hV)).probability E ≤ B) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      primeHarmonicMass P ^ Fintype.card α * B := by
  rw [primeReciprocalLaw_restore P hV E]
  exact mul_le_mul_of_nonneg_left hB (pow_nonneg hV.le _)

end TwoPointCorrelations
end MBoundsPrimeReciprocalLaw

section MBoundsCrudeHarmonicMass
namespace TwoPointCorrelations

open Finset

lemma primeHarmonicMass_le_one_add_log (P : Finset ℕ) (B : ℕ)
    (hpos : ∀ p ∈ P, 1 ≤ p) (hB : ∀ p ∈ P, p ≤ B) :
    primeHarmonicMass P ≤ 1 + Real.log B := by
  have heq : primeHarmonicMass P = ∑ p ∈ P, (p : ℝ)⁻¹ := by
    simpa only [primeHarmonicMass, Finset.attach_eq_univ] using
      (Finset.sum_attach P (fun p : ℕ => (p : ℝ)⁻¹))
  rw [heq]
  calc
    _ ≤ ∑ p ∈ Icc 1 B, (p : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_Icc.mpr ⟨hpos p hp, hB p hp⟩
      · intro p _ _
        positivity
    _ = (harmonic B : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log B

lemma primeHarmonicMass_le_one_add_scale (P : Finset ℕ) (B : ℕ) (L : ℝ)
    (hpos : ∀ p ∈ P, 1 ≤ p) (hB : ∀ p ∈ P, p ≤ B)
    (hBpos : 0 < B) (hscale : (B : ℝ) ≤ Real.exp L) :
    primeHarmonicMass P ≤ 1 + L := by
  apply (primeHarmonicMass_le_one_add_log P B hpos hB).trans
  have h := Real.log_le_log (by exact_mod_cast hBpos) hscale
  rw [Real.log_exp] at h
  linarith

noncomputable def crudePaddingWeight (q : ℕ) : ℝ := 4 ^ q.primeFactors.card

lemma crudePaddingWeight_le (q : ℕ) (L : ℝ) (hL : 0 < L)
    (hq : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    crudePaddingWeight q ≤ L ^ (100 * Real.log 4) := by
  have hfour : (0 : ℝ) < 4 := by norm_num
  unfold crudePaddingWeight
  calc
    _ = Real.exp ((q.primeFactors.card : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log hfour]
    _ ≤ Real.exp (Real.log L * (100 * Real.log 4)) := by
      apply Real.exp_le_exp.mpr
      have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hq hl4]
    _ = _ := (Real.rpow_def_of_pos hL _).symm

end TwoPointCorrelations
end MBoundsCrudeHarmonicMass

end DyadicChowlaOai007
