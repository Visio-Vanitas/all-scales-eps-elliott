import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai11: 20 source units.
-/

namespace DyadicChowlaOai007

section MBoundsProgressionEdgeGate
namespace TwoPointCorrelations

def progressionEdgeGate (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))

lemma progressionEdgeGate_symmetric (h l b d : ℕ) (n m : ℤ) :
    progressionEdgeGate h l b d n m ↔ progressionEdgeGate h l b d m n := by
  simp only [progressionEdgeGate, or_comm]

lemma progressionEdgeGate_add_mul (h l b d : ℕ) (n m k : ℤ) :
    progressionEdgeGate h l b d (n + l * k) (m + l * k) ↔
      progressionEdgeGate h l b d n m := by
  unfold progressionEdgeGate
  apply exists_congr
  intro q
  have he₁ : m + l * k = n + l * k + (h * q * d : ℕ) ↔
      m = n + (h * q * d : ℕ) := by omega
  have he₂ : n + l * k = m + l * k + (h * q * d : ℕ) ↔
      n = m + (h * q * d : ℕ) := by omega
  simp only [he₁, he₂, Int.add_modulus_mul_modEq_iff]

lemma progressionEdgeGate_freeze (h l b d : ℕ) (n m a : ℤ) (k : ℕ) :
    progressionEdgeGate h l b d (n + (a + l * k)) (m + (a + l * k)) ↔
      progressionEdgeGate h l b d (n + a) (m + a) := by
  simpa only [← add_assoc] using progressionEdgeGate_add_mul h l b d (n + a) (m + a) k

end TwoPointCorrelations
end MBoundsProgressionEdgeGate

section MBoundsProgressionGateOnEdge
namespace TwoPointCorrelations

lemma progressionEdgeGate_on_edge (h l b d q : ℕ) (hh : 0 < h) (hd : 0 < d)
    (hq : 0 < q) (n : ℤ) :
    progressionEdgeGate h l b d n (n + (h * q * d : ℕ)) ↔
      Int.ModEq (l : ℤ) n (b * q * d : ℕ) := by
  constructor
  · rintro ⟨q', hf | hr⟩
    · have he : h * q * d = h * q' * d := by
        exact_mod_cast add_left_cancel hf.1
      have hq' : q = q' := Nat.eq_of_mul_eq_mul_left hh
        (Nat.eq_of_mul_eq_mul_right hd he)
      simpa only [← hq'] using hf.2
    · have hpos : (0 : ℤ) < (h * q * d : ℕ) := by positivity
      have hnneg : (0 : ℤ) ≤ (h * q' * d : ℕ) := by positivity
      omega
  · intro he
    exact ⟨q, Or.inl ⟨rfl, he⟩⟩

end TwoPointCorrelations
end MBoundsProgressionGateOnEdge

section MBoundsSpectralScale
namespace TwoPointCorrelations

lemma actual_spectral_scale_bounds (J : ℕ) (K W : ℝ) (hK : 0 ≤ K) (hW : 1 ≤ W) :
    let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
    0 ≤ R ∧ 2 * K ≤ R ∧ 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2 := by
  dsimp only
  let C := 2 * Real.exp 150 * Real.sqrt W
  have hs : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have he : 2 ≤ Real.exp 150 := by linarith [Real.add_one_le_exp (150 : ℝ)]
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos (150 : ℝ)]
  have hCJ : 1 ≤ C ^ J := one_le_pow₀ hC
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hbase : 8 * W ≤ C ^ 2 := by
    have hW0 : 0 ≤ W := by linarith
    have hx : 0 ≤ (4 * (Real.exp 150) ^ 2 - 8) * W :=
      mul_nonneg (by nlinarith) hW0
    have hsq := Real.sq_sqrt hW0
    dsimp [C]
    nlinarith
  have hpower : (8 * W) ^ J ≤ (C ^ J) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * W) hbase J
    simpa only [← pow_mul, Nat.mul_comm 2 J] using hp
  have hlarge : 2 * K * C ^ J ≤ Real.exp 1 * (2 * (K * C ^ J)) := by
    have hp := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 2 * (K * C ^ J) by positivity)
    simpa only [one_mul, mul_assoc] using hp
  refine ⟨by positivity, ?_, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * K) hCJ).trans hlarge
  · calc
      4 * K ^ 2 * (8 * W) ^ J ≤ (2 * K * C ^ J) ^ 2 := by
        have hp := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 4 * K ^ 2 by positivity)
        nlinarith
      _ ≤ _ := (sq_le_sq₀ (by positivity) (by positivity)).mpr hlarge

end TwoPointCorrelations
end MBoundsSpectralScale

section MBoundsWeightedShiftConvolution
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem weighted_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ) (D h v : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, weightedRoughFourier Z c h θ * forwardWindowPolynomial f D v θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) v θ ∂AddCircle.haarAddCircle) =
      ∑ z ∈ Z, (c z / (z : ℂ)) * ∑ m ∈ Icc 1 D, f (v + m) * g (v + m + h * z) := by
  unfold weightedRoughFourier forwardWindowPolynomial backwardWindowPolynomial
  simp_rw [fourierPolynomial_mul]
  rw [integral_fourierPolynomial]
  simp only [sum_product]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmD : m ≤ D := (mem_Icc.mp hm).2
  have ha : m + h * z ∈ Icc 1 ((2 * h + 1) * D) := by
    simp only [mem_Icc]
    constructor
    · omega
    · nlinarith [Nat.mul_le_mul_left h (hZ z hz)]
  rw [sum_eq_single (m + h * z)]
  · have he : (h : ℤ) * z + m + -(↑(m + h * z) : ℤ) = 0 := by
      push_cast
      ring
    rw [ite_eq_left he]
    rw [show v + (m + h * z) = v + m + h * z by omega]
    ring
  · intro a _ hne
    have he : ¬((h : ℤ) * z + m + -(a : ℤ) = 0) := by
      intro hh
      apply hne
      exact_mod_cast (show (a : ℤ) = m + h * z by linarith)
    exact ite_eq_right he
  · exact fun hnot => False.elim (hnot ha)

theorem summed_weighted_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ)
    (D h Y : ℕ) (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∑ v ∈ range Y, ∫ θ,
      weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
        ∂AddCircle.haarAddCircle) =
      ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, ∑ z ∈ Z,
        (c z / (z : ℂ)) * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
  simp_rw [weighted_rough_shift_convolution f g Z c D h _ hZ, mul_sum]
  calc
    _ = ∑ v ∈ range Y, ∑ m ∈ Icc 1 D, ∑ z ∈ Z,
        (c z / (z : ℂ)) * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = _ := sum_comm

end TwoPointCorrelations
end MBoundsWeightedShiftConvolution

section MBoundsWeightedThetaError
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem weighted_theta_error (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (partialCoefficientSum c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (partialCoefficientSum c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (partialCoefficientSum c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [centered_partial_summation c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (partialCoefficientSum c b - α * b)| +
        |f a * (partialCoefficientSum c a - α * a)| +
        |∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a := add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsWeightedThetaError

section MBoundsOscillatoryThetaError
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def oscillatoryReciprocalLog (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * reciprocalLog x

lemma reciprocalLog_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |reciprocalLog x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold reciprocalLog
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh

lemma reciprocalLog_deriv_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv reciprocalLog x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(reciprocalLog_hasDerivAt hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp

lemma oscillatoryReciprocalLog_hasDerivAt (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (oscillatoryReciprocalLog t)
      ((t * Real.sin (t * Real.log x) / x) * reciprocalLog x +
        (1 - Real.cos (t * Real.log x)) * deriv reciprocalLog x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (reciprocalLog_hasDerivAt hx)
  convert hh using 1
  · rfl
  · rw [(reciprocalLog_hasDerivAt hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring

lemma oscillatoryReciprocalLog_bounds (t x : ℝ) (ht : |t| ≤ 2)
    (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |oscillatoryReciprocalLog t x| ≤ 2 / x ∧
      |deriv (oscillatoryReciprocalLog t) x| ≤ 6 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 :=
    (abs_of_nonneg (one_sub_cos_bounds _).1).trans_le (one_sub_cos_bounds _).2
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ 2 / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    exact (mul_le_mul ht (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
  have hrec := reciprocalLog_size hx hl
  have hdrec := reciprocalLog_deriv_size hx hl
  constructor
  · unfold oscillatoryReciprocalLog
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(oscillatoryReciprocalLog_hasDerivAt t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 / x) * (1 / x) + 2 * (2 / x ^ 2) := add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by field_simp; ring

theorem oscillatory_theta_error (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (ht : |t| ≤ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * c n) -
      α * (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤ 10 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (ha.trans hx.1)
  suffices hh : |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * c n) -
      α * (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤ (2 * 2 + 6) * K / Real.log a by
    norm_num at hh
    exact hh
  apply weighted_theta_error c α K 2 6 a b hK (by norm_num) (by norm_num) ha hab
  · intro x hx
    exact (oscillatoryReciprocalLog_hasDerivAt t x (hx1 x hx)).differentiableAt
  · intro x hx
    have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (oscillatoryReciprocalLog t) x := by
      unfold oscillatoryReciprocalLog reciprocalLog
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  · exact fun x hx => (oscillatoryReciprocalLog_bounds t x ht (hx1 x hx) (hl x hx)).1
  · exact fun x hx => (oscillatoryReciprocalLog_bounds t x ht (hx1 x hx) (hl x hx)).2
  · exact hE

end TwoPointCorrelations
end MBoundsOscillatoryThetaError

section MBoundsCosineLogIntegral
namespace TwoPointCorrelations

open MeasureTheory
open scoped Classical

lemma integral_inverse_square (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith

lemma cosine_log_tail (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert hh using 1
    · simp only [Function.comp_def, mul_comm T]
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inverse_square a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]

lemma logarithmic_oscillation_nonneg (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, (1 - Real.cos (t * y)) / y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (ha.trans_le hy.1).le

lemma logarithmic_oscillation_lower_pos (T L : ℝ) (hT : 0 < T) (hT2 : T ≤ 2)
    (hL : 1 ≤ L) :
    Real.log (1 + L * T) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
  let A := max 1 T⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hTA : 1 ≤ T * A := by
    calc
      1 = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hAT : A * T ≤ 2 := by
    by_cases hh : 1 ≤ T⁻¹
    · simp only [A, max_eq_right hh]
      rw [inv_mul_cancel₀ hT.ne']
      norm_num
    · simpa only [A, max_eq_left (le_of_not_ge hh), one_mul] using hT2
  by_cases hLA : L < A
  · have hsmall : L * T < 1 := by
      rcases lt_max_iff.mp hLA with hh | hh
      · exact False.elim (not_lt_of_ge hL hh)
      · have hm := mul_lt_mul_of_pos_right hh hT
        simpa only [inv_mul_cancel₀ hT.ne'] using hm
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + L * T)
    have hnonneg := logarithmic_oscillation_nonneg T 1 L (by norm_num) hL
    linarith
  have hAL : A ≤ L := le_of_not_gt hLA
  have hcont (a b : ℝ) (ha : 0 < a) :
      ContinuousOn (fun y => (1 - Real.cos (T * y)) / y) (Set.Icc a b) := by
    intro y hy
    have hy0 := (ha.trans_le hy.1).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y => (1 - Real.cos (T * y)) / y) y).continuousWithinAt
  have hhead : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume 1 A :=
    (hcont 1 A (by norm_num)).intervalIntegrable_of_Icc hA1
  have htail : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume A L :=
    (hcont A L hA).intervalIntegrable_of_Icc hAL
  have hrestrict : (∫ y in A..L, (1 - Real.cos (T * y)) / y) ≤
      ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hhead htail]
    have hh := logarithmic_oscillation_nonneg T 1 A (by norm_num) hA1
    linarith
  have hi : (∫ y in A..L, (1 - Real.cos (T * y)) / y) =
      Real.log (L / A) - ∫ y in A..L, Real.cos (T * y) / y := by
    have hi₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      exact (continuousAt_const.div continuousAt_id (hA.trans_le hy.1).ne').continuousWithinAt
    have hi₂ : IntervalIntegrable (fun y : ℝ => Real.cos (T * y) / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      have hy0 := (hA.trans_le hy.1).ne'
      exact (by fun_prop (disch := assumption) :
        ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
    rw [← integral_one_div_of_pos hA hLp, ← intervalIntegral.integral_sub hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hcos := (abs_le.mp (cosine_log_tail T A L hT hA hAL hTA)).2
  have hratio : 1 ≤ L / A := (le_div_iff₀ hA).mpr (by simpa using hAL)
  have hsize : 1 + L * T ≤ 3 * (L / A) := by
    have hh := mul_le_mul_of_nonneg_right hAT (div_nonneg hLp.le hA.le)
    have he : (A * T) * (L / A) = L * T := by field_simp
    rw [he] at hh
    linarith
  have hlog : Real.log (1 + L * T) ≤ Real.log (L / A) + 2 := by
    have hh := Real.log_le_log (by positivity : 0 < 1 + L * T) hsize
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (div_pos hLp hA).ne'] at hh
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  rw [hi] at hrestrict
  linarith

theorem logarithmic_oscillation_lower (t L : ℝ) (ht : |t| ≤ 2) (hL : 1 ≤ L) :
    Real.log (1 + L * |t|) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (t * y)) / y := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have hh := logarithmic_oscillation_lower_pos |t| L (abs_pos.mpr ht0) ht hL
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with ht' | ht'
    · rw [abs_of_nonneg ht']
    · rw [abs_of_neg ht', neg_mul, Real.cos_neg]
  simpa only [hcos] using hh

end TwoPointCorrelations
end MBoundsCosineLogIntegral

section MBoundsPaddingPrimeOscillation
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma oscillatory_log_substitution (t L : ℝ) (hL : 1 ≤ L) :
    (∫ x in Real.exp 1..Real.exp L, oscillatoryReciprocalLog t x) =
      ∫ y in (1 : ℝ)..L, (1 - Real.cos (t * y)) / y := by
  have hab : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hxn (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp 1) (Real.exp L)) : 0 < x := by
    have hx' : x ∈ Set.Icc (Real.exp 1) (Real.exp L) := by
      simpa only [Set.uIcc_of_le hab] using hx
    exact (Real.exp_pos 1).trans_le hx'.1
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp 1) (Real.exp L)) :
      HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (hxn x hx).ne'
  have hdcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (Real.exp 1) (Real.exp L)) :=
    continuousOn_id.inv₀ (fun x hx => (hxn x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc (Real.exp 1) (Real.exp L)) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.Icc (Real.exp 1) (Real.exp L) := by
      simpa only [Set.uIcc_of_le hab] using hx
    have hl : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx'.1
    have hn : Real.log x ≠ 0 := (zero_lt_one.trans_le hl).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  have hh := intervalIntegral.integral_comp_mul_deriv' hderiv hdcont hg
  rw [Real.log_exp, Real.log_exp] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro x _
  unfold oscillatoryReciprocalLog reciprocalLog
  simp only [Function.comp_def, div_eq_mul_inv]
  ring

lemma modFivePrimeBand_oscillation (E : Finset ℕ) (one : Bool) (a b t : ℝ) :
    (∑ p ∈ modFivePrimeBand E one a b, (1 - Real.cos (t * Real.log p)) / p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t p * deletedModFiveLogWeight E one p := by
  rw [modFivePrimeBand, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · rw [ite_eq_left hs]
    unfold deletedModFiveLogWeight
    rw [ite_eq_left hs]
    have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    unfold oscillatoryReciprocalLog reciprocalLog
    field_simp
  · simp [deletedModFiveLogWeight, hs]

lemma padding_band_subset (E : Finset ℕ) (a L : ℝ) :
    modFivePrimeBand E false a (Real.exp L) ⊆ paddingPrimeSupply E L := by
  intro p hp
  obtain ⟨hpi, hs, he⟩ := mem_filter.mp hp
  apply mem_sdiff.mpr
  refine ⟨?_, he⟩
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hpi).2⟩, hs⟩

theorem ModFiveThetaInput.padding_oscillation (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ), 1 ≤ L → |t| ≤ 2 →
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤
        paddingOscillation (paddingPrimeSupply E L) t := by
  obtain ⟨K, hK, herror⟩ := hP.deleted_log_error E
  refine ⟨10 * K + 15 / 4, by positivity, fun L t hL ht => ?_⟩
  have hh := oscillatory_theta_error (deletedModFiveLogWeight E false)
    (modFiveDensity false) K (Real.exp 1) (Real.exp L) t hK le_rfl
      (Real.exp_le_exp.mpr hL) ht (fun x hx => by
        rw [partialSum_deletedModFive]
        apply herror false x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans hx.1)
  rw [← modFivePrimeBand_oscillation, oscillatory_log_substitution t L hL, Real.log_exp] at hh
  have hlower := (abs_le.mp hh).1
  have hmain := logarithmic_oscillation_lower t L ht hL
  have hsubset :
      (∑ p ∈ modFivePrimeBand E false (Real.exp 1) (Real.exp L),
        (1 - Real.cos (t * Real.log p)) / p) ≤ paddingOscillation (paddingPrimeSupply E L) t := by
    apply sum_le_sum_of_subset_of_nonneg (padding_band_subset E (Real.exp 1) L)
    intro p _ _
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Nat.cast_nonneg p)
  norm_num [modFiveDensity] at hlower
  linarith

lemma paddingPrimeSupply_prime {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ paddingPrimeSupply E L) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp hp).1).2.1

theorem ModFiveThetaInput.padding_small_ball (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      (paddingDifferenceLaw (paddingPrimeSupply E L)
        (fun _ hp => (paddingPrimeSupply_prime hp).two_le)).probability
          (fun x => |paddingDifferenceValue (paddingPrimeSupply E L) x| ≤ 1) ≤ C / L := by
  obtain ⟨C, _, hC⟩ := hP.padding_oscillation E
  refine ⟨20 * Real.exp ((8 / 5 : ℝ) * C + 64 / 5), by positivity, fun L hL => ?_⟩
  apply paddingDifference_small_ball _ _ L C (zero_lt_one.trans_le hL)
  intro t ht
  apply hC L t hL
  rw [abs_of_nonneg ht.1]
  linarith [ht.2]

end TwoPointCorrelations
end MBoundsPaddingPrimeOscillation

section MBoundsPaddingBinSquare
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

variable {α β : Type*} [Fintype α]

lemma average_finset_sum (μ : FiniteLaw α) (s : Finset β) (F : β → α → ℝ) :
    μ.average (fun x => ∑ b ∈ s, F b x) = ∑ b ∈ s, μ.average (F b) := by
  simp only [average, mul_sum]
  exact sum_comm

lemma partial_collision_bound (μ : FiniteLaw α) (bin : α → β) (B : Finset β) :
    (∑ b ∈ B, (μ.probability (fun x => bin x = b)) ^ 2) ≤
      μ.average (fun x => μ.probability (fun y => bin x = bin y)) := by
  calc
    _ = μ.average (fun x => μ.average (fun y =>
        ∑ b ∈ B, (if bin x = b then 1 else 0) * (if bin y = b then 1 else 0))) := by
      simp only [average_finset_sum]
      apply sum_congr rfl
      intro b _
      simpa only [probability] using square_average_eq μ (fun x => if bin x = b then 1 else 0)
    _ ≤ _ := by
      apply μ.average_mono
      intro x
      apply μ.average_mono
      intro y
      change (∑ b ∈ B, (if bin x = b then (1 : ℝ) else 0) *
        (if bin y = b then 1 else 0)) ≤ if bin x = bin y then 1 else 0
      by_cases h : bin x = bin y
      · have he (b : β) :
            (if bin x = b then (1 : ℝ) else 0) * (if bin y = b then 1 else 0) =
              (if bin x = b then 1 else 0) := by
          by_cases hx : bin x = b <;> simp [hx, ← h]
        simp_rw [he]
        rw [ite_eq_left h]
        by_cases hx : bin x ∈ B <;> simp [hx]
      · rw [ite_eq_right h]
        apply le_of_eq
        apply sum_eq_zero
        intro b _
        by_cases hx : bin x = b
        · have hy : bin y ≠ b := fun hy => h (hx.trans hy.symm)
          simp [hx, hy]
        · simp [hx]

end FiniteLaw

noncomputable def paddingBin (η c x : ℝ) : ℤ := ⌊(x + c) / η⌋

lemma paddingBin_difference {η c x y : ℝ} (hη : 0 < η)
    (h : paddingBin η c x = paddingBin η c y) : |x - y| < η := by
  have hh := Int.abs_sub_lt_one_of_floor_eq_floor h
  have he : (x + c) / η - (y + c) / η = (x - y) / η := by ring
  rw [he, abs_div, abs_of_pos hη] at hh
  exact (div_lt_one hη).mp hh

noncomputable def paddingBinMass (Q : Finset ℕ) (a : Q → Bool) (η c : ℝ) (j : ℤ) : ℝ :=
  (paddingDivisorLaw Q a).probability (fun b => paddingBin η c (paddingLog Q b) = j)

lemma padding_bin_square_small_ball (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (η c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (B : Finset ℤ) :
    (paddingAvailableLaw Q hQ).average (fun a =>
      ∑ j ∈ B, (paddingBinMass Q a η c j) ^ 2) ≤
        (paddingDifferenceLaw Q hQ).probability
          (fun x => |paddingDifferenceValue Q x| ≤ 1) := by
  calc
    _ ≤ (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).probability (fun d =>
            paddingBin η c (paddingLog Q b) = paddingBin η c (paddingLog Q d)))) := by
      apply FiniteLaw.average_mono
      intro a
      exact FiniteLaw.partial_collision_bound _ _ _
    _ ≤ (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).probability (fun d => |paddingLog Q b - paddingLog Q d| ≤ 1))) := by
      apply FiniteLaw.average_mono
      intro a
      apply FiniteLaw.average_mono
      intro b
      apply FiniteLaw.average_mono
      intro d
      by_cases h : paddingBin η c (paddingLog Q b) = paddingBin η c (paddingLog Q d)
      · have hd := (paddingBin_difference hη h).le.trans hη1
        simp [h, hd]
      · simp [h]
        split_ifs <;> norm_num
    _ = _ := padding_pair_difference_average Q hQ (fun z => if |z| ≤ 1 then 1 else 0)

theorem ModFiveThetaInput.padding_bin_square (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 →
      (paddingAvailableLaw (paddingPrimeSupply E L)
        (fun _ hp => (paddingPrimeSupply_prime hp).two_le)).average (fun a =>
          ∑ j ∈ B, (paddingBinMass (paddingPrimeSupply E L) a η c j) ^ 2) ≤ C / L := by
  obtain ⟨C, hC, hbound⟩ := hP.padding_small_ball E
  exact ⟨C, hC, fun L η c B hL hη hη1 =>
    (padding_bin_square_small_ball _ _ η c hη hη1 B).trans (hbound L hL)⟩

end TwoPointCorrelations
end MBoundsPaddingBinSquare

section MBoundsWindowPolynomialBounds
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

lemma integral_fourierPolynomial_sq_injective {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S) :
    (∫ θ, ‖fourierPolynomial S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ i ∈ S, ‖coefficient i‖ ^ 2 := by
  rw [integral_norm_fourierPolynomial_sq, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp only [ite_true, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j hj hji
    have hf : frequency i ≠ frequency j := fun he => hji (hinj hi hj he).symm
    exact ite_eq_right hf
  · exact fun hnot => False.elim (hnot hi)

lemma integral_fourierPolynomial_sq_le_card {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S)
    (hbound : ∀ i ∈ S, ‖coefficient i‖ ≤ 1) :
    (∫ θ, ‖fourierPolynomial S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ S.card := by
  rw [integral_fourierPolynomial_sq_injective S frequency coefficient hinj]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hh := hbound i hi
      have hn := norm_nonneg (coefficient i)
      nlinarith
    _ = _ := by simp

lemma continuous_forwardWindowPolynomial (f : ℕ → ℂ) (D v : ℕ) :
    Continuous (forwardWindowPolynomial f D v) := continuous_fourierPolynomial _ _ _

lemma continuous_backwardWindowPolynomial (g : ℕ → ℂ) (Q v : ℕ) :
    Continuous (backwardWindowPolynomial g Q v) := continuous_fourierPolynomial _ _ _

lemma norm_forwardWindowPolynomial_le (f : ℕ → ℂ) (hf : OneBounded f) (D v : ℕ)
    (θ : AddCircle (1 : ℝ)) : ‖forwardWindowPolynomial f D v θ‖ ≤ D := by
  apply (norm_fourierPolynomial_le _ _ _ θ).trans
  calc
    _ ≤ ∑ _m ∈ Icc 1 D, (1 : ℝ) := by
      apply sum_le_sum
      intro m hm
      have hm1 := (mem_Icc.mp hm).1
      exact hf _ (by omega)
    _ = _ := by simp

lemma norm_backwardWindowPolynomial_le (g : ℕ → ℂ) (hg : OneBounded g) (Q v : ℕ)
    (θ : AddCircle (1 : ℝ)) : ‖backwardWindowPolynomial g Q v θ‖ ≤ Q := by
  apply (norm_fourierPolynomial_le _ _ _ θ).trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 Q, (1 : ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha1 := (mem_Icc.mp ha).1
      exact hg _ (by omega)
    _ = _ := by simp

lemma integral_forwardWindowPolynomial_sq_le (f : ℕ → ℂ) (hf : OneBounded f)
    (D v : ℕ) :
    (∫ θ, ‖forwardWindowPolynomial f D v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ D := by
  have hi : Set.InjOn (fun m : ℕ => (m : ℤ)) (Icc 1 D) := by
    intro a _ b _ he
    change (a : ℤ) = (b : ℤ) at he
    exact_mod_cast he
  have hb : ∀ m ∈ Icc 1 D, ‖f (v + m)‖ ≤ 1 := by
    intro m hm
    have hm1 := (mem_Icc.mp hm).1
    exact hf _ (by omega)
  simpa only [forwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 D)
      (fun m : ℕ => (m : ℤ)) (fun m => f (v + m)) hi hb

lemma integral_backwardWindowPolynomial_sq_le (g : ℕ → ℂ) (hg : OneBounded g)
    (Q v : ℕ) :
    (∫ θ, ‖backwardWindowPolynomial g Q v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ Q := by
  have hi : Set.InjOn (fun a : ℕ => -(a : ℤ)) (Icc 1 Q) := by
    intro a _ b _ he
    exact_mod_cast neg_injective he
  have hb : ∀ a ∈ Icc 1 Q, ‖g (v + a)‖ ≤ 1 := by
    intro a ha
    have ha1 := (mem_Icc.mp ha).1
    exact hg _ (by omega)
  simpa only [backwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 Q)
      (fun a : ℕ => -(a : ℤ)) (fun a => g (v + a)) hi hb

lemma fourier_nat_at_real (m : ℕ) (θ : ℝ) :
    fourier (m : ℤ) (θ : AddCircle (1 : ℝ)) = additiveCharacter θ m := by
  rw [fourier_coe_apply]
  unfold additiveCharacter
  congr 1
  push_cast
  ring

lemma forwardWindowPolynomial_at_real (f : ℕ → ℂ) (D v : ℕ) (θ : ℝ) :
    forwardWindowPolynomial f D v (θ : AddCircle (1 : ℝ)) = shortWindowSum f D θ v := by
  unfold forwardWindowPolynomial fourierPolynomial
  simp_rw [fourier_nat_at_real]
  simpa only [Nat.zero_add, Nat.add_assoc, shortWindowSum] using
    (sum_Icc_shift (fun m => f (v + m) * additiveCharacter θ m) 0 D)

noncomputable def progressionSequence (f : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (n : ℕ) : ℂ := if (n : ZMod l) = a then f n else 0

lemma OneBounded.progressionSequence {f : ℕ → ℂ} (hf : OneBounded f)
    (l : ℕ) [NeZero l] (a : ZMod l) : OneBounded (progressionSequence f l a) := by
  intro n hn
  unfold TwoPointCorrelations.progressionSequence
  split_ifs
  · exact hf n hn
  · simp

theorem progression_window_sum_from_integral (f : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (K : ℝ)
    (hK : ∀ α, shortExponentialIntegral f (Y + 1) D α ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range Y,
      ‖forwardWindowPolynomial (progressionSequence f l a) D (v + 1) θ‖) ≤ K := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  calc
    _ = ∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
        if (n : ZMod l) = a then f n * additiveCharacter α n else 0‖ := by
      apply sum_congr rfl
      intro v _
      rw [forwardWindowPolynomial_at_real, ← norm_shortExponentialSum_eq_window,
        shortExponentialSum_at_nat]
      simp only [progressionSequence, ite_mul, zero_mul]
    _ ≤ K := progression_short_sum_from_integral f D Y l a α K hK

theorem MRTLiouvilleShortInput.progression_window_polynomials
    (hMRT : MRTLiouvilleShortInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y D l : ℕ), 10 ≤ D → D ≤ Y + 1 →
      ∀ [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖forwardWindowPolynomial (progressionSequence liouville l a) D (v + 1) θ‖) ≤
          C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro Y D l hD hDY _ a θ
  exact progression_window_sum_from_integral liouville D Y l a _
    (fun α => hbound (Y + 1) D hD hDY α) θ

end TwoPointCorrelations
end MBoundsWindowPolynomialBounds

section MBoundsModifiedShortSums
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem MRTShortExponentialInput.modified_windows
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (D : ℕ), 10 ≤ D → ∀ M : ℝ,
      ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → ℂ, Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ (l : ℕ) [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖forwardWindowPolynomial (progressionSequence b l a) D (v + 1) θ‖) /
            ((D : ℝ) * (Y + 1 : ℕ)) ≤
          C * (Real.exp (-M / 20) + mrtShortError (Y + 1) D) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro P D hD M
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfnp.eventually_mrt_lower_bound hf P D M)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop D] with Y hYN hYD
  intro b hb hbounded heq l _ a θ
  have hdist := hN₀ (Y + 1) (by omega) b hbounded heq
  have hDr : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hYr : (0 : ℝ) < (Y + 1 : ℕ) := by positivity
  apply (div_le_iff₀ (mul_pos hDr hYr)).mpr
  have hh := progression_window_sum_from_integral b D Y l a
    (C * (D : ℝ) * (Y + 1 : ℕ) *
      (Real.exp (-M / 20) + mrtShortError (Y + 1) D))
    (fun α => hbound (Y + 1) D hD (by omega) b hb hbounded M hdist α) θ
  convert hh using 1
  ring

end TwoPointCorrelations
end MBoundsModifiedShortSums

section MBoundsQualitativeShortSums
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

lemma loglog_div_log_nonneg (D : ℕ) (hD : 10 ≤ D) :
    0 ≤ Real.log (Real.log (D : ℝ)) / Real.log D := by
  have hDr : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hdlog : 1 ≤ Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  exact div_nonneg (Real.log_nonneg hdlog) (by linarith)

theorem MRTShortExponentialInput.modified_fixed_windows
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (D : ℕ), 10 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → ℂ, Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ (l : ℕ) [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖forwardWindowPolynomial (progressionSequence b l a) D (v + 1) θ‖) ≤
          C * D * Y * (Real.log (Real.log (D : ℝ)) / Real.log D + ε) := by
  obtain ⟨C, hC, hraw⟩ := hMRT.modified_windows hfnp hf
  refine ⟨2 * C, by positivity, ?_⟩
  intro P D hD ε hε
  have hehalf : 0 < ε / 2 := by positivity
  have ht : Tendsto (fun Y : ℕ => (Real.log (Y + 1 : ℕ)) ^ (-1 / (700 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show 0 < (1 / (700 : ℝ)) by norm_num)).comp
      (Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hsmall := ht.eventually (gt_mem_nhds hehalf)
  filter_upwards [hraw P D hD (-20 * Real.log (ε / 2)), hsmall,
    eventually_ge_atTop 1] with Y hy hs hY
  intro b hb hbounded heq l _ a θ
  have hval := hy b hb hbounded heq l a θ
  have he : Real.exp (-(-20 * Real.log (ε / 2)) / 20) = ε / 2 := by
    convert Real.exp_log hehalf using 1
    congr 1
    ring
  rw [he] at hval
  have hfirst := loglog_div_log_nonneg D hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hYpos : (0 : ℝ) < (Y + 1 : ℕ) := by positivity
  have hbound := (div_le_iff₀ (mul_pos hDpos hYpos)).mp hval
  have herror : ε / 2 + mrtShortError (Y + 1) D ≤
      Real.log (Real.log (D : ℝ)) / Real.log D + ε := by
    unfold mrtShortError
    linarith only [hs]
  have hYn : ((Y + 1 : ℕ) : ℝ) ≤ 2 * Y := by exact_mod_cast (show Y + 1 ≤ 2 * Y by omega)
  calc
    _ ≤ (C * (ε / 2 + mrtShortError (Y + 1) D)) * ((D : ℝ) * (Y + 1 : ℕ)) := hbound
    _ ≤ (C * (Real.log (Real.log (D : ℝ)) / Real.log D + ε)) *
        ((D : ℝ) * (Y + 1 : ℕ)) := by gcongr
    _ ≤ (C * (Real.log (Real.log (D : ℝ)) / Real.log D + ε)) *
        ((D : ℝ) * (2 * Y)) := by gcongr
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsQualitativeShortSums

section MBoundsQualitativeWindowScale
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_qualitative_window_error (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ D : ℕ,
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (C₀ * B) →
      Real.log (Real.log (D : ℝ)) / Real.log D ≤
        K * (Real.log B / B ^ (9999 / 10000 : ℝ)) := by
  have hCpos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hClog : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  refine ⟨2 * (Real.log C₀ + 1), by positivity, ?_⟩
  have hlarge := (tendsto_rpow_atTop (show 0 < (9999 / 10000 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2 * Real.log 2))
  filter_upwards [eventually_ge_atTop (Real.exp 1), hlarge] with B hB hlargeB
  intro D hDlower hDupper
  have hB₁ : 1 ≤ B := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB
  have hBp : 0 < B := zero_lt_one.trans_le hB₁
  have hlogB : 1 ≤ Real.log B := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hB
  have hA : 0 < B ^ (9999 / 10000 : ℝ) := Real.rpow_pos_of_pos hBp _
  have hDp : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hDlower
  have hlogDlo : (1 / 2 : ℝ) * B ^ (9999 / 10000 : ℝ) ≤ Real.log D := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) <
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ))) hDlower
    rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp, one_div, Real.log_inv] at ht
    linarith only [ht, hlargeB]
  have hlogDpos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le (by positivity) hlogDlo
  have hlogDhi : Real.log (D : ℝ) ≤ C₀ * B := by
    simpa only [Real.log_exp] using Real.log_le_log hDp hDupper
  have hnum : Real.log (Real.log (D : ℝ)) ≤ (Real.log C₀ + 1) * Real.log B := by
    have ht := Real.log_le_log hlogDpos hlogDhi
    rw [Real.log_mul hCpos.ne' hBp.ne'] at ht
    nlinarith only [ht, hClog, hlogB]
  calc
    _ ≤ ((Real.log C₀ + 1) * Real.log B) / Real.log D :=
      div_le_div_of_nonneg_right hnum hlogDpos.le
    _ ≤ ((Real.log C₀ + 1) * Real.log B) /
        ((1 / 2 : ℝ) * B ^ (9999 / 10000 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogDlo
    _ = _ := by ring

theorem MRTShortExponentialInput.qualitative_window_scale
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ) (D : ℕ), 10 ≤ D →
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ b : ℕ → ℂ, Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ (l : ℕ) [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖forwardWindowPolynomial (progressionSequence b l a) D (v + 1) θ‖) ≤
          K * D * Y * (Real.log B / B ^ (9999 / 10000 : ℝ)) := by
  obtain ⟨C, hC, hfixed⟩ := hMRT.modified_fixed_windows hfnp hf
  obtain ⟨K, hK, hscale⟩ := eventually_qualitative_window_error C₀ hC₀
  refine ⟨C * (K + 1), by positivity, ?_⟩
  filter_upwards [hscale, eventually_ge_atTop (Real.exp 1)] with B hs hB
  intro P D hD hDlower hDupper
  have hBpos : 0 < B := (Real.exp_pos 1).trans_le hB
  have hlogpos : 0 < Real.log B := by
    have ht : 1 ≤ Real.log B := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hB
    linarith
  have hq : 0 < Real.log B / B ^ (9999 / 10000 : ℝ) := by positivity
  filter_upwards [hfixed P D hD _ hq] with Y hy
  intro b hb hbounded heq l _ a θ
  apply (hy b hb hbounded heq l a θ).trans
  have he := hs D hDlower hDupper
  calc
    _ ≤ C * D * Y *
        (K * (Real.log B / B ^ (9999 / 10000 : ℝ)) +
          Real.log B / B ^ (9999 / 10000 : ℝ)) := by gcongr
    _ = _ := by ring

end TwoPointCorrelations
end MBoundsQualitativeWindowScale

section MBoundsRoughShiftAverage
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def roughShiftProfile (f g : ℕ → ℂ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (z : ℂ)⁻¹ * (f n * g (n + h * z))

noncomputable def roughShiftAverage (f g : ℕ → ℂ) (Z : Finset ℕ) (h Y : ℕ) : ℂ :=
  positivePrefix (roughShiftProfile f g Z h) Y / (Y : ℂ)

lemma norm_roughShiftProfile_le (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (Z : Finset ℕ) (h n : ℕ) (hn : 0 < n) :
    ‖roughShiftProfile f g Z h n‖ ≤ ∑ z ∈ Z, (z : ℝ)⁻¹ := by
  have hh := norm_weightedShiftProfile_le Z (fun z => (z : ℂ)⁻¹)
    (fun z => h * z) f g hf hg 1 0 n hn
  simpa only [weightedShiftProfile, roughShiftProfile, Nat.mod_one, ite_true,
    norm_inv, Complex.norm_natCast] using hh

lemma translated_roughShiftProfile_eq (f g : ℕ → ℂ) (Z : Finset ℕ) (D h Y : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    translatedPrefixAverage (roughShiftProfile f g Z h) Y D =
      (D : ℂ)⁻¹ * ∑ v ∈ range Y, ∫ θ,
        roughFourierPolynomial Z h θ * forwardWindowPolynomial f D (v + 1) θ *
          backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
            ∂AddCircle.haarAddCircle := by
  unfold translatedPrefixAverage
  congr 1
  calc
    _ = ∑ m ∈ Icc 1 D,
        positivePrefix (fun n => roughShiftProfile f g Z h (n + m)) Y := by
      simpa only [Nat.zero_add] using (sum_Icc_shift
        (fun m => positivePrefix (fun n => roughShiftProfile f g Z h (n + m)) Y) 0 D).symm
    _ = _ := by
      rw [summed_rough_shift_convolution f g Z D h Y hZ]
      rfl

lemma rough_window_energy_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (D Q Y : ℕ) :
    (∑ v ∈ range Y,
      Real.sqrt (∫ θ, ‖forwardWindowPolynomial f D (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle) *
      Real.sqrt (∫ θ, ‖backwardWindowPolynomial g Q (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle)) ≤ (Y : ℝ) * (Real.sqrt D * Real.sqrt Q) := by
  calc
    _ ≤ ∑ _v ∈ range Y, Real.sqrt (D : ℝ) * Real.sqrt Q := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul
        (Real.sqrt_le_sqrt (integral_forwardWindowPolynomial_sq_le f hf D (v + 1)))
        (Real.sqrt_le_sqrt (integral_backwardWindowPolynomial_sq_le g hg Q (v + 1)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp

theorem rough_convolution_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖roughFourierPolynomial Z h θ‖ ≤ U)
    (hV : (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤ K) :
    ‖∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤
      ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V := by
  have hh := fourier_region_bound (range Y) (roughFourierPolynomial Z h)
    (fun v => forwardWindowPolynomial f D (v + 1))
    (fun v => backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    (continuous_fourierPolynomial _ _ _)
    (fun v _ => continuous_forwardWindowPolynomial f D (v + 1))
    (fun v _ => continuous_backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    ε U ((2 * h + 1) * D) K hε hU (by positivity) hK hB
    (fun v _ θ => by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        norm_backwardWindowPolynomial_le g hg ((2 * h + 1) * D) (v + 1) θ) hF
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hε.le
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      rough_window_energy_sum_bound f g hf hg D ((2 * h + 1) * D) Y
  · exact mul_le_mul_of_nonneg_left hV (by positivity)

lemma normalized_translated_roughShift_bound (f g : ℕ → ℂ)
    (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) (W : ℝ)
    (hW : ‖∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤ W) :
    ‖translatedPrefixAverage (roughShiftProfile f g Z h) Y D / (Y : ℂ)‖ ≤
      W / ((Y : ℝ) * D) := by
  rw [translated_roughShiftProfile_eq f g Z D h Y hZ,
    norm_div, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ (D : ℝ)⁻¹ * W / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hYr.le
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem rough_shift_average_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖roughFourierPolynomial Z h θ‖ ≤ U)
    (hV : (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤ K) :
    ‖roughShiftAverage f g Z h Y‖ ≤
      2 * (D : ℝ) / Y * (∑ z ∈ Z, (z : ℝ)⁻¹) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V) / ((Y : ℝ) * D) := by
  let u := roughShiftProfile f g Z h
  have he := norm_normalized_translation_error u Y D hY hD
    (∑ z ∈ Z, (z : ℝ)⁻¹) (sum_nonneg (fun z _ => by positivity))
    (fun n hn => norm_roughShiftProfile_le f g hf hg Z h n hn)
  have hc := normalized_translated_roughShift_bound f g Z D h Y hD hY hZ _
    (rough_convolution_sum_bound f g hf hg Z D h Y ε U V K hε hU hK hB hV hF)
  calc
    ‖roughShiftAverage f g Z h Y‖ = ‖translatedPrefixAverage u Y D / (Y : ℂ) -
        (translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := by
      congr 1
      dsimp [roughShiftAverage, u]
      ring
    _ ≤ ‖translatedPrefixAverage u Y D / (Y : ℂ)‖ +
        ‖(translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add hc he

end TwoPointCorrelations
end MBoundsRoughShiftAverage

section MBoundsWeightedShiftAverage
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def weightedRoughShiftProfile (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (c z / (z : ℂ)) * (f n * g (n + h * z))

noncomputable def weightedRoughShiftAverage (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ) (h Y : ℕ) : ℂ :=
  positivePrefix (weightedRoughShiftProfile f g Z c h) Y / (Y : ℂ)

lemma norm_weightedRoughShiftProfile_le (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (Z : Finset ℕ) (c : ℕ → ℂ) (h n : ℕ) (hn : 0 < n) :
    ‖weightedRoughShiftProfile f g Z c h n‖ ≤ ∑ z ∈ Z, ‖c z / (z : ℂ)‖ := by
  have hh := norm_weightedShiftProfile_le Z (fun z => (c z / (z : ℂ)))
    (fun z => h * z) f g hf hg 1 0 n hn
  simpa only [weightedShiftProfile, weightedRoughShiftProfile, Nat.mod_one, ite_true] using hh

lemma translated_weightedRoughShiftProfile_eq (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    translatedPrefixAverage (weightedRoughShiftProfile f g Z c h) Y D =
      (D : ℂ)⁻¹ * ∑ v ∈ range Y, ∫ θ,
        weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
          backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
            ∂AddCircle.haarAddCircle := by
  unfold translatedPrefixAverage
  congr 1
  calc
    _ = ∑ m ∈ Icc 1 D,
        positivePrefix (fun n => weightedRoughShiftProfile f g Z c h (n + m)) Y := by
      simpa only [Nat.zero_add] using (sum_Icc_shift
        (fun m => positivePrefix (fun n => weightedRoughShiftProfile f g Z c h (n + m)) Y) 0 D).symm
    _ = _ := by
      rw [summed_weighted_rough_shift_convolution f g Z c D h Y hZ]
      rfl

theorem weighted_rough_convolution_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U)
    (hV : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤ K) :
    ‖∑ v ∈ range Y, ∫ θ,
      weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤
      ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V := by
  have hh := fourier_region_bound (range Y) (weightedRoughFourier Z c h)
    (fun v => forwardWindowPolynomial f D (v + 1))
    (fun v => backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    (continuous_fourierPolynomial _ _ _)
    (fun v _ => continuous_forwardWindowPolynomial f D (v + 1))
    (fun v _ => continuous_backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    ε U ((2 * h + 1) * D) K hε hU (by positivity) hK hB
    (fun v _ θ => by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        norm_backwardWindowPolynomial_le g hg ((2 * h + 1) * D) (v + 1) θ) hF
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hε.le
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      rough_window_energy_sum_bound f g hf hg D ((2 * h + 1) * D) Y
  · exact mul_le_mul_of_nonneg_left hV (by positivity)

lemma normalized_translated_weightedRoughShift_bound (f g : ℕ → ℂ)
    (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) (W : ℝ)
    (hW : ‖∑ v ∈ range Y, ∫ θ,
      weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤ W) :
    ‖translatedPrefixAverage (weightedRoughShiftProfile f g Z c h) Y D / (Y : ℂ)‖ ≤
      W / ((Y : ℝ) * D) := by
  rw [translated_weightedRoughShiftProfile_eq f g Z c D h Y hZ,
    norm_div, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ (D : ℝ)⁻¹ * W / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hYr.le
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem weighted_rough_shift_average_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U)
    (hV : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤ K) :
    ‖weightedRoughShiftAverage f g Z c h Y‖ ≤
      2 * (D : ℝ) / Y * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V) / ((Y : ℝ) * D) := by
  let u := weightedRoughShiftProfile f g Z c h
  have he := norm_normalized_translation_error u Y D hY hD
    (∑ z ∈ Z, ‖c z / (z : ℂ)‖) (sum_nonneg (fun z _ => by positivity))
    (fun n hn => norm_weightedRoughShiftProfile_le f g hf hg Z c h n hn)
  have hc := normalized_translated_weightedRoughShift_bound f g Z c D h Y hD hY hZ _
    (weighted_rough_convolution_sum_bound f g hf hg Z c D h Y ε U V K hε hU hK hB hV hF)
  calc
    ‖weightedRoughShiftAverage f g Z c h Y‖ = ‖translatedPrefixAverage u Y D / (Y : ℂ) -
        (translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := by
      congr 1
      dsimp [weightedRoughShiftAverage, u]
      ring
    _ ≤ ‖translatedPrefixAverage u Y D / (Y : ℂ)‖ +
        ‖(translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add hc he

end TwoPointCorrelations
end MBoundsWeightedShiftAverage

section MBoundsZeroRows
namespace TwoPointCorrelations

open Finset Matrix

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def rationalRows (B : Matrix ι ι ℤ) (S : Finset ι) :
    (ι → ℚ) →ₗ[ℚ] (S → ℚ) :=
  LinearMap.pi (fun i : S => (LinearMap.proj i.val).comp
    (B.map (Int.castRingHom ℚ)).mulVecLin)

lemma rationalRows_surjective (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (S : Finset ι) :
    Function.Surjective (rationalRows B S) := by
  have hdet : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hB
  have hu : IsUnit (B.map (Int.castRingHom ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  intro z
  let w : ι → ℚ := fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0
  obtain ⟨x, hx⟩ := hsurj w
  refine ⟨x, ?_⟩
  ext i
  change ((B.map (Int.castRingHom ℚ)) *ᵥ x) i.val = z i
  rw [hx]
  simp [w, i.property]

omit [DecidableEq ι] in
lemma rationalRows_eq_iff (B : Matrix ι ι ℤ) (S : Finset ι) (x y : ι → ℤ) :
    rationalRows B S (fun i => (x i : ℚ)) = rationalRows B S (fun i => (y i : ℚ)) ↔
      ∀ i ∈ S, (B *ᵥ (x - y)) i = 0 := by
  have hi (i : ι) :
      (((B *ᵥ (x - y)) i : ℤ) : ℚ) =
        ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i -
          ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i := by
    simp [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib]
  constructor
  · intro h i hiS
    have hx := congrFun h ⟨i, hiS⟩
    change ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i =
      ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i at hx
    have hz : (((B *ᵥ (x - y)) i : ℤ) : ℚ) = 0 := by rw [hi, hx, sub_self]
    exact_mod_cast hz
  · intro h
    ext i
    change ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i.val =
      ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i.val
    apply sub_eq_zero.mp
    rw [← hi i.val, h i.val i.property]
    simp

theorem FiniteLaw.zero_rows_probability
    (μ : ι → FiniteLaw A) (value : A → ℤ) (hvalue : Function.Injective value)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (S : Finset ι) (y : ι → A)
    (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α) :
    (FiniteLaw.independent μ).probability (fun x =>
      ∀ i ∈ S, (B *ᵥ ((fun j => value (x j)) - (fun j => value (y j)))) i = 0) ≤
        α ^ S.card := by
  have hv : Function.Injective (fun a => (value a : ℚ)) :=
    Int.cast_injective.comp hvalue
  have h := FiniteLaw.probability_linear_equations μ (fun a => (value a : ℚ)) hv
    (rationalRows B S) (rationalRows_surjective B hB S)
    (rationalRows B S (fun j => (value (y j) : ℚ))) α hα hatom
  simpa only [rationalRows_eq_iff, Fintype.card_coe] using h

end TwoPointCorrelations
end MBoundsZeroRows

section MWalksBlockOperatorSpectrum
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

noncomputable def blockEuclideanEquiv :
    (D → EuclideanSpace ℂ V) ≃L[ℂ] EuclideanSpace ℂ (D × V) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 (fun x => v x.1 x.2)
      invFun := fun v d => WithLp.toLp 2 (fun i => v (d, i))
      left_inv := by intro v; ext d i; rfl
      right_inv := by intro v; ext x; rfl
      map_add' := by intro v w; ext x; rfl
      map_smul' := by intro c v; ext x; rfl }

omit [DecidableEq D] [DecidableEq V] in
lemma blockEuclideanEquiv_apply (v : D → EuclideanSpace ℂ V) (d : D) (i : V) :
    blockEuclideanEquiv v (d, i) = v d i := rfl

omit [DecidableEq D] [DecidableEq V] in
lemma blockEuclideanEquiv_symm_apply (v : EuclideanSpace ℂ (D × V)) (d : D) (i : V) :
    blockEuclideanEquiv.symm v d i = v (d, i) := rfl

lemma blockNonbacktracking_operator_conj (A : D → Matrix V V ℝ) :
    blockEuclideanEquiv.conjContinuousAlgEquiv
      (nonbacktrackingContinuous (fun d => matrixOperator (fun i j => (A d i j : ℂ)))) =
      matrixOperator (fun i j => (blockNonbacktrackingMatrix A i j : ℂ)) := by
  ext v x
  rcases x with ⟨d, i⟩
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, blockEuclideanEquiv_apply]
  change (∑ l ∈ univ.erase d, matrixOperator (fun i j => (A l i j : ℂ))
    (blockEuclideanEquiv.symm v l)) i = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, matrixOperator_apply,
    blockEuclideanEquiv_symm_apply]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ l : D, if d ≠ l then ∑ j : V, (A l i j : ℂ) * v (l, j) else 0 := by
      have he : univ.erase d = univ.filter (fun l : D => d ≠ l) := by
        ext l
        simp [ne_comm]
      rw [he, sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      by_cases hd : d ≠ l <;> simp [blockNonbacktrackingMatrix, hd]

theorem blockNonbacktracking_spectralRadius (A : D → Matrix V V ℝ) :
    spectralRadius ℂ
      (nonbacktrackingContinuous (fun d => matrixOperator (fun i j => (A d i j : ℂ)))) =
      spectralRadius ℂ (matrixOperator (fun i j => (blockNonbacktrackingMatrix A i j : ℂ))) := by
  let e := (blockEuclideanEquiv (D := D) (V := V)).conjContinuousAlgEquiv
  have hs := AlgEquiv.spectrum_eq e
    (nonbacktrackingContinuous (fun d => matrixOperator (fun i j => (A d i j : ℂ))))
  rw [blockNonbacktracking_operator_conj] at hs
  simp only [spectralRadius_eq_of_unital, hs]

end TwoPointCorrelations
end MWalksBlockOperatorSpectrum

section MWalksBlockTestNormalization
namespace TwoPointCorrelations

lemma block_test_normalization (L K T G R S M l δ : ℝ)
    (hL : L ≠ 0) (hM : M ≠ 0) :
    l * ((3 * R) * (l * (2 * M * S)) + (M * (2 * K * T) * G) * δ) /
        (2 * L * M) =
      3 * l ^ 2 * S * R / L + l * (K / L * G * T) * δ := by
  field_simp

end TwoPointCorrelations
end MWalksBlockTestNormalization

section MWalksColumnRepresentatives
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α] {N : ℕ}

def columnRepresentativeCandidates (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)

lemma columnRepresentativeCandidates_nonempty (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (columnRepresentativeCandidates label perfect i).Nonempty := by
  dsimp only [columnRepresentativeCandidates]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

def columnRepresentative (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (columnRepresentativeCandidates label perfect i).min'
    (columnRepresentativeCandidates_nonempty label perfect i)

lemma columnRepresentative_mem (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    columnRepresentative label perfect i ∈ columnRepresentativeCandidates label perfect i :=
  min'_mem _ _

theorem columnRepresentative_label (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (columnRepresentative label perfect i) = label i := by
  have hm := columnRepresentative_mem label perfect i
  dsimp only [columnRepresentativeCandidates] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2

theorem columnRepresentative_perfect (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N)
    (h : ∃ j ∈ perfect, label j = label i) : columnRepresentative label perfect i ∈ perfect := by
  have hp : (perfect.filter (fun j => label j = label i)).Nonempty := by
    obtain ⟨j, hj, heq⟩ := h
    exact ⟨j, mem_filter.mpr ⟨hj, heq⟩⟩
  have hm := columnRepresentative_mem label perfect i
  simp only [columnRepresentativeCandidates, hp, ite_true] at hm
  exact (mem_filter.mp hm).1

theorem columnRepresentative_imperfect (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N)
    (h : ¬∃ j ∈ perfect, label j = label i) : columnRepresentative label perfect i ∉ perfect := by
  intro hm
  exact h ⟨_, hm, columnRepresentative_label label perfect i⟩

theorem columnRepresentative_eq_iff (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : columnRepresentative label perfect i = columnRepresentative label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (columnRepresentative_label label perfect i).symm.trans
      ((congrArg label h).trans (columnRepresentative_label label perfect j))
  · intro h
    have hc : columnRepresentativeCandidates label perfect i =
        columnRepresentativeCandidates label perfect j := by
      simp only [columnRepresentativeCandidates, h]
    unfold columnRepresentative
    simp only [hc]

theorem columnRepresentative_first (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N)
    (h : ¬∃ j ∈ perfect, label j = label i) (j : Fin N) (hj : label j = label i) :
    columnRepresentative label perfect i ≤ j := by
  apply min'_le
  have hp : ¬(perfect.filter (fun j => label j = label i)).Nonempty := by
    rintro ⟨k, hk⟩
    exact h ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
  simp only [columnRepresentativeCandidates, hp, ite_false]
  exact mem_filter.mpr ⟨mem_univ _, hj⟩

end TwoPointCorrelations
end MWalksColumnRepresentatives

section MBoundsCrudeWordCounting
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def slotPartitionCode (N : ℕ) (s : Setoid (Fin N)) : Fin N → Fin N :=
  columnRepresentative (fun i => @Quotient.mk _ s i) ∅

lemma slotPartitionCode_eq_iff (N : ℕ) (s : Setoid (Fin N)) (i j : Fin N) :
    slotPartitionCode N s i = slotPartitionCode N s j ↔ s.r i j := by
  exact (columnRepresentative_eq_iff (fun i => @Quotient.mk _ s i) ∅ i j).trans Quotient.eq

lemma slotPartitionCode_injective (N : ℕ) : Function.Injective (slotPartitionCode N) := by
  intro s t h
  apply Setoid.ext
  intro i j
  rw [← slotPartitionCode_eq_iff N s, ← slotPartitionCode_eq_iff N t, h]

theorem card_slotPartitions_le (N : ℕ) : Nat.card (Setoid (Fin N)) ≤ N ^ N := by
  have h := Nat.card_le_card_of_injective (slotPartitionCode N) (slotPartitionCode_injective N)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using h

abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)

theorem card_crudeWordCode (R N D : ℕ) :
    Fintype.card (CrudeWordCode R N D) = 2 ^ R * (N ^ N * (D ^ N * 2 ^ N)) := by
  simp only [CrudeWordCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

abbrev RankPairChoices (J R r : ℕ) := Fin J × (Fin r → Fin R × Fin R)

theorem card_rankPairChoices (J R r : ℕ) :
    Fintype.card (RankPairChoices J R r) = J * R ^ (2 * r) := by
  simp only [RankPairChoices, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [← pow_two, ← pow_mul]

theorem FiniteLaw.probability_exists_le {A I : Type*} [Fintype A] [Fintype I]
    (μ : FiniteLaw A) (E : I → A → Prop) :
    μ.probability (fun x => ∃ i, E i x) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [← μ.average_sum]
  apply μ.average_mono
  intro x
  by_cases hx : ∃ i, E i x
  · obtain ⟨i, hi⟩ := hx
    simp only [ite_eq_left (show ∃ j, E j x from ⟨i, hi⟩)]
    apply (le_trans ?_ (single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)))
    simp [hi]
  · simp only [ite_eq_right hx]
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)

theorem rank_pair_union_bound {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (J R r : ℕ) (E : RankPairChoices J R r → A → Prop)
    (B : ℝ) (hB : ∀ c, μ.probability (E c) ≤ B) :
    μ.probability (fun x => ∃ c, E c x) ≤ (J * R ^ (2 * r) : ℕ) * B := by
  apply (μ.probability_exists_le E).trans
  calc
    _ ≤ ∑ _c : RankPairChoices J R r, B := sum_le_sum (fun c _ => hB c)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, card_rankPairChoices]

lemma card_crudeWordCode_exp (R N D : ℕ) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (R * Real.log 2 + N * Real.log (N + 1) +
        N * Real.log (D + 1) + N * Real.log 2) := by
  have hp (n k : ℕ) : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (n + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have htwo (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [card_crudeWordCode]
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ R * (Real.exp ((N : ℝ) * Real.log (N + 1)) *
        (Real.exp ((N : ℝ) * Real.log (D + 1)) * 2 ^ N)) := by
      gcongr
      · exact hp N N
      · exact hp D N
    _ = _ := by rw [htwo, htwo, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem crudeWordCode_bound (R N D d : ℕ) (L C : ℝ)
    (hL : 1 ≤ Real.log L) (hRN : R ≤ N)
    (hslots : (N : ℝ) ≤ C * R * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hD : (D : ℝ) + 1 ≤ L ^ d) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (((d : ℝ) + 4) * C * R * (Real.log L) ^ 2) := by
  have htwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2 : Real.log 2 ≤ Real.log L := htwo.trans hL
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogD : Real.log ((D : ℝ) + 1) ≤ (d : ℝ) * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < D + 1) hD
    simpa only [Real.log_pow] using h
  have h1 : (R : ℝ) * Real.log 2 ≤ N * Real.log L :=
    mul_le_mul (by exact_mod_cast hRN) hlog2 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hlogN (show (0 : ℝ) ≤ N by positivity)
  have h3 := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ N by positivity)
  have h4 := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ N by positivity)
  have h5 := mul_le_mul_of_nonneg_right hslots (show 0 ≤ Real.log L by linarith)
  apply (card_crudeWordCode_exp R N D).trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) + 4 by positivity)
    (sub_nonneg.mpr h5)]

end TwoPointCorrelations
end MBoundsCrudeWordCounting

end DyadicChowlaOai007
