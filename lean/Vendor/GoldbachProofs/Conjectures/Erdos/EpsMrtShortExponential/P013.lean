import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LSeries.Basic
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P007

section U13_0
namespace OAI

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

end OAI
end U13_0

section U13_1
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma Multiplicative.one_zero_or_one {F : ℕ → ℂ} (hF : Multiplicative F) :
    F 1 = 0 ∨ F 1 = 1 := by
  apply eq_zero_or_one_of_sq_eq_self
  simpa only [pow_two,one_mul] using
    (hF 1 1 Nat.one_pos Nat.one_pos (by decide)).symm

lemma Multiplicative.zero_of_one_zero {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) {n : ℕ} (hn : 0 < n) : F n = 0 := by
  have hh := hF 1 n Nat.one_pos hn (Nat.coprime_one_left n)
  simpa only [one_mul,hF1,zero_mul] using hh

lemma shortExponentialSum_of_one_zero {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) (H : ℕ) (α x : ℝ) :
    shortExponentialSum F H α x = 0 := by
  unfold shortExponentialSum
  apply sum_eq_zero
  intro n hn
  have hp : 0 < n := by have hh := (mem_Icc.mp hn).1; omega
  rw [hF.zero_of_one_zero hF1 hp,zero_mul]

lemma shortExponentialIntegral_of_one_zero {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) (X H : ℕ) (α : ℝ) :
    shortExponentialIntegral F X H α = 0 := by
  unfold shortExponentialIntegral
  simp only [shortExponentialSum_of_one_zero hF hF1,norm_zero,
    intervalIntegral.integral_zero]

end TwoPointCorrelations

end OAI
end U13_1

section U13_2
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped ComplexConjugate

lemma mrt_exp_sub_square_monotone : Monotone (fun x : ℝ => Real.exp x - x ^ 2) := by
  apply monotone_of_hasDerivAt_nonneg
    (f' := fun x => Real.exp x - 2 * x)
  · intro x
    convert (Real.hasDerivAt_exp x).sub ((hasDerivAt_id x).pow 2) using 1 <;>
      first | rfl | norm_num
  · intro x
    exact sub_nonneg.mpr Real.two_mul_le_exp

theorem mrt_exp_cos_inequality (a θ : ℝ) :
    Real.exp a + Real.exp (-a) - 2 * Real.cos θ ≤
      Real.exp (Real.sqrt (a ^ 2 + θ ^ 2)) := by
  have hs : 0 ≤ a ^ 2 + θ ^ 2 := by positivity
  have ha : |a| ≤ Real.sqrt (a ^ 2 + θ ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg θ])
  have hm := mrt_exp_sub_square_monotone ha
  change Real.exp |a| - |a| ^ 2 ≤
    Real.exp (Real.sqrt (a ^ 2 + θ ^ 2)) - Real.sqrt (a ^ 2 + θ ^ 2) ^ 2 at hm
  rw [sq_abs, Real.sq_sqrt hs] at hm
  have he : Real.exp a + Real.exp (-a) ≤ Real.exp |a| + 1 := by
    by_cases ha0 : 0 ≤ a
    · rw [abs_of_nonneg ha0]
      have hh : Real.exp (-a) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith : -a ≤ 0)
      linarith
    · rw [abs_of_neg (lt_of_not_ge ha0)]
      have hh : Real.exp a ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (le_of_not_ge ha0)
      linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

lemma mrt_exp_difference_square (z : ℂ) :
    ‖Complex.exp (z / 2) - Complex.exp (-z / 2)‖ ^ 2 =
      Real.exp z.re + Real.exp (-z.re) - 2 * Real.cos z.im := by
  have hp : z / 2 + conj (-z / 2) = (z.im : ℂ) * Complex.I := by
    simp only [map_div₀, map_neg, map_ofNat]
    apply Complex.ext
    · simp
      ring
    · simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.norm_exp, Complex.norm_exp, ← Complex.exp_conj, ← Complex.exp_add, hp]
  have h1 : Real.exp (z / 2).re ^ 2 = Real.exp z.re := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp
    ring
  have h2 : Real.exp (-z / 2).re ^ 2 = Real.exp (-z.re) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp
    ring
  rw [h1, h2]
  simp [Complex.exp_re]

theorem mrt_exp_difference_bound (z : ℂ) :
    ‖Complex.exp (z / 2) - Complex.exp (-z / 2)‖ ≤ Real.exp (‖z‖ / 2) := by
  have hsq := mrt_exp_cos_inequality z.re z.im
  rw [← Complex.norm_eq_sqrt_sq_add_sq, ← mrt_exp_difference_square] at hsq
  have he : Real.exp (‖z‖ / 2) ^ 2 = Real.exp ‖z‖ := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← he] at hsq
  nlinarith [norm_nonneg (Complex.exp (z / 2) - Complex.exp (-z / 2)),
    Real.exp_pos (‖z‖ / 2)]

theorem mrt_normalized_band_bound (z : ℂ) (M : ℝ) (hM : ‖z‖ ≤ M) :
    ‖Complex.exp (z / 2) - Complex.exp (-z / 2)‖ * Real.exp (-M / 2) ≤ 1 := by
  calc
    _ ≤ Real.exp (M / 2) * Real.exp (-M / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (mrt_exp_difference_bound z).trans (Real.exp_le_exp.mpr (by linarith))
    _ = 1 := by rw [← Real.exp_add, show M / 2 + -M / 2 = 0 by ring, Real.exp_zero]

theorem mrt_normalized_bands_bound {ι : Type*} (J : Finset ι)
    (z : ι → ℂ) (M : ι → ℝ) (hM : ∀ j ∈ J, ‖z j‖ ≤ M j) :
    (∏ j ∈ J, ‖Complex.exp (z j / 2) - Complex.exp (-z j / 2)‖ *
      Real.exp (-M j / 2)) ≤ 1 := by
  exact prod_le_one₀ (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun j hj => mrt_normalized_band_bound (z j) (M j) (hM j hj))

end TwoPointCorrelations

end OAI
end U13_2

section U13_3
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Finset
open scoped BigOperators Classical

lemma halasz_weighted_symmetric_row_bound {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℝ) (w v : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, (v i * w i) * (v j * w j) * K i j) ≤
      C * ∑ i ∈ S, (v i) ^ 2 * w i := by
  have he : (∑ i ∈ S, ∑ j ∈ S,
      ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j)) =
      ∑ i ∈ S, (v i) ^ 2 * w i * ∑ j ∈ S, w j * K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S)
      (f := fun i j => (v j) ^ 2 / 2 * (w i * w j * K i j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hv : v i * v j ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (v i - v j)]
      convert mul_le_mul_of_nonneg_right hv
        (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)) using 1; ring
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * w i * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (sq_nonneg _) (hw i hi))
    _ = _ := by rw [← sum_mul, mul_comm]

theorem halasz_weighted_mean_square_of_rows {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t : ℝ, Real.exp (-|t| / T) *
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (mrt_weighted_mean_square_le S _ freq hT).trans
  have hn (i : ι) (hi : i ∈ S) : ‖a i * (w i : ℂ)‖ = ‖a i‖ * w i := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have he : (∑ i ∈ S, ∑ j ∈ S, ‖a i * (w i : ℂ)‖ * ‖a j * (w j : ℂ)‖ *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2))) =
      ∑ i ∈ S, ∑ j ∈ S, (‖a i‖ * w i) * (‖a j‖ * w j) *
      (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hn i hi, hn j hj]
  rw [he]
  apply halasz_weighted_symmetric_row_bound S _ w (fun i => ‖a i‖) C hw
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j) ^ 2 = (freq j - freq i) ^ 2 by ring]

theorem halasz_mean_square_of_weighted_rows {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (w freq : ι → ℝ) {T C : ℝ} (hT : 0 < T)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S,
      ∑ j ∈ S, w j * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) ≤ C) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S (fun i => a i * (w i : ℂ)) freq t‖ ^ 2) ≤
      Real.exp 1 * C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i := by
  apply (mrt_unweighted_mean_square_le S _ freq hT).trans
  calc
    _ ≤ Real.exp 1 * (C * ∑ i ∈ S, ‖a i‖ ^ 2 * w i) :=
      mul_le_mul_of_nonneg_left
        (halasz_weighted_mean_square_of_rows S a w freq hT hw hrow) (Real.exp_pos _).le
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U13_3

section U13_4
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Finset
open scoped BigOperators

theorem mrt_dirichlet_mean_square_subset (S : Finset ℕ) {N : ℕ}
    (hS : S ⊆ Ioc 0 N) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ S,
      (∑ n ∈ S, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) := by
        apply sum_congr rfl
        intro n _
        have he (a b : ℝ) : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
        simp only [he]
      _ ≤ _ := mrt_logarithmic_kernel_row hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      mrt_unweighted_mean_square_le _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mrt_weighted_mean_square_of_rows _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring

noncomputable def mrtDyadicPolynomial (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial (Ioc N (2 * N))
    (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t

set_option maxHeartbeats 800000 in
lemma mrt_line_one_term (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term b (1 + (t : ℂ) * Complex.I) n =
      b n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  congr 1
  push_cast
  ring_nf

lemma mrtDyadicPolynomial_eq_LSeries (b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial b N t =
      ∑ n ∈ Ioc N (2 * N), LSeries.term b (1 + (t : ℂ) * Complex.I) n := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  apply sum_congr rfl
  intro n hn
  exact (mrt_line_one_term b (by have := (mem_Ioc.mp hn).1; omega) t).symm

theorem mrt_dyadic_mean_square (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤
      16 * Real.exp 1 * (T / (N : ℝ) + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤ (N : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2 * N), ((n : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        rw [norm_div, Complex.norm_natCast]
        calc
          _ ≤ (1 / (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hb n hn) hn0.le) 2
          _ = _ := by simp
      _ ≤ (N : ℝ)⁻¹ - ((2 * N : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (α := ℝ) hN.ne' (by omega)
      _ ≤ _ := sub_le_self _ (by positivity)
  have hbound := mrt_dirichlet_mean_square_subset (Ioc N (2 * N))
    (N := 2 * N) (by
      intro n hn
      have hn' := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega, hn'.2⟩)
    (fun n => b n / (n : ℂ)) hT
  change (∫ t in -T..T, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤ _ at hbound
  apply hbound.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + ((2 * N : ℕ) : ℝ)) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * Real.exp 1 * (T / (N : ℝ) + 2) := by
      push_cast
      field_simp
    _ ≤ _ := by nlinarith [div_nonneg hT.le hNr.le, Real.exp_pos 1]

end TwoPointCorrelations

end OAI
end U13_4

section U13_5
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_prime_tuples_perm {r : ℕ} (v w : Fin r → ℕ)
    (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hprod : (∏ i, v i) = ∏ i, w i) : List.Perm (List.ofFn v) (List.ofFn w) := by
  have hpv := Nat.primeFactorsList_unique (List.prod_ofFn (f := v)) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hv i)
  have hpw := Nat.primeFactorsList_unique (List.prod_ofFn (f := w)) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hw i)
  rw [hprod] at hpv
  exact hpv.trans hpw.symm

lemma mrt_prime_tuples_sorted_eq {r : ℕ} (v w : Fin r → ℕ)
    (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hprod : (∏ i, v i) = ∏ i, w i) :
    v ∘ Tuple.sort v = w ∘ Tuple.sort w := by
  have hp := ((Tuple.sort v).ofFn_comp_perm v).trans
    ((mrt_prime_tuples_perm v w hv hw hprod).trans ((Tuple.sort w).ofFn_comp_perm w).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)

theorem mrt_prime_product_fiber_card {r : ℕ} (S : Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S, ∀ i, (v i).Prime) (n : ℕ) :
    (S.filter (fun v => (∏ i, v i) = n)).card ≤ r.factorial := by
  let T := S.filter (fun v => (∏ i, v i) = n)
  have hcard : T.card ≤ (univ : Finset (Equiv.Perm (Fin r))).card := by
    apply card_le_card_of_injOn Tuple.sort (fun _ _ => mem_univ _)
    intro v hv w hw he
    have hv' := mem_filter.mp hv
    have hw' := mem_filter.mp hw
    have hs := mrt_prime_tuples_sorted_eq v w (hS v hv'.1) (hS w hw'.1)
      (hv'.2.trans hw'.2.symm)
    funext i
    have hi := congrFun hs ((Tuple.sort v).symm i)
    rw [← he] at hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  simpa only [card_univ, Fintype.card_perm, Fintype.card_fin] using hcard

lemma mrt_norm_sum_sq_le_card {α : Type*} (S : Finset α) (a : α → ℂ) :
    ‖∑ i ∈ S, a i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖a i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖a i‖)

theorem mrt_prime_product_coefficient_sq {r : ℕ} (S : Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S, ∀ i, (v i).Prime) (a : (Fin r → ℕ) → ℂ) (n : ℕ) :
    ‖∑ v ∈ S.filter (fun v => (∏ i, v i) = n), a v‖ ^ 2 ≤
      (r.factorial : ℝ) * ∑ v ∈ S.filter (fun v => (∏ i, v i) = n), ‖a v‖ ^ 2 := by
  apply (mrt_norm_sum_sq_le_card _ a).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast mrt_prime_product_fiber_card S hS n

end TwoPointCorrelations

end OAI
end U13_5

section U13_6
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtIntervalSum (S : Finset ℕ) (a : ℕ → ℂ) (x h : ℝ) : ℂ :=
  ∑ n ∈ S, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0

lemma mrt_interval_sum_split (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    mrtIntervalSum S a x w =
      mrtIntervalSum S a x h + mrtIntervalSum S a (x + h) (w - h) := by
  unfold mrtIntervalSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have he : x + h + (w - h) = x + w := by ring
  rw [he]
  by_cases hx : x < (n : ℝ)
  · by_cases hh' : (n : ℝ) ≤ x + h
    · have hw' : (n : ℝ) ≤ x + w := hh'.trans (by linarith)
      have hn : ¬x + h < (n : ℝ) := not_lt.mpr hh'
      simp [hx, hh', hw', hn]
    · have hn : x + h < (n : ℝ) := lt_of_not_ge hh'
      simp [hx, hh', hn]
  · have hn : ¬x + h < (n : ℝ) := by intro hn; exact hx (by linarith)
    simp [hx, hn]

lemma mrt_interval_sum_difference (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    mrtIntervalSum S a x w - mrtIntervalSum S a (x + h) (w - h) =
      mrtIntervalSum S a x h := by
  rw [mrt_interval_sum_split S a hh hw]
  abel

theorem mrt_interval_sum_average_difference (S : Finset ℕ) (a : ℕ → ℂ)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (1 / (2 * h) : ℂ) *
        (∫ w in h..3 * h,
          mrtIntervalSum S a x w - mrtIntervalSum S a (x + h) (w - h)) =
      mrtIntervalSum S a x h := by
  have hi : (∫ w in h..3 * h,
      mrtIntervalSum S a x w - mrtIntervalSum S a (x + h) (w - h)) =
      (∫ _w in h..3 * h, mrtIntervalSum S a x h) := by
    apply intervalIntegral.integral_congr
    intro w hw
    have hhw : h ≤ w := by
      rw [Set.uIcc_of_le (show h ≤ 3 * h by linarith)] at hw
      exact hw.1
    exact mrt_interval_sum_difference S a hh.le hhw
  rw [hi, intervalIntegral.integral_const]
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  rw [Complex.real_smul]
  push_cast
  ring

end TwoPointCorrelations

end OAI
end U13_6
