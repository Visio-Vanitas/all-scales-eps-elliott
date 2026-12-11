import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P026

section U30_0
namespace OAI

namespace J970

section

open Set
namespace ErdosRegularStrip
open ErdosImplicitCurvature ErdosLocalFiberGraphs ErdosConvexGraph
open scoped Classical

noncomputable def polynomialStripPoints (Q : Bivariate) (a b S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter
    (fun p => (p.1 : ℝ) ∈ Ioo a b ∧ peval Q p.1 p.2 = 0)

theorem mem_polynomialStripPoints (Q : Bivariate) (a b S : ℝ) (p : ℤ × ℤ) :
    p ∈ polynomialStripPoints Q a b S ↔
      InSquare S p ∧ (p.1 : ℝ) ∈ Ioo a b ∧ peval Q p.1 p.2 = 0 := by
  simp only [polynomialStripPoints,InSquare,Finset.mem_filter,Finset.product_eq_sprod,
    Finset.mem_product,Finset.mem_Icc,Int.le_floor,Int.cast_nonneg_iff]

theorem strip_eq_graph_union (Q : Bivariate) (a b S : ℝ) {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hcurve : ∀ i, ∀ t ∈ Ioo a b, peval Q t (f i t) = 0)
    (hcover : ∀ t ∈ Ioo a b, boundedFiber Q t 0 S = range (fun i => f i t)) :
    polynomialStripPoints Q a b S =
      Finset.univ.biUnion (fun i => graphLatticePoints (Ioo a b) (f i) S) := by
  classical
  ext p
  constructor
  · intro hp
    have h := (mem_polynomialStripPoints Q a b S p).mp hp
    have hy : (p.2 : ℝ) ∈ boundedFiber Q p.1 0 S := ⟨h.1.2,h.2.2⟩
    obtain ⟨i,hi⟩ := (hcover p.1 h.2.1).subset hy
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,(mem_graphLatticePoints _ _ _ p).mpr
      ⟨h.1,h.2.1,hi.symm⟩⟩
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    have h := (mem_graphLatticePoints (Ioo a b) (f i) S p).mp hi
    apply (mem_polynomialStripPoints Q a b S p).mpr
    refine ⟨h.1,h.2.1,?_⟩
    rw [h.2.2]
    exact hcurve i p.1 h.2.1

end ErdosRegularStrip

end

end J970

end OAI
end U30_0

section U30_1
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def sieveEulerFactor (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹

noncomputable def sieveSingularFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors, sieveEulerFactor p

lemma sieve_euler_base_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [sub_pos, div_lt_one (by positivity)]
  exact hpR

lemma sieve_euler_factor_pos {p : ℕ} (hp : p.Prime) : 0 < sieveEulerFactor p :=
  inv_pos.mpr (sieve_euler_base_pos hp)

lemma sieve_euler_factor_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ sieveEulerFactor p := by
  unfold sieveEulerFactor
  apply (one_le_inv₀ (sieve_euler_base_pos hp)).mpr
  have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  linarith

lemma sieve_euler_factor_exp {p : ℕ} (hp : p.Prime) :
    Real.exp (1 / (p : ℝ)) ≤ sieveEulerFactor p := by
  apply (Real.le_log_iff_exp_le (sieve_euler_factor_pos hp)).mp
  rw [sieveEulerFactor, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (sieve_euler_base_pos hp)]

lemma sieve_euler_product_exp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ≤ ∏ p ∈ P, sieveEulerFactor p := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun p hp => sieve_euler_factor_exp (hP p hp))

lemma sieve_euler_product_log_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 2 ≤ y →
      c * Real.log y ≤ ∏ p ∈ sievePrimesUpTo y, sieveEulerFactor p := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  refine ⟨Real.exp (-C), Real.exp_pos _, ?_⟩
  intro y hy
  have hy1 : 1 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hsum : Real.log (Real.log y) - C ≤ ∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ) := by
    linarith [(abs_le.mp (hC y hy)).1]
  calc
    Real.exp (-C) * Real.log y = Real.exp (Real.log (Real.log y) - C) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog]
      ring
    _ ≤ Real.exp (∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) := Real.exp_le_exp.mpr hsum
    _ ≤ _ := sieve_euler_product_exp _ (sievePrimesUpTo_prime y)

lemma sieve_singular_factor_pos (N : ℕ) : 0 < sieveSingularFactor N := by
  apply prod_pos
  intro p hp
  exact sieve_euler_factor_pos (Nat.mem_primeFactors.mp hp).1

lemma sieve_singular_factor_one_le (N : ℕ) : 1 ≤ sieveSingularFactor N := by
  apply one_le_prod₀
  intro p hp
  exact sieve_euler_factor_one_le (Nat.mem_primeFactors.mp hp).1

lemma sieve_singular_correction_le {N : ℕ} (hN : N ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (sieveSingularFactor N)⁻¹ ≤ ∏ p ∈ P, (if p ∣ N then 1 - 1 / (p : ℝ) else 1) := by
  have hsub : P.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hN⟩
  have he := prod_le_prod_of_subset_of_le_one₀ (f := fun p : ℕ => 1 - 1 / (p : ℝ)) hsub
    (fun p hp => (sieve_euler_base_pos (Nat.mem_primeFactors.mp hp).1).le)
    (fun p _ _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
  simpa only [sieveSingularFactor, sieveEulerFactor, ← prod_inv_distrib, inv_inv, prod_filter] using he

lemma sieve_goldbach_product_lower {N : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, sieveEulerFactor p) ^ 2 / sieveSingularFactor N ≤
      ∏ p ∈ P, (1 + sieveGoldbachWeight N p) := by
  have hnonneg : 0 ≤ (∏ p ∈ P, sieveEulerFactor p) ^ 2 := sq_nonneg _
  calc
    _ ≤ (∏ p ∈ P, sieveEulerFactor p) ^ 2 *
        (∏ p ∈ P, (if p ∣ N then 1 - 1 / (p : ℝ) else 1)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sieve_singular_correction_le hN0 P hP) hnonneg
    _ = ∏ p ∈ P, (sieveEulerFactor p ^ 2 * (if p ∣ N then 1 - 1 / (p : ℝ) else 1)) := by
      rw [prod_mul_distrib, prod_pow]
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro p hp
        apply mul_nonneg (sq_nonneg _)
        split_ifs
        · exact (sieve_euler_base_pos (hP p hp)).le
        · norm_num
      · exact fun p hp => sieve_goldbach_factor_ge hN (hP p hp)

end TwoPointCorrelations

end OAI
end U30_1

section U30_2
namespace OAI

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

end OAI
end U30_2

section U30_3
namespace OAI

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

end OAI
end U30_3

section U30_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped BigOperators Classical

def modFiveResidue (one : Bool) (n : ℕ) : Prop :=
  if one then n % 5 = 1 else n % 5 ≠ 1

noncomputable def modFiveMangoldtWeight (one : Bool) (n : ℕ) : ℝ :=
  if modFiveResidue one n then ArithmeticFunction.vonMangoldt n else 0

noncomputable def modFivePsi (one : Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtWeight one n

noncomputable def modFiveTwistedPsi (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 5)

lemma modFivePrime_iff (one : Bool) (n : ℕ) :
    ModFivePrime one n ↔ n.Prime ∧ modFiveResidue one n := by
  rfl

lemma modFive_logWeight_eq (one : Bool) (n : ℕ) :
    modFiveLogWeight one n =
      if modFiveResidue one n then (if n.Prime then Real.log n else 0) else 0 := by
  by_cases hp : n.Prime <;> by_cases hr : modFiveResidue one n <;>
    simp [modFiveLogWeight, modFivePrime_iff, hp, hr]

lemma modFive_weight_difference (one : Bool) (n : ℕ) :
    modFiveMangoldtWeight one n - modFiveLogWeight one n =
      if modFiveResidue one n ∧ ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [modFive_logWeight_eq]
  by_cases hp : n.Prime
  · simp [modFiveMangoldtWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hr : modFiveResidue one n <;> simp [modFiveMangoldtWeight, hp, hr]

lemma modFive_weight_difference_nonneg (one : Bool) (n : ℕ) :
    0 ≤ modFiveMangoldtWeight one n - modFiveLogWeight one n := by
  rw [modFive_weight_difference]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl

lemma modFive_weight_difference_le (one : Bool) (n : ℕ) :
    modFiveMangoldtWeight one n - modFiveLogWeight one n ≤
      ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log n else 0) := by
  rw [modFive_weight_difference]
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ↓reduceIte, sub_zero]
    split_ifs
    · rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg

theorem modFivePsi_sub_theta_bounds (one : Bool) (x : ℝ) :
    0 ≤ modFivePsi one x - modFiveTheta one x ∧
      modFivePsi one x - modFiveTheta one x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hsum : modFivePsi one x - modFiveTheta one x =
      ∑ n ∈ Icc 0 ⌊x⌋₊,
        (modFiveMangoldtWeight one n - modFiveLogWeight one n) := by
    simp only [modFivePsi, modFiveTheta, sum_sub_distrib]
  rw [hsum]
  constructor
  · exact sum_nonneg fun n _ => modFive_weight_difference_nonneg one n
  · rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, sum_filter,
      ← sum_sub_distrib]
    exact sum_le_sum fun n _ => modFive_weight_difference_le one n

theorem modFivePsi_sub_theta_abs_le (one : Bool) {x : ℝ} (hx : 1 ≤ x) :
    |modFivePsi one x - modFiveTheta one x| ≤ 2 * Real.sqrt x * Real.log x := by
  rw [abs_of_nonneg (modFivePsi_sub_theta_bounds one x).1]
  exact (modFivePsi_sub_theta_bounds one x).2.trans (Chebyshev.psi_sub_theta_le hx)

lemma modFiveMangoldtWeight_complement (n : ℕ) :
    modFiveMangoldtWeight false n + modFiveMangoldtWeight true n =
      ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n % 5 = 1 <;> simp [modFiveMangoldtWeight, modFiveResidue, hn]

lemma modFivePsi_complement (x : ℝ) :
    modFivePsi false x + modFivePsi true x = Chebyshev.psi x := by
  rw [modFivePsi, modFivePsi, ← sum_add_distrib, Chebyshev.psi_eq_sum_Icc]
  exact sum_congr rfl fun n _ => modFiveMangoldtWeight_complement n

lemma modFive_character_sum (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ 5, χ (n : ZMod 5)) =
      if n % 5 = 1 then (4 : ℂ) else 0 := by
  have heq : (n : ZMod 5) = 1 ↔ n % 5 = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt (by decide : 1 < 5)] using
      (ZMod.natCast_eq_natCast_iff' n 1 5)
  simp only [DirichletCharacter.sum_characters_eq, heq]
  norm_num [Nat.totient_prime (by decide : Nat.Prime 5)]

theorem modFivePsi_true_character_sum (x : ℝ) :
    (4 : ℂ) * (modFivePsi true x : ℂ) =
      ∑ χ : DirichletCharacter ℂ 5, modFiveTwistedPsi χ x := by
  simp only [modFivePsi, modFiveTwistedPsi, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum, modFive_character_sum]
  by_cases h : n % 5 = 1 <;>
    simp [modFiveMangoldtWeight, modFiveResidue, h, mul_comm]

lemma sqrt_mul_log_le_exp_sqrt (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ≤
      4 * Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsquare := sq_nonneg (Real.sqrt (Real.log x) / 2 - c)
  have hsqrt := Real.sq_sqrt hy
  have hcs : c * Real.sqrt (Real.log x) ≤ Real.log x / 4 + c ^ 2 := by
    nlinarith
  have hlog : Real.log x ≤ 4 * Real.exp (Real.log x / 4) := by
    have he := Real.add_one_le_exp (Real.log x / 4)
    linarith
  have hexp : Real.exp (-Real.log x / 4) ≤
      Real.exp (c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hid : Real.sqrt x * Real.exp (Real.log x / 4) =
      x * Real.exp (-Real.log x / 4) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxp]
    conv_rhs => lhs; rw [← Real.exp_log hxp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt x * Real.log x ≤ Real.sqrt x * (4 * Real.exp (Real.log x / 4)) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    _ = 4 * (x * Real.exp (-Real.log x / 4)) := by rw [← hid]; ring
    _ ≤ 4 * (x * (Real.exp (c ^ 2) *
        Real.exp (-c * Real.sqrt (Real.log x)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp hxp.le) (by norm_num)
    _ = _ := by ring

theorem modFiveThetaInput_of_psi (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hpsi : ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ModFiveThetaInput := by
  refine ⟨c, C + 8 * Real.exp (c ^ 2), hc, by positivity, ?_⟩
  intro one x hx
  have herr := modFivePsi_sub_theta_abs_le one (show 1 ≤ x by linarith)
  have habsorb := sqrt_mul_log_le_exp_sqrt c (show 1 ≤ x by linarith)
  calc
    |modFiveTheta one x - modFiveDensity one * x| =
        |(modFivePsi one x - modFiveDensity one * x) -
          (modFivePsi one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFivePsi one x - modFiveDensity one * x| +
        |modFivePsi one x - modFiveTheta one x| := abs_sub _ _
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (Real.sqrt x * Real.log x) := by
      exact add_le_add (hpsi one x hx) (by simpa [mul_assoc] using herr)
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (4 * Real.exp (c ^ 2) * x *
          Real.exp (-c * Real.sqrt (Real.log x))) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left habsorb (show (0 : ℝ) ≤ 2 by norm_num))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U30_4

section U30_5
namespace OAI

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

end OAI
end U30_5

section U30_6
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_energy_diagonal_lower {α β γ : Type*} [Add γ]
    (F : Finset α) (G : Finset β) (f : α → γ) (g : β → γ) :
    F.card * halaszFiberEnergy G g ≤
      halaszFiberEnergy (F×ˢG) (fun x => f x.1+g x.2) := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_product,mul_sum]
  have hl (a : α) (ha : a∈F) (b : β) :
      (G.filter (fun y => g y=g b)).card ≤
        ((F×ˢG).filter (fun y => f y.1+g y.2=f a+g b)).card := by
    calc
      _ = ({a}×ˢ(G.filter (fun y => g y=g b))).card := by simp
      _ ≤ _ := by
        apply card_le_card
        intro y hy
        obtain ⟨hy1,hy2⟩ := mem_product.mp hy
        have hy1' : y.1=a := mem_singleton.mp hy1
        obtain ⟨hyG,hyg⟩ := mem_filter.mp hy2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hy1' ▸ ha,hyG⟩,by rw [hy1',hyg]⟩
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      rw [← mul_sum]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b _
      exact hl a ha b

end TwoPointCorrelations

end OAI
end U30_6

section U30_7
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_torus_geometric_mean {k : ℕ}
    (F G : (Fin k → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤F x) (hG0 : ∀ x, 0≤G x)
    {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ<1) :
    (∫ x, (F x)^θ*(G x)^(1-θ) ∂halaszVinogradovHaar k) ≤
      (∫ x, F x ∂halaszVinogradovHaar k)^θ *
        (∫ x, G x ∂halaszVinogradovHaar k)^(1-θ) := by
  have hq0 : 0<1-θ := by linarith
  have hFc : Continuous (fun x => (F x)^θ) :=
    hF.rpow_const (fun x => Or.inr hθ0.le)
  have hGc : Continuous (fun x => (G x)^(1-θ)) :=
    hG.rpow_const (fun x => Or.inr hq0.le)
  have hpq : (1/θ).HolderConjugate (1/(1-θ)) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (one_lt_div hθ0).mpr hθ1
    · simp only [one_div,inv_inv]
      ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := halaszVinogradovHaar k) hpq
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hF0 x) _))
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hG0 x) _))
    (hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hGc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hp (x : Fin k → AddCircle (1:ℝ)) : ((F x)^θ)^(1/θ)=F x := by
    rw [← Real.rpow_mul (hF0 x),mul_one_div_cancel hθ0.ne',Real.rpow_one]
  have hq (x : Fin k → AddCircle (1:ℝ)) : ((G x)^(1-θ))^(1/(1-θ))=G x := by
    rw [← Real.rpow_mul (hG0 x),mul_one_div_cancel hq0.ne',Real.rpow_one]
  simp_rw [hp,hq] at h
  simpa only [one_div,inv_inv] using h

end TwoPointCorrelations

end OAI
end U30_7

section U30_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_torus_power_sum_bound {ι : Type*} {k : ℕ} (S : Finset ι)
    (F : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (G : ι → (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : ∀ b∈S, Continuous (G b)) (n : ℕ) :
    (∫ α, ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ∂halaszVinogradovHaar k) ≤
      (S.card:ℝ)^n * ∑ b∈S,
        ∫ α, ‖F α‖^2 * ‖G b α‖^(n+1) ∂halaszVinogradovHaar k := by
  have hi (b : ι) (hb : b∈S) : Integrable
      (fun α => ‖F α‖^2 * ‖G b α‖^(n+1)) (halaszVinogradovHaar k) :=
    halasz_torus_integrable _ ((hF.norm.pow 2).mul ((hG b hb).norm.pow _))
  have hpoint (α : Fin k → AddCircle (1:ℝ)) :
      ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ≤
        (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1) := by
    have hs := pow_sum_le_card_mul_sum_pow
      (s := S) (f := fun b => ‖G b α‖) (fun b _ => norm_nonneg (G b α)) n
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun b => G b α)) (n+1)
    calc
      _ ≤ ‖F α‖^2 * ((S.card:ℝ)^n * ∑ b∈S, ‖G b α‖^(n+1)) :=
        mul_le_mul_of_nonneg_left (hn.trans hs) (sq_nonneg _)
      _ = _ := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro b _
        ring
  calc
    _ ≤ ∫ α, (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1)
        ∂halaszVinogradovHaar k := by
      apply integral_mono
      · exact halasz_torus_integrable _ ((hF.norm.pow 2).mul
          ((continuous_finsetSum S hG).norm.pow _))
      · exact (integrable_finsetSum S hi).const_mul _
      · exact hpoint
    _ = _ := by rw [integral_const_mul,integral_finsetSum S hi]

theorem halasz_residue_average_energy {ι κ : Type*} {k p s : ℕ}
    (hs : 0<s) (F : Finset ι) (G : Finset κ) (c : κ → Fin p)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (B : ℕ)
    (hB : ∀ b : Fin p,
      halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) ≤ B) :
    halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G))
      (fun x => f x.1+∑ i, g (x.2 i)) ≤ p^(2*s)*B := by
  have hsplit (α : Fin k → AddCircle (1:ℝ)) :
      halaszFinitePhase G g α =
        ∑ b : Fin p, halaszFinitePhase (G.filter (fun x => c x=b)) g α := by
    exact (sum_fiberwise_of_maps_to (s := G) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun x => halaszVinogradovCharacter (g x) α)).symm
  have h := halasz_torus_power_sum_bound (univ : Finset (Fin p))
    (halaszFinitePhase F f)
    (fun b => halaszFinitePhase (G.filter (fun x => c x=b)) g)
    (halasz_finite_phase_continuous F f)
    (fun b _ => halasz_finite_phase_continuous _ g) (2*s-1)
  have hexp : 2*s-1+1=2*s := by omega
  simp_rw [hexp,← hsplit,halasz_finite_mixed_moment] at h
  have hb (b : Fin p) :
      (halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) ≤ B := by
    exact_mod_cast hB b
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun b _ => hb b)) (by positivity))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp : (p:ℝ)^(2*s-1)*((p:ℝ)*B)=(p:ℝ)^(2*s)*B := by
    rw [← mul_assoc,← pow_succ,hexp]
  rw [hp] at hh
  exact_mod_cast hh

end TwoPointCorrelations

end OAI
end U30_8

section U30_9
namespace OAI

namespace TwoPointCorrelations

open Finset Polynomial
open scoped Classical

theorem halasz_mixed_congruence_energy {ι : Type*} {p r k : ℕ} [Fact p.Prime]
    (hkp : k<p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => halaszPrimePowerReduction p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    halaszFiberEnergy F f ≤
      (k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1))) *
        halaszFiberEnergy F (fun x => (f x,z x)) := by
  apply halasz_fiber_energy_refine
  intro t _
  convert halasz_mixed_congruence_count hkp P hdeg hunit
    ((F.filter (fun x => f x=t)).image z)
    (fun j => t j % p^(min (j.val+1) (r+1))) ?_ ?_ using 1
  · congr 1
    ext y
    simp
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hnonsing x (mem_filter.mp hx).1
  · intro y hy j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hmod x (mem_filter.mp hx).1 j,(mem_filter.mp hx).2]

theorem halasz_mixed_congruence_energy_triangular {ι : Type*} {p r k : ℕ}
    [Fact p.Prime] (hkp : k<p) (hrk : r+1≤k)
    (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => halaszPrimePowerReduction p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    halaszFiberEnergy F f ≤
      (k^k * p^((r+1)*r/2)) * halaszFiberEnergy F (fun x => (f x,z x)) := by
  have h := halasz_mixed_congruence_energy hkp P hdeg hunit F z f hnonsing hmod
  rw [halasz_congruence_digit_product hrk] at h
  simpa only [Nat.add_sub_cancel] using h

end TwoPointCorrelations

end OAI
end U30_9

section U30_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sieve_divisors_filter {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn hdn).trans hnN⟩, hdn⟩
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩

theorem sieve_divisor_sum_average (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ d, 0 ≤ a d) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, a d) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, a d / d := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then a d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [sieve_divisors_filter (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, sum_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then a d else 0 := sum_comm
    _ = ∑ d ∈ Icc 1 N, a d * ((N / d : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro d hd
      have hc := mrt_count_multiples (N := N) (mem_Icc.mp hd).1
      rw [show (∑ n ∈ Icc 1 N, if d ∣ n then a d else 0) =
          a d * (∑ n ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0) by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        split_ifs <;> simp]
      rw [hc]
    _ ≤ ∑ d ∈ Icc 1 N, a d * ((N : ℝ) / d) := by
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (ha d)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring

lemma sieve_inverse_sqrt_div {d : ℕ} (hd : 0 < d) :
    (1 / Real.sqrt (d : ℝ)) / d = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_div, Real.rpow_neg hdr.le, one_div, Real.sqrt_eq_rpow]
  congr 1
  calc
    (d : ℝ) ^ (1 / 2 : ℝ) * d = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (d : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hdr]; norm_num

theorem sieve_inverse_sqrt_divisor_average (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) ≤
      (N : ℝ) * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  apply (sieve_divisor_sum_average N (fun d => 1 / Real.sqrt (d : ℝ)) (by intro d; positivity)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    _ = ∑ d ∈ Icc 1 N, (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply sum_congr rfl
      intro d hd
      exact sieve_inverse_sqrt_div (mem_Icc.mp hd).1
    _ ≤ _ := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).sum_le_tsum _
      (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)

end TwoPointCorrelations

end OAI
end U30_10

section U30_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def mrtGcdTriple (v : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd v.1 v.2, (v.1 / Nat.gcd v.1 v.2, v.2 / Nat.gcd v.1 v.2))

lemma mrt_gcd_triple_left (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.1 = v.1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma mrt_gcd_triple_right (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.2 = v.2 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

lemma mrt_gcd_triple_injective : Function.Injective mrtGcdTriple := by
  intro v w h
  apply Prod.ext
  · rw [← mrt_gcd_triple_left v, ← mrt_gcd_triple_left w, h]
  · rw [← mrt_gcd_triple_right v, ← mrt_gcd_triple_right w, h]

lemma mrt_gcd_triple_product {d e : ℕ} (hd : 0 < d) :
    (mrtGcdTriple (d, e)).1 *
      ((mrtGcdTriple (d, e)).2.1 * (mrtGcdTriple (d, e)).2.2) = Nat.lcm d e := by
  change Nat.gcd d e * (d / Nat.gcd d e * (e / Nat.gcd d e)) = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
  calc
    _ = (Nat.gcd d e * (d / Nat.gcd d e)) *
        (Nat.gcd d e * (e / Nat.gcd d e)) := by ring
    _ = d * e := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    _ = Nat.gcd d e * Nat.lcm d e := (Nat.gcd_mul_lcm d e).symm

theorem mrt_divisor_pair_card (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (n : ℕ) :
    ((S.filter (fun d => d ∣ n)).card) ^ 2 ≤
      ((S ×ˢ (S ×ˢ S)).filter (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card := by
  let D := S.filter (fun d => d ∣ n)
  have hm : ∀ v ∈ D ×ˢ D,
      mrtGcdTriple v ∈ (S ×ˢ (S ×ˢ S)).filter
        (fun w => w.1 * (w.2.1 * w.2.2) ∣ n) := by
    rintro ⟨d, e⟩ hv
    obtain ⟨hd, he⟩ := mem_product.mp hv
    obtain ⟨hdS, hdn⟩ := mem_filter.mp hd
    obtain ⟨heS, hen⟩ := mem_filter.mp he
    have hd0 := hS d hdS
    have he0 := hS e heS
    have hg0 := Nat.gcd_pos_of_pos_left e hd0
    have hgd := Nat.gcd_dvd_left d e
    have hge := Nat.gcd_dvd_right d e
    have hqd : 0 < d / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg0
    have hqe : 0 < e / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd he0 hge) hg0
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨hclosed d hdS _ hg0 hgd, mem_product.mpr
        ⟨hclosed d hdS _ hqd (Nat.div_dvd_of_dvd hgd),
          hclosed e heS _ hqe (Nat.div_dvd_of_dvd hge)⟩⟩
    · rw [mrt_gcd_triple_product hd0]
      exact Nat.lcm_dvd hdn hen
  have hc := card_le_card_of_injOn mrtGcdTriple hm
    (fun _ _ _ _ h => mrt_gcd_triple_injective h)
  simpa only [card_product, pow_two] using hc

theorem mrt_divisor_count_second_moment (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2) ≤
      (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
  let K := S ×ˢ (S ×ˢ S)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ v ∈ K,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      have hc := mrt_divisor_pair_card S hS hclosed n
      have hcR : ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2 ≤
          (((S ×ˢ (S ×ˢ S)).filter
            (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card : ℝ) := by exact_mod_cast hc
      simpa only [sum_boole] using hcR
    _ = ∑ v ∈ K, ∑ n ∈ Icc 1 N,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ v ∈ K, (N : ℝ) / (v.1 * (v.2.1 * v.2.2) : ℕ) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h23⟩ := mem_product.mp hv
      obtain ⟨h2, h3⟩ := mem_product.mp h23
      rw [mrt_count_multiples (Nat.mul_pos (hS _ h1) (Nat.mul_pos (hS _ h2) (hS _ h3)))]
      exact Nat.cast_div_le
    _ = (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
      simp only [K, sum_product, Nat.cast_mul, ← div_div]
      simp_rw [div_eq_mul_inv]
      simp only [← mul_sum, ← sum_mul]
      ring

end TwoPointCorrelations

end OAI
end U30_11

section U30_12
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtRamareCorrection (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if finitePrimeDivisorCount P n = 0 then 0 else F n) -
    ∑ p ∈ P, if p ∣ n then
      F n / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0

theorem mrt_ramare_correction_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (n : ℕ) :
    ‖mrtRamareCorrection P F n‖ ≤ ‖F n‖ * mrtPrimeSquareCount P n := by
  unfold mrtRamareCorrection
  rw [mrt_ramare_identity P hP F n, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then ‖F n‖ else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [hpn, ite_true, Nat.mul_div_cancel' hpn]
        have he : p ∣ n / p ↔ p ^ 2 ∣ n := by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn : p ∣ n / p ↔ p * p ∣ n)
        simpa only [he] using mrt_ramare_denominator_error P hp (F n) (m := n / p)
      · have hs : ¬p ^ 2 ∣ n := by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn, hs, ite_false, sub_self, norm_zero, le_refl]
    _ = _ := by
      unfold mrtPrimeSquareCount
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp

theorem mrt_ramare_correction_oneBounded (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖mrtRamareCorrection P F n‖ ≤ mrtPrimeSquareCount P n := by
  apply (mrt_ramare_correction_bound P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (mrtPrimeSquareCount_nonneg P n)).trans_eq
    (one_mul _)

theorem mrt_ramare_correction_mean_square (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtRamareCorrection P F) N t‖ ^ 2) ≤
      32 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  apply mrt_prime_square_dyadic_mean P hP _ hN _ hT
  intro n hn
  exact mrt_ramare_correction_oneBounded P hP F hF (hN.trans (mem_Ioc.mp hn).1)

end TwoPointCorrelations

end OAI
end U30_12

section U30_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtCoarseRamareWeight (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  ∑ p ∈ P, mrtRamareWeight P n p *
    if (N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N then 1 else 0

lemma mrtCoarseRamareWeight_nonneg (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ) :
    0 ≤ mrtCoarseRamareWeight P L N n := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (mrtRamareWeight_nonneg P n p) (by split_ifs <;> norm_num)

lemma mrt_coarse_weight_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : mrtCoarseRamareWeight P L N n ≤ 1 := by
  apply le_trans _ (mrt_ramare_weight_sum_le_one P hP n)
  apply sum_le_sum
  intro p _
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact mrtRamareWeight_nonneg P n p

lemma mrt_coarse_window_support {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
    (hm : 0 ≤ m) (hl : a ≤ p) (hu : p ≤ δ * a) (hn : p * m = n)
    (hwindow : X < a * m ∧ a * m ≤ 2 * X) :
    X < n ∧ n ≤ 2 * δ * X := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hu hm
  have h3 := mul_le_mul_of_nonneg_left hwindow.2 (show 0 ≤ δ by linarith)
  constructor <;> nlinarith

lemma mrt_coarse_window_interior {X δ a p m n : ℝ} (hδ : 1 ≤ δ)
    (hm : 0 ≤ m) (hl : a ≤ p) (hu : p ≤ δ * a) (hn : p * m = n)
    (hinterior : δ * X < n ∧ n ≤ 2 * X) :
    X < a * m ∧ a * m ≤ 2 * X := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hu hm
  have hd : 0 < δ := by linarith
  constructor
  · apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith
  · linarith

lemma mrt_coarse_weight_zero (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : ¬((N : ℝ) < n ∧ (n : ℝ) ≤ 2 * δ * N)) :
    mrtCoarseRamareWeight P L N n = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw : ¬((N : ℝ) < L p * (n / p : ℕ) ∧ L p * (n / p : ℕ) ≤ 2 * N) := by
      intro h
      exact hn (mrt_coarse_window_support hδ (Nat.cast_nonneg _) (hL p hp).1
        (hL p hp).2 hmul h)
    rw [ite_eq_right hw, mul_zero]
  · simp only [mrtRamareWeight, ite_eq_right hpn, zero_mul]

lemma mrt_coarse_weight_interior (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) :
    mrtCoarseRamareWeight P L N n = ∑ p ∈ P, mrtRamareWeight P n p := by
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · have hmul : (p : ℝ) * (n / p : ℕ) = n := by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw := mrt_coarse_window_interior hδ (Nat.cast_nonneg _) (hL p hp).1
      (hL p hp).2 hmul hn
    rw [ite_eq_left hw, mul_one]
  · simp only [mrtRamareWeight, ite_eq_right hpn, zero_mul]

noncomputable def mrtCoarseBoundaryCoefficient (P : Finset ℕ) (L : ℕ → ℝ)
    (N n : ℕ) : ℝ :=
  (if N < n ∧ n ≤ 2 * N then ∑ p ∈ P, mrtRamareWeight P n p else 0) -
    mrtCoarseRamareWeight P L N n

lemma mrt_coarse_boundary_abs (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → ℝ) (N n : ℕ) : |mrtCoarseBoundaryCoefficient P L N n| ≤ 1 := by
  have hc0 := mrtCoarseRamareWeight_nonneg P L N n
  have hc1 := mrt_coarse_weight_le_one P hP L N n
  have hr0 : 0 ≤ ∑ p ∈ P, mrtRamareWeight P n p :=
    sum_nonneg fun p _ => mrtRamareWeight_nonneg P n p
  have hr1 := mrt_ramare_weight_sum_le_one P hP n
  unfold mrtCoarseBoundaryCoefficient
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem mrt_coarse_boundary_support (P : Finset ℕ) (L : ℕ → ℝ) (N n : ℕ)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (hn : n ∉ mrtBoundarySet N δ) : mrtCoarseBoundaryCoefficient P L N n = 0 := by
  have hnot := mt (mrt_mem_boundary_iff N n hδ).mpr hn
  unfold mrtCoarseBoundaryCoefficient
  by_cases hwindow : N < n ∧ n ≤ 2 * N
  · have hi : δ * N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
      constructor
      · by_contra h
        exact hnot (Or.inl ⟨hwindow.1, le_of_not_gt h⟩)
      · exact_mod_cast hwindow.2
    rw [ite_eq_left hwindow, mrt_coarse_weight_interior P L N n hδ hL hi, sub_self]
  · have ho : ¬((N : ℝ) < n ∧ (n : ℝ) ≤ 2 * δ * N) := by
      rintro ⟨hnN, hnU⟩
      have hnN' : N < n := by exact_mod_cast hnN
      have hn2 : 2 * N < n := by omega
      apply hnot
      right
      refine ⟨hn2, ?_⟩
      convert hnU using 1
      push_cast
      ring
    rw [ite_eq_right hwindow, mrt_coarse_weight_zero P L N n hδ hL ho, sub_self]

end TwoPointCorrelations

end OAI
end U30_13

section U30_14
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtCountMask (P : Finset ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  u ^ finitePrimeDivisorCount P n

lemma finitePrimeDivisorCount_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    finitePrimeDivisorCount P 1 = 0 := by
  unfold finitePrimeDivisorCount
  apply sum_eq_zero
  intro p hp
  apply ite_eq_right
  intro hd
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hd)

lemma mrtCountMask_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    mrtCountMask P u 1 = 1 := by
  simp only [mrtCountMask, finitePrimeDivisorCount_one P hP, pow_zero]

lemma mrtCountMask_mul (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : ℝ) (m n : ℕ) (hcop : m.Coprime n) :
    mrtCountMask P u (m * n) = mrtCountMask P u m * mrtCountMask P u n := by
  simp only [mrtCountMask, finitePrimeDivisorCount_mul P hP m n hcop, pow_add]

lemma mrtCountMask_bounds (P : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    0 ≤ mrtCountMask P u n ∧ mrtCountMask P u n ≤ 1 :=
  ⟨pow_nonneg hu _, pow_le_one₀ hu hu1⟩

lemma mrtCountMask_prime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : ℝ) {p : ℕ} (hp : p.Prime) :
    mrtCountMask P u p = if p ∈ P then u else 1 := by
  by_cases hpP : p ∈ P
  · have hnot : ¬p ∣ 1 := fun hd => hp.ne_one (Nat.eq_one_of_dvd_one hd)
    have hc := mrt_prime_divisor_count_mul P hP hpP 1
    simp only [mul_one, hnot, ite_false, finitePrimeDivisorCount_one P hP, add_zero] at hc
    simp only [mrtCountMask, hc, pow_one, hpP, ite_true]
  · simp only [mrtCountMask, finitePrimeDivisorCount_prime_outside P hP hp hpP,
      pow_zero, hpP, ite_false]

noncomputable def mrtCountMaskedCoefficient (F : ℕ → ℂ) (P : Finset ℕ)
    (u : ℝ) (n : ℕ) : ℂ := F n * (mrtCountMask P u n : ℂ)

lemma Multiplicative.mrtCountMaskedCoefficient {F : ℕ → ℂ} (hF : Multiplicative F)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    Multiplicative (mrtCountMaskedCoefficient F P u) := by
  intro m n hm hn hcop
  simp only [TwoPointCorrelations.mrtCountMaskedCoefficient, hF m n hm hn hcop,
    mrtCountMask_mul P hP u m n hcop, Complex.ofReal_mul]
  ring

lemma OneBounded.mrtCountMaskedCoefficient {F : ℕ → ℂ} (hF : OneBounded F)
    (P : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    OneBounded (mrtCountMaskedCoefficient F P u) := by
  intro n hn
  rw [TwoPointCorrelations.mrtCountMaskedCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mrtCountMask_bounds P hu hu1 n).1]
  exact (mul_le_mul (hF n hn) (mrtCountMask_bounds P hu hu1 n).2
    (mrtCountMask_bounds P hu hu1 n).1 zero_le_one).trans_eq (mul_one 1)

lemma mrtCountMask_integral (P : Finset ℕ) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, mrtCountMask P u n) =
      1 / ((finitePrimeDivisorCount P n : ℝ) + 1) := by
  simp [mrtCountMask, integral_pow]

lemma mrtCountMaskedCoefficient_integral (F : ℕ → ℂ) (P : Finset ℕ) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, mrtCountMaskedCoefficient F P u n) =
      F n / ((finitePrimeDivisorCount P n : ℂ) + 1) := by
  simp only [mrtCountMaskedCoefficient, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, mrtCountMask_integral, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
  ring

theorem mrt_reciprocal_count_polynomial (S P : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ S, a n / ((finitePrimeDivisorCount P n : ℂ) + 1)) =
      ∫ u in (0 : ℝ)..1, ∑ n ∈ S, mrtCountMaskedCoefficient a P u n := by
  have hc (n : ℕ) : Continuous (fun u : ℝ => mrtCountMaskedCoefficient a P u n) := by
    unfold mrtCountMaskedCoefficient mrtCountMask
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hc n).intervalIntegrable _ _)]
  exact sum_congr rfl (fun n _ => (mrtCountMaskedCoefficient_integral a P n).symm)

theorem mrt_reciprocal_count_polynomial_bound (S P : Finset ℕ) (a : ℕ → ℂ)
    (B : ℝ) (hB : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ‖∑ n ∈ S, mrtCountMaskedCoefficient a P u n‖ ≤ B) :
    ‖∑ n ∈ S, a n / ((finitePrimeDivisorCount P n : ℂ) + 1)‖ ≤ B := by
  rw [mrt_reciprocal_count_polynomial]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun u => ∑ n ∈ S, mrtCountMaskedCoefficient a P u n) (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact hB u hu.1.le hu.2)
  simpa using hb

theorem mrtCountMaskedCoefficient_distance (F twist : ℕ → ℂ) (P : Finset ℕ)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ)
    (hF : ∀ p ∈ primesUpTo N, ‖F p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N, ‖twist p‖ ≤ 1) :
    squaredDistance F twist N ≤
      2 * squaredDistance (mrtCountMaskedCoefficient F P u) twist N := by
  exact mrt_masked_distance_lower F twist (mrtCountMask P u) N hF htwist
    (fun p _ => mrtCountMask_bounds P hu hu1 p)

theorem mrt_missing_count_mask_distance (F twist : ℕ → ℂ) (Q P : Finset ℕ)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ)
    (hF : ∀ p ∈ primesUpTo N, ‖F p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N, ‖twist p‖ ≤ 1) :
    squaredDistance F twist N ≤ 2 * squaredDistance
      (mrtCountMaskedCoefficient (fun n => F n * (mrtPrimeMask Q n : ℂ)) P u) twist N := by
  have hm (p : ℕ) : 0 ≤ mrtPrimeMask Q p * mrtCountMask P u p ∧
      mrtPrimeMask Q p * mrtCountMask P u p ≤ 1 := by
    have hq := mrtPrimeMask_bounds Q p
    have hp := mrtCountMask_bounds P hu hu1 p
    exact ⟨mul_nonneg hq.1 hp.1,
      (mul_le_mul hq.2 hp.2 hp.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hb := mrt_masked_distance_lower F twist
    (fun n => mrtPrimeMask Q n * mrtCountMask P u n) N hF htwist (fun p _ => hm p)
  convert hb using 1
  congr 2
  funext n
  simp only [mrtCountMaskedCoefficient, Complex.ofReal_mul, mul_assoc]

end TwoPointCorrelations

end OAI
end U30_14

section U30_15
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P

lemma mrt_sievePrimesUpTo_mono {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩

lemma mrtPrimeBand_prime {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  sievePrimesUpTo_prime Q p (mem_sdiff.mp hp).1

lemma mrtPrimeBand_bounds {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, sievePrimesUpTo_le Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    mrtPrimeBand_prime hp⟩)

lemma mrtPrimeBand_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (mrt_sievePrimesUpTo_mono hPQ)

theorem mrt_prime_band_mertens : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [mrtPrimeBand_mass hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])

theorem mrt_prime_band_product : ∃ C : ℝ, 0 < C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ))) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC0, hC⟩ := mrt_prime_band_mertens
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  intro P Q hP hPQ
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ1 : 1 < Q := hP1.trans_le hPQ
  have hm := (abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C + Real.log (Real.log P) - Real.log (Real.log Q)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]

end TwoPointCorrelations

end OAI
end U30_15

section U30_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical BigOperators

lemma mrtTypical_count_pos {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {j : ι} (hj : j ∈ J) {n : ℕ} (hn : mrtTypical J P n) :
    0 < finitePrimeDivisorCount (P j) n := by
  obtain ⟨p, hp, hpn⟩ := hn j hj
  exact finitePrimeDivisorCount_pos_of_mem hp hpn

lemma mrtTypical_prime_mul {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    {p : ℕ} (hp : p ∈ P j) (m : ℕ) :
    mrtTypical J P (p * m) ↔ mrtTypical (J.erase j) P m := by
  have hnot (i : ι) (hi : i ∈ J.erase j) : p ∉ P i := by
    intro hpi
    exact Finset.disjoint_left.mp (hdis (mem_erase.mp hi).2 hj (mem_erase.mp hi).1)
      hpi hp
  have hd : mrtPrimeAvoids ((J.erase j).biUnion P) p := by
    intro q hq hqp
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
    have he : q = p := (Nat.prime_dvd_prime_iff_eq
      (hP i (mem_erase.mp hi).2 q hqi) (hP j hj p hp)).mp hqp
    exact hnot i hi (he ▸ hqi)
  have hmul := mrtTypical_mul_of_avoids (J.erase j) P
    (fun i hi => hP i (mem_erase.mp hi).2) hd m
  constructor
  · intro h
    apply hmul.mp
    exact fun i hi => h i (mem_erase.mp hi).2
  · intro h i hi
    by_cases hij : i = j
    · subst i
      exact ⟨p, hp, dvd_mul_right p m⟩
    · exact hmul.mpr h i (mem_erase.mpr ⟨hij, hi⟩)

lemma mrtTypical_ramare_supported {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    {j : ι} (hj : j ∈ J) (F : ℕ → ℂ) (n : ℕ) :
    (if finitePrimeDivisorCount (P j) n = 0 then 0 else
      if mrtTypical J P n then F n else 0) =
      if mrtTypical J P n then F n else 0 := by
  by_cases ht : mrtTypical J P n
  · have hpos := mrtTypical_count_pos hj ht
    simp only [ht, ite_true, ne_of_gt hpos, ite_false]
  · simp only [ht, ite_false, ite_self]

theorem mrt_typical_ramare_sum {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if mrtTypical J P n then F n else 0) =
      ∑ p ∈ P j, ∑ m ∈ Icc 1 (N / p),
        if mrtTypical (J.erase j) P m then
          F (p * m) /
            (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount (P j) m : ℕ) : ℂ)
        else 0 := by
  have he := mrt_ramare_sum (P j) (hP j hj)
    (fun n => if mrtTypical J P n then F n else 0) N
  simp only [mrtTypical_ramare_supported J P hj F] at he
  rw [he]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro m _
  rw [mrtTypical_prime_mul J P hP hdis hj hp]
  split_ifs <;> simp

theorem mrt_typical_ramare_error {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (N : ℕ) (hF : OneBounded F) :
    ‖(∑ n ∈ Icc 1 N, if mrtTypical J P n then F n else 0) -
      (∑ p ∈ P j, ∑ m ∈ Icc 1 (N / p),
        if mrtTypical (J.erase j) P m then
          F (p * m) / ((finitePrimeDivisorCount (P j) m + 1 : ℕ) : ℂ)
        else 0)‖ ≤ (N : ℝ) * ∑ p ∈ P j, (1 : ℝ) / (p : ℝ) ^ 2 := by
  have hFb : OneBounded (fun n => if mrtTypical J P n then F n else 0) := by
    intro n hn
    dsimp only
    split_ifs
    · exact hF n hn
    · simp
  have he := mrt_ramare_error_of_bounded (P j) (hP j hj)
    (fun n => if mrtTypical J P n then F n else 0) N hFb
  simp only [mrtTypical_ramare_supported J P hj F] at he
  have hs : (∑ p ∈ P j, ∑ m ∈ Icc 1 (N / p),
      (if mrtTypical J P (p * m) then F (p * m) else 0) /
        ((finitePrimeDivisorCount (P j) m + 1 : ℕ) : ℂ)) =
      ∑ p ∈ P j, ∑ m ∈ Icc 1 (N / p),
        if mrtTypical (J.erase j) P m then
          F (p * m) / ((finitePrimeDivisorCount (P j) m + 1 : ℕ) : ℂ) else 0 := by
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro m _
    rw [mrtTypical_prime_mul J P hP hdis hj hp]
    split_ifs <;> simp
  rwa [hs] at he

lemma mrt_LSeries_term_mul (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  rw [LSeries.term_of_ne_zero (Nat.mul_pos hm hn).ne', LSeries.term_of_ne_zero hm.ne',
    LSeries.term_of_ne_zero hn.ne', hF m n hm hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, div_mul_div_comm]

theorem mrt_typical_dirichlet_factorization {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if mrtTypical J P n then LSeries.term F s n else 0) =
      ∑ p ∈ P j, ∑ m ∈ Icc 1 (N / p),
        if mrtTypical (J.erase j) P m then
          (LSeries.term F s p * LSeries.term F s m) /
            (((if p ∣ m then 0 else 1) + finitePrimeDivisorCount (P j) m : ℕ) : ℂ)
        else 0 := by
  rw [mrt_typical_ramare_sum J P hP hdis hj (LSeries.term F s) N]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro m hm
  rw [mrt_LSeries_term_mul F hF s (hP j hj p hp).pos (mem_Icc.mp hm).1]

end TwoPointCorrelations

end OAI
end U30_16

section U30_17
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma shortWindowSum_sub (f g : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortWindowSum (fun n => f n - g n) D α v =
      shortWindowSum f D α v - shortWindowSum g D α v := by
  simp only [shortWindowSum, sub_mul, sum_sub_distrib]

lemma norm_shortWindowSum_le (f : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖shortWindowSum f D α v‖ ≤ ∑ m ∈ range D, ‖f (v + m + 1)‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_additiveCharacter, mul_one, le_refl]

lemma window_error_from_density (f g : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) (hfg : ∀ n, 0 < n → ‖f n - g n‖ ≤ e n)
    (D Y : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortWindowSum f D α v - shortWindowSum g D α v‖) ≤
      (D : ℝ) * ∑ n ∈ range (Y + D), e (n + 1) := by
  calc
    _ ≤ ∑ v ∈ range Y, ∑ m ∈ range D, e (v + m + 1) := by
      apply sum_le_sum
      intro v _
      rw [← shortWindowSum_sub]
      exact (norm_shortWindowSum_le _ _ _ _).trans
        (sum_le_sum (fun m _ => hfg _ (by omega)))
    _ = ∑ m ∈ range D, ∑ v ∈ range Y, e (v + m + 1) := sum_comm
    _ ≤ ∑ _m ∈ range D, ∑ n ∈ range (Y + D), e (n + 1) := by
      apply sum_le_sum
      intro m hm
      apply sum_le_sum_of_injOn (fun v => v + m)
      · intro v _ w _ h
        change v + m = w + m at h
        omega
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        simp only [mem_range] at hm hv ⊢
        omega
      · intro v _
        exact le_rfl
      · intro n _ _
        exact he _
    _ = _ := by simp

lemma truncated_window_error {f : ℕ → ℂ} (hf : OneBounded f)
    (q K D Y : ℕ) (hq : 0 < q) (hK : 0 < K) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortWindowSum (fun n => f (q * n)) D α v -
      shortWindowSum (truncatedDilation q f K) D α v‖) ≤
      (D : ℝ) * (Y + D) * (K : ℝ) ^ (-(1 / 2) : ℝ) *
        smoothReciprocalProduct q.primeFactors (1 / 2 : ℝ) := by
  apply (window_error_from_density _ _
    (fun n => if K < primeSmoothPart q.primeFactors n then 1 else 0)
    (fun _ => by split_ifs <;> positivity)
    (fun n hn => norm_truncatedDilation_error hf q n K hq hn) D Y α).trans
  have hb := smooth_part_tail_density q K (Y + D) hK
  calc
    _ ≤ (D : ℝ) * ((Y + D : ℕ) * (K : ℝ) ^ (-(1 / 2) : ℝ) *
        smoothReciprocalProduct q.primeFactors (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg D)
    _ = _ := by push_cast; ring

lemma smoothDilationTerm_as_dilation (q a : ℕ) (f : ℕ → ℂ)
    (ha : a.primeFactors ⊆ q.primeFactors) :
    smoothDilationTerm q f a = fun n =>
      f (q * a) * dilationSequence a (coprimeRestriction q f) n := by
  funext n
  unfold smoothDilationTerm dilationSequence
  by_cases hd : a ∣ n
  · rw [ite_eq_left ⟨ha, hd⟩, ite_eq_left hd]
  · rw [ite_eq_right (fun h => hd h.2), ite_eq_right hd, mul_zero]

lemma truncated_shortWindowSum {f : ℕ → ℂ} (hf : Multiplicative f)
    (q K D v : ℕ) (hq : 0 < q) (α : ℝ) :
    shortWindowSum (truncatedDilation q f K) D α v =
      ∑ a ∈ (Icc 1 K).filter (fun a => a.primeFactors ⊆ q.primeFactors),
        f (q * a) * shortWindowSum (dilationSequence a (coprimeRestriction q f)) D α v := by
  unfold shortWindowSum
  have hexpand : (∑ m ∈ range D,
      truncatedDilation q f K (v + m + 1) * additiveCharacter α (m + 1)) =
      ∑ m ∈ range D, (∑ a ∈ Icc 1 K,
        smoothDilationTerm q f a (v + m + 1)) * additiveCharacter α (m + 1) := by
    apply sum_congr rfl
    intro m _
    rw [truncatedDilation_eq_sum hf q (v + m + 1) K hq (by omega)]
  rw [hexpand]
  simp_rw [sum_mul]
  rw [sum_comm]
  symm
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.primeFactors ⊆ q.primeFactors
  · rw [ite_eq_left ha]
    simp only [mul_sum, ← mul_assoc, smoothDilationTerm_as_dilation q a f ha]
  · rw [ite_eq_right ha]
    symm
    apply sum_eq_zero
    intro m _
    rw [smoothDilationTerm, ite_eq_right (fun h => ha h.1), zero_mul]

theorem smooth_dilation_window_sum {f : ℕ → ℂ} (hf : Multiplicative f)
    (hfb : OneBounded f) (q K D Y : ℕ) (hq : 0 < q) (hK : 0 < K) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortWindowSum (fun n => f (q * n)) D α v‖) ≤
      (∑ a ∈ (Icc 1 K).filter (fun a => a.primeFactors ⊆ q.primeFactors),
        ((a : ℝ) * (∑ m ∈ range (Y / a + 1),
          ‖shortWindowSum (coprimeRestriction q f) (D / a + 1) (a * α) m‖) + Y)) +
      (D : ℝ) * (Y + D) * (K : ℝ) ^ (-(1 / 2) : ℝ) *
        smoothReciprocalProduct q.primeFactors (1 / 2 : ℝ) := by
  let A := (Icc 1 K).filter (fun a => a.primeFactors ⊆ q.primeFactors)
  have hs : (∑ v ∈ range Y, ‖shortWindowSum (truncatedDilation q f K) D α v‖) ≤
      ∑ a ∈ A, ((a : ℝ) * (∑ m ∈ range (Y / a + 1),
        ‖shortWindowSum (coprimeRestriction q f) (D / a + 1) (a * α) m‖) + Y) := by
    calc
      _ ≤ ∑ v ∈ range Y, ∑ a ∈ A,
          ‖shortWindowSum (dilationSequence a (coprimeRestriction q f)) D α v‖ := by
        apply sum_le_sum
        intro v _
        rw [truncated_shortWindowSum hf q K D v hq α]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro a ha
        have hap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hfb _ (Nat.mul_pos hq hap))
      _ = ∑ a ∈ A, ∑ v ∈ range Y,
          ‖shortWindowSum (dilationSequence a (coprimeRestriction q f)) D α v‖ := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have hap : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
        calc
          _ ≤ ∑ v ∈ range Y,
              (‖shortWindowSum (coprimeRestriction q f) (D / a + 1) (a * α) (v / a)‖ + 1) := by
            apply sum_le_sum
            intro v _
            rw [← norm_shortExponentialSum_eq_window]
            exact norm_shortExponentialSum_dilation_le _
              (coprimeRestriction_oneBounded q hfb) a D v hap α
          _ = (∑ v ∈ range Y,
              ‖shortWindowSum (coprimeRestriction q f) (D / a + 1) (a * α) (v / a)‖) + Y := by
            simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
          _ ≤ _ := add_le_add
            (quotient_sample_sum_le _ (fun _ => norm_nonneg _) a Y hap) le_rfl
  calc
    _ ≤ (∑ v ∈ range Y, ‖shortWindowSum (truncatedDilation q f K) D α v‖) +
        ∑ v ∈ range Y, ‖shortWindowSum (fun n => f (q * n)) D α v -
          shortWindowSum (truncatedDilation q f K) D α v‖ := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      have he : shortWindowSum (fun n => f (q * n)) D α v =
          shortWindowSum (truncatedDilation q f K) D α v +
          (shortWindowSum (fun n => f (q * n)) D α v -
            shortWindowSum (truncatedDilation q f K) D α v) := by abel
      calc
        _ = ‖shortWindowSum (truncatedDilation q f K) D α v +
            (shortWindowSum (fun n => f (q * n)) D α v -
              shortWindowSum (truncatedDilation q f K) D α v)‖ := congrArg norm he
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hs (truncated_window_error hfb q K D Y hq hK α)

end TwoPointCorrelations

end OAI
end U30_17

section U30_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_interval_packing {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ x i ∧ x i < b + δ)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS, hix⟩ := mem_filter.mp hi
  obtain ⟨hjS, hjx⟩ := mem_filter.mp hj
  by_contra hij
  have hh := hsep i hiS j hjS hij
  have habs : |x i - x j| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

lemma minor_arc_absolute_band_packing {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b + δ)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b + δ)
  have hP : P.card ≤ 1 := minor_arc_interval_packing S x δ b hsep
  have hQ : Q.card ≤ 1 := by
    apply minor_arc_interval_packing S (fun i => -x i) δ b
    intro i hi j hj hij
    simpa only [neg_sub_neg, abs_sub_comm] using hsep i hi j hj hij
  have hsub : S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hiS, hix⟩ := mem_filter.mp hi
    by_cases hx : 0 ≤ x i
    · apply mem_union_left
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hx] using hix⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_neg (lt_of_not_ge hx)] using hix⟩
  have hu := (card_le_card hsub).trans (card_union_le P Q)
  omega

end TwoPointCorrelations

end OAI
end U30_18

section U30_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_fiber_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (w : β → ℝ) (B : ℝ)
    (hmap : ∀ a ∈ S, f a ∈ T) (hw : ∀ b ∈ T, 0 ≤ w b)
    (hcard : ∀ b ∈ T, ((S.filter (fun a => f a = b)).card : ℝ) ≤ B) :
    (∑ a ∈ S, w (f a)) ≤ B * (∑ b ∈ T, w b) := by
  rw [← sum_fiberwise_of_maps_to hmap (fun a => w (f a)), mul_sum]
  apply sum_le_sum
  intro b hb
  calc
    _ = ((S.filter (fun a => f a = b)).card : ℝ) * w b := by
      rw [sum_congr rfl (fun a ha => congrArg w (mem_filter.mp ha).2)]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcard b hb) (hw b hb)

theorem minor_arc_prime_fourth_energy (P : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) (α : ℝ) (a b N : ℕ)
    (hP : ∀ p ∈ P, p ≤ N) :
    (∑ m ∈ Ico a b, ‖∑ p ∈ P, c p * additiveCharacter (α * p) m‖ ^ 4) ≤
      (Finset.addEnergy P P : ℝ) *
        ∑ n ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
          minorArcGeometricBound ((b - a : ℕ) : ℝ) (α * (n : ℝ)) := by
  let S := (P ×ˢ P) ×ˢ (P ×ˢ P)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun v =>
    ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2)
  have hmap : ∀ v ∈ S, f v ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hpq, hrs⟩ := mem_product.mp hv
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨hr, hs⟩ := mem_product.mp hrs
    have := hP p hp
    have := hP q hq
    have := hP r hr
    have := hP s hs
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have he := minor_arc_fiber_sum S (Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) f
    (fun n => minorArcGeometricBound ((b - a : ℕ) : ℝ) (α * (n : ℝ)))
    (Finset.addEnergy P P : ℝ) hmap
    (fun n _ => minor_arc_geometric_nonneg (Nat.cast_nonneg _) _)
    (fun n _ => by
      have hh := (Nat.cast_le (α := ℝ)).mpr (minor_arc_prime_shifted_fiber P n)
      simpa only [S, f] using hh)
  apply (minor_arc_prime_fourth P c hc α a b).trans
  convert he using 1
  dsimp [S, f]
  simp only [sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  congr 1
  push_cast
  ring

end TwoPointCorrelations

end OAI
end U30_19

section U30_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

noncomputable def minorArcWindowTerm (M A k H : ℕ) (z : ℂ) (β : ℝ) (m : ℕ) : ℂ :=
  if m ∈ minorArcWindowInterval M A k H then z * additiveCharacter β m else 0

lemma minor_arc_window_product (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ : ℝ) :
    (∑ m ∈ range M,
      minorArcWindowTerm M A k H z₁ β₁ m * minorArcWindowTerm M B l H z₂ β₂ m *
        conj (minorArcWindowTerm M C r H z₃ β₃ m) *
        conj (minorArcWindowTerm M D s H z₄ β₄ m)) =
      (z₁ * z₂ * conj z₃ * conj z₄) *
        ∑ m ∈ (minorArcWindowInterval M A k H ∩ minorArcWindowInterval M B l H) ∩
          (minorArcWindowInterval M C r H ∩ minorArcWindowInterval M D s H),
          additiveCharacter (β₁ + β₂ - β₃ - β₄) m := by
  let S := (minorArcWindowInterval M A k H ∩ minorArcWindowInterval M B l H) ∩
    (minorArcWindowInterval M C r H ∩ minorArcWindowInterval M D s H)
  let z := z₁ * z₂ * conj z₃ * conj z₄
  have hphase (m : ℕ) :
      additiveCharacter β₁ m * additiveCharacter β₂ m *
        conj (additiveCharacter β₃ m) * conj (additiveCharacter β₄ m) =
      additiveCharacter (β₁ + β₂ - β₃ - β₄) m := by
    simpa only [one_mul] using minor_arc_phase_four 1 β₁ β₂ β₃ β₄ m
  have he (m : ℕ) :
      minorArcWindowTerm M A k H z₁ β₁ m * minorArcWindowTerm M B l H z₂ β₂ m *
        conj (minorArcWindowTerm M C r H z₃ β₃ m) *
        conj (minorArcWindowTerm M D s H z₄ β₄ m) =
      if m ∈ S then z * additiveCharacter (β₁ + β₂ - β₃ - β₄) m else 0 := by
    by_cases ha : m ∈ minorArcWindowInterval M A k H
    · by_cases hb : m ∈ minorArcWindowInterval M B l H
      · by_cases hc : m ∈ minorArcWindowInterval M C r H
        · by_cases hd : m ∈ minorArcWindowInterval M D s H
          · simp only [minorArcWindowTerm, ha, hb, hc, hd, ite_true, S, mem_inter,
              and_self, map_mul, z]
            rw [← hphase]
            ring
          · simp [minorArcWindowTerm, S, ha, hb, hc, hd]
        · simp [minorArcWindowTerm, S, ha, hb, hc]
      · simp [minorArcWindowTerm, S, ha, hb]
    · simp [minorArcWindowTerm, S, ha]
  have hsub : S ⊆ range M := by
    intro m hm
    exact mem_range.mpr ((mem_minorArcWindowInterval M A k H m hA).mp
      (mem_inter.mp (mem_inter.mp hm).1).1).1
  have hfilt : (range M).filter (fun m => m ∈ S) = S := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right, fun hm => ⟨hsub hm, hm⟩⟩
  simp_rw [he]
  rw [← sum_filter, hfilt, mul_sum]

lemma minor_arc_window_product_bound (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ V : ℝ)
    (hz : ‖z₁ * z₂ * conj z₃ * conj z₄‖ ≤ 1)
    (hV : (H : ℝ) / A + 1 ≤ V) :
    ‖∑ m ∈ range M,
      minorArcWindowTerm M A k H z₁ β₁ m * minorArcWindowTerm M B l H z₂ β₂ m *
        conj (minorArcWindowTerm M C r H z₃ β₃ m) *
        conj (minorArcWindowTerm M D s H z₄ β₄ m)‖ ≤
      minorArcGeometricBound V (β₁ + β₂ - β₃ - β₄) := by
  rw [minor_arc_window_product M A B C D k l r s H hA, norm_mul]
  calc
    _ ≤ 1 * ‖∑ m ∈ (minorArcWindowInterval M A k H ∩ minorArcWindowInterval M B l H) ∩
        (minorArcWindowInterval M C r H ∩ minorArcWindowInterval M D s H),
        additiveCharacter (β₁ + β₂ - β₃ - β₄) m‖ :=
      mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact (minor_arc_four_window_kernel M A B C D k l r s H hA _).trans
        (minor_arc_geometric_mono hV _)

lemma minor_arc_window_product_support (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ V : ℝ)
    (hz : ‖z₁ * z₂ * conj z₃ * conj z₄‖ ≤ 1)
    (hV : (H : ℝ) / A + 1 ≤ V) :
    ‖∑ m ∈ range M,
      minorArcWindowTerm M A k H z₁ β₁ m * minorArcWindowTerm M B l H z₂ β₂ m *
        conj (minorArcWindowTerm M C r H z₃ β₃ m) *
        conj (minorArcWindowTerm M D s H z₄ β₄ m)‖ ≤
      if ((minorArcWindowInterval M A k H ∩ minorArcWindowInterval M B l H) ∩
          (minorArcWindowInterval M C r H ∩ minorArcWindowInterval M D s H)).Nonempty
      then minorArcGeometricBound V (β₁ + β₂ - β₃ - β₄) else 0 := by
  split_ifs with hs
  · exact minor_arc_window_product_bound M A B C D k l r s H hA
      z₁ z₂ z₃ z₄ β₁ β₂ β₃ β₄ V hz hV
  · have hempty := not_nonempty_iff_eq_empty.mp hs
    rw [minor_arc_window_product M A B C D k l r s H hA, hempty]
    simp

end TwoPointCorrelations

end OAI
end U30_20

section U30_21
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate

def HalaszWindowNear {k : ℕ} (δ : Fin k → ℝ)
    (β γ : Fin k → AddCircle (1:ℝ)) : Prop := ∀ j, ‖β j-γ j‖≤2*δ j

lemma halasz_window_common_near {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ))
    (hβ : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j)))
    (hγ : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))) :
    HalaszWindowNear δ β γ := by
  intro j
  have hb : ‖α j+β j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hβ j (mem_univ j)
  have hc : ‖α j+γ j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hγ j (mem_univ j)
  calc
    _ = ‖(α j+β j)-(α j+γ j)‖ := by congr 1; abel
    _ ≤ ‖α j+β j‖+‖α j+γ j‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

lemma halasz_window_product_bound {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ)) :
    ‖conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)‖≤
      if HalaszWindowNear δ β γ then ‖halaszTorusWindow δ (α+β)‖^2 else 0 := by
  by_cases hb : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j))
  · by_cases hc : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))
    · have hn := halasz_window_common_near δ α β γ hb hc
      simp [halaszTorusWindow,hb,hc,hn]
    · simp only [halaszTorusWindow,indicator_of_mem hb,indicator_of_notMem hc,
        mul_zero,norm_zero,norm_one,one_pow]
      split_ifs <;> norm_num
  · simp [halaszTorusWindow,hb]

lemma halasz_window_translate_memLp {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    MemLp (fun α => halaszTorusWindow δ (α+β)) 2 (halaszVinogradovHaar k) := by
  have : (halaszVinogradovHaar k).IsAddRightInvariant := by
    unfold halaszVinogradovHaar
    infer_instance
  exact (halasz_torus_window_memLp δ).comp_measurePreserving
    (measurePreserving_add_right (halaszVinogradovHaar k) β)

lemma halasz_window_overlap_integral {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖∫ α,conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)
      ∂halaszVinogradovHaar k‖≤
      if HalaszWindowNear δ β γ then ∏ j,2*δ j else 0 := by
  apply (norm_integral_le_integral_norm _).trans
  by_cases hn : HalaszWindowNear δ β γ
  · rw [ite_eq_left hn]
    have hi := (halasz_window_translate_memLp δ β).norm.integrable_sq
    have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      hi (Filter.Eventually.of_forall (fun α => by
        simpa only [ite_eq_left hn] using halasz_window_product_bound δ α β γ))
    apply hh.trans_eq
    have : (halaszVinogradovHaar k).IsAddRightInvariant := by
      unfold halaszVinogradovHaar
      infer_instance
    rw [integral_add_right_eq_self (fun α => ‖halaszTorusWindow δ α‖^2) β,
      halasz_torus_window_square_integral δ hδ hδhalf]
  · rw [ite_eq_right hn]
    have hz : ∀ α, ‖conj (halaszTorusWindow δ (α+β))*
        halaszTorusWindow δ (α+γ)‖=0 := by
      intro α
      have hh := halasz_window_product_bound δ α β γ
      rw [ite_eq_right hn] at hh
      exact le_antisymm hh (norm_nonneg _)
    simp only [hz,integral_zero,le_refl]

noncomputable def halaszWindowL2 {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) : Lp ℂ 2 (halaszVinogradovHaar k) :=
  (halasz_window_translate_memLp δ β).toLp (fun α => halaszTorusWindow δ (α+β))

lemma halasz_window_l2_coe {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (halaszWindowL2 δ β : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[halaszVinogradovHaar k]
      (fun α => halaszTorusWindow δ (α+β)) :=
  (halasz_window_translate_memLp δ β).coeFn_toLp

lemma halasz_window_l2_overlap {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖inner ℂ (halaszWindowL2 δ β) (halaszWindowL2 δ γ)‖≤
      if HalaszWindowNear δ β γ then ∏ j,2*δ j else 0 := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (halaszWindowL2 δ β α) (halaszWindowL2 δ γ α)
      ∂halaszVinogradovHaar k)=
      ∫ α,conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_window_l2_coe δ β,halasz_window_l2_coe δ γ] with α hb hc
    rw [hb,hc]
    simp only [RCLike.inner_apply']
  rw [he]
  exact halasz_window_overlap_integral δ hδ hδhalf β γ

end TwoPointCorrelations

end OAI
end U30_21

section U30_22
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

lemma mrt_interval_sum_measurable {α : Type*} [MeasurableSpace α]
    (S : Finset ℕ) (a : ℕ → ℂ) {x h : α → ℝ}
    (hx : Measurable x) (hh : Measurable h) :
    Measurable (fun t => mrtIntervalSum S a (x t) (h t)) := by
  apply Finset.measurable_sum
  intro n _
  exact Measurable.ite
    ((measurableSet_lt hx measurable_const).inter
      (measurableSet_le measurable_const (hx.add hh)))
    measurable_const measurable_const

lemma mrt_interval_sum_norm (S : Finset ℕ) (a : ℕ → ℂ) (x h : ℝ) :
    ‖mrtIntervalSum S a x h‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  unfold mrtIntervalSum
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using (norm_nonneg (a n))

lemma mrt_interval_sum_sq_integrableOn {α : Type*} [MeasurableSpace α]
    (S : Finset ℕ) (a : ℕ → ℂ) {μ : Measure α} {s : Set α}
    (hs : μ s ≠ ⊤) {x h : α → ℝ} (hx : Measurable x) (hh : Measurable h) :
    IntegrableOn (fun t => ‖mrtIntervalSum S a (x t) (h t)‖ ^ 2) s μ := by
  apply Measure.integrableOn_of_bounded hs
    (((mrt_interval_sum_measurable S a hx hh).norm.pow_const 2).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (mrt_interval_sum_norm S a (x t) (h t)) 2

lemma mrt_interval_sum_sq_intervalIntegrable (S : Finset ℕ) (a : ℕ → ℂ)
    {x h : ℝ → ℝ} (hx : Measurable x) (hh : Measurable h) (b c : ℝ) :
    IntervalIntegrable (fun t => ‖mrtIntervalSum S a (x t) (h t)‖ ^ 2)
      volume b c := by
  rw [intervalIntegrable_iff]
  apply mrt_interval_sum_sq_integrableOn S a _ hx hh
  exact measure_Ioc_lt_top.ne

lemma mrt_interval_sum_sq_split (S : Finset ℕ) (a : ℕ → ℂ) {x h w : ℝ}
    (hh : 0 ≤ h) (hw : h ≤ w) :
    ‖mrtIntervalSum S a x h‖ ^ 2 ≤
      2 * ‖mrtIntervalSum S a x w‖ ^ 2 +
        2 * ‖mrtIntervalSum S a (x + h) (w - h)‖ ^ 2 := by
  rw [← mrt_interval_sum_difference S a hh hw]
  have hn := norm_sub_le (mrtIntervalSum S a x w)
    (mrtIntervalSum S a (x + h) (w - h))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖mrtIntervalSum S a x w‖ -
    ‖mrtIntervalSum S a (x + h) (w - h)‖)]

theorem mrt_interval_sum_averaged_sq (S : Finset ℕ) (a : ℕ → ℂ)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖mrtIntervalSum S a x h‖ ^ 2 ≤ h⁻¹ *
      ((∫ w in h..3 * h, ‖mrtIntervalSum S a x w‖ ^ 2) +
        ∫ w in h..3 * h, ‖mrtIntervalSum S a (x + h) (w - h)‖ ^ 2) := by
  have hi₁ := mrt_interval_sum_sq_intervalIntegrable S a (x := fun _ => x) (h := id)
    measurable_const measurable_id h (3 * h)
  have hi₂ := mrt_interval_sum_sq_intervalIntegrable S a
    (x := fun _ => x+h) (h := fun w => w-h)
    measurable_const (measurable_id.sub measurable_const) h (3 * h)
  have hm := intervalIntegral.integral_mono_on (show h ≤ 3 * h by linarith)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ‖mrtIntervalSum S a x h‖ ^ 2) volume h (3 * h))
    ((hi₁.const_mul 2).add (hi₂.const_mul 2))
    (fun w hw => mrt_interval_sum_sq_split S a hh.le hw.1)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hi₁.const_mul 2) (hi₂.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  simp only [smul_eq_mul, id_eq] at hm
  apply (le_inv_mul_iff₀ hh).mpr
  nlinarith

end TwoPointCorrelations

end OAI
end U30_22

section U30_23
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

lemma mrt_log_window_measurable (S : Finset ℕ) (a : ℕ → ℂ) (v : ℝ) :
    Measurable (mrtLogWindow S a v) := by
  apply Finset.measurable_sum
  intro n _
  apply measurable_const.mul
  exact (show Measurable (fun y : ℝ => (Real.exp (-y) : ℂ)) by fun_prop).indicator
    measurableSet_Ico

lemma mrt_relative_interval_identity (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    mrtIntervalSum S a x (x * u) =
      (x : ℂ) * mrtLogWindow S a (Real.log (1 + u)) (Real.log x) := by
  rw [mrt_log_window_interval S hn a, Real.exp_neg,
    Real.exp_log hx, Real.exp_log (by linarith : 0 < 1 + u)]
  have he : ((1 + u) - 1) * x = x * u := by ring
  rw [he]
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma mrt_relative_interval_sq (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    ‖mrtIntervalSum S a x (x * u)‖ ^ 2 =
      x ^ 2 * ‖mrtLogWindow S a (Real.log (1 + u)) (Real.log x)‖ ^ 2 := by
  rw [mrt_relative_interval_identity S hn a hx hu, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, mul_pow]

lemma mrt_log_weight_integral_bound {g : ℝ → ℝ} (hgm : Measurable g)
    (hgi : Integrable g) (hgn : ∀ y, 0 ≤ g y) {N : ℝ} (hN : 0 < N) :
    (∫ x in N..3 * N, x ^ 3 * g (Real.log x)) ≤
      (3 * N) ^ 4 * ∫ y : ℝ, g y := by
  let b : ℝ → ℝ := fun x => x⁻¹ * g (Real.log x)
  have hbi : IntegrableOn b (Ioi 0) := by
    exact (integrableOn_comp_log_Ioi_zero g).mpr hgi
  have hs : Ioc N (3*N) ⊆ Ioi (0:ℝ) := fun x hx => lt_trans hN hx.1
  have hbn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (inv_nonneg.mpr hx.le) (hgn _)
  have hpoly (x : ℝ) (hx : x ∈ Ioc N (3*N)) :
      x ^ 3 * g (Real.log x) ≤ (3*N)^4 * b x := by
    have hx0 : 0 < x := lt_trans hN hx.1
    calc
      x ^ 3 * g (Real.log x) = x ^ 4 * b x := by
        dsimp [b]
        field_simp
      _ ≤ (3*N)^4 * b x := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx0.le hx.2 4) (mul_nonneg (inv_nonneg.mpr hx0.le) (hgn _))
  have hdom : IntegrableOn (fun x => (3*N)^4 * b x) (Ioc N (3*N)) :=
    (hbi.mono_set hs).const_mul _
  have hleft : IntegrableOn (fun x => x^3 * g (Real.log x)) (Ioc N (3*N)) := by
    apply hdom.mono' (((measurable_id.pow_const 3).mul
      (hgm.comp Real.measurable_log)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change ‖x^3 * g (Real.log x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (lt_trans hN hx.1).le _) (hgn _))]
    exact hpoly x hx
  rw [intervalIntegral.integral_of_le (by linarith : N ≤ 3*N)]
  calc
    _ ≤ ∫ x in Ioc N (3*N), (3*N)^4 * b x :=
      setIntegral_mono_on hleft hdom measurableSet_Ioc hpoly
    _ = (3*N)^4 * ∫ x in Ioc N (3*N), b x := integral_const_mul _ _
    _ ≤ (3*N)^4 * ∫ x in Ioi (0:ℝ), b x := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hbi hbn hs.eventuallySubset) (by positivity)
    _ = _ := by
      rw [show (∫ x in Ioi (0:ℝ), b x) = ∫ y : ℝ, g y by
        exact integral_comp_log_Ioi_zero g]

theorem mrt_relative_window_energy (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) {N u : ℝ} (hN : 0 < N) (hu : 0 ≤ u) :
    (∫ x in N..3*N, x * ‖mrtIntervalSum S a x (x*u)‖ ^ 2) ≤
      (3*N)^4 * ∫ y : ℝ, ‖mrtLogWindow S a (Real.log (1+u)) y‖ ^ 2 := by
  calc
    _ = ∫ x in N..3*N,
        x^3 * ‖mrtLogWindow S a (Real.log (1+u)) (Real.log x)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      change x * ‖mrtIntervalSum S a x (x*u)‖ ^ 2 = _
      rw [uIcc_of_le (by linarith : N ≤ 3*N)] at hx
      rw [mrt_relative_interval_sq S hn a (lt_of_lt_of_le hN hx.1) hu]
      ring
    _ ≤ _ := mrt_log_weight_integral_bound
      ((mrt_log_window_measurable S a _).norm.pow_const 2)
      ((mrt_log_window_memLp S a _).integrable_norm_pow (by norm_num))
      (fun _ => sq_nonneg _) hN

end TwoPointCorrelations

end OAI
end U30_23
