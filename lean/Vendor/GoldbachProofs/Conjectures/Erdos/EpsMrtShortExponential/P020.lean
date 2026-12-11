import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P002
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P007
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P015
import Conjectures.Erdos.EpsMrtShortExponential.P018
import Conjectures.Erdos.EpsMrtShortExponential.P019

section U20_0
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable def mrtPrimePowerCoefficient (P : Finset ℕ) (a : ℕ → ℂ)
    (r n : ℕ) : ℂ :=
  ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
    (fun v => (∏ i, v i) = n), ∏ i, a (v i)

lemma mrt_prime_tuple_range (P : Finset ℕ) (N r : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    (v : Fin r → ℕ) (hv : v ∈ Fintype.piFinset fun _ : Fin r => P) :
    (∏ i, v i) ∈ Ioc 0 (N ^ r) := by
  have hm : ∀ i, v i ∈ P := Fintype.mem_piFinset.mp hv
  refine mem_Ioc.mpr ⟨prod_pos fun i _ => (hP _ (hm i)).pos, ?_⟩
  calc
    _ ≤ ∏ _i : Fin r, N := prod_le_prod fun i _ => hN _ (hm i)
    _ = _ := by simp

theorem mrt_prime_power_coefficient_mass (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N) :
    (∑ n ∈ Ioc 0 (N ^ r), ‖mrtPrimePowerCoefficient P a r n‖ ^ 2) ≤
      (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r := by
  let S := Fintype.piFinset fun _ : Fin r => P
  have hs : ∀ v ∈ S, ∀ i, (v i).Prime := by
    intro v hv i
    exact hP _ (Fintype.mem_piFinset.mp hv i)
  calc
    _ ≤ ∑ n ∈ Ioc 0 (N ^ r), (r.factorial : ℝ) *
        ∑ v ∈ S.filter (fun v => (∏ i, v i) = n), ‖∏ i, a (v i)‖ ^ 2 := by
      apply sum_le_sum
      intro n _
      exact mrt_prime_product_coefficient_sq S hs (fun v => ∏ i, a (v i)) n
    _ = (r.factorial : ℝ) * ∑ v ∈ S, ‖∏ i, a (v i)‖ ^ 2 := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to (fun v hv => mrt_prime_tuple_range P N r hP hN v hv) _
    _ = _ := by
      congr 1
      simp only [norm_prod, ← prod_pow]
      exact (sum_pow' P (fun p => ‖a p‖ ^ 2) r).symm

lemma mrt_prime_tuple_phase {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, 0 < v i) (t : ℝ) :
    (∏ i, Complex.exp (((-Real.log (v i : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_sum]
  have hl : Real.log ((∏ i, v i : ℕ) : ℝ) = ∑ i, Real.log (v i : ℝ) := by
    push_cast
    exact Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'
  rw [hl]
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [← sum_mul, ← sum_mul, sum_neg_distrib]

theorem mrt_prime_polynomial_power (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N) (t : ℝ) :
    (mrtExponentialPolynomial P a (fun p => -Real.log (p : ℝ)) t) ^ r =
      mrtExponentialPolynomial (Ioc 0 (N ^ r)) (mrtPrimePowerCoefficient P a r)
        (fun n => -Real.log (n : ℝ)) t := by
  unfold mrtExponentialPolynomial
  rw [sum_pow']
  symm
  calc
    _ = ∑ n ∈ Ioc 0 (N ^ r), ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
        (fun v => (∏ i, v i) = n),
          (∏ i, a (v i)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      exact sum_mul _ _ _
    _ = ∑ v ∈ Fintype.piFinset fun _ : Fin r => P,
        (∏ i, a (v i)) *
          Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      calc
        _ = ∑ n ∈ Ioc 0 (N ^ r), ∑ v ∈ (Fintype.piFinset fun _ : Fin r => P).filter
            (fun v => (∏ i, v i) = n), (∏ i, a (v i)) *
              Complex.exp (((-Real.log ((∏ i, v i : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
          apply sum_congr rfl
          intro n _
          apply sum_congr rfl
          intro v hv
          rw [(mem_filter.mp hv).2]
        _ = _ := sum_fiberwise_of_maps_to
          (fun v hv => mrt_prime_tuple_range P N r hP hN v hv) _
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [prod_mul_distrib, mrt_prime_tuple_phase v
        (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) t]

theorem mrt_prime_polynomial_moment (P : Finset ℕ) (a : ℕ → ℂ)
    (N r : ℕ) (hP : ∀ p ∈ P, p.Prime) (hN : ∀ p ∈ P, p ≤ N)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial P a (fun p => -Real.log (p : ℝ)) t‖ ^
      (2 * r)) ≤
      8 * Real.exp 1 * (T + (N ^ r : ℕ)) *
        (r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r := by
  have he : (fun t => ‖mrtExponentialPolynomial P a
      (fun p => -Real.log (p : ℝ)) t‖ ^ (2 * r)) =
      fun t => ‖mrtExponentialPolynomial (Ioc 0 (N ^ r))
        (mrtPrimePowerCoefficient P a r) (fun n => -Real.log (n : ℝ)) t‖ ^ 2 := by
    funext t
    rw [← mrt_prime_polynomial_power P a N r hP hN t, norm_pow, ← pow_mul]
    rw [Nat.mul_comm]
  rw [he]
  apply (mrt_dirichlet_mean_square (N ^ r) (mrtPrimePowerCoefficient P a r) hT).trans
  calc
    _ ≤ (8 * Real.exp 1 * (T + (N ^ r : ℕ))) *
        ((r.factorial : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ r) := by
      apply mul_le_mul_of_nonneg_left (mrt_prime_power_coefficient_mass P a N r hP hN)
      positivity
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U20_0

section U20_1
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_continuous_square_integrable {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E := by
  have hi : IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE

lemma mrt_restricted_square_le_interval {F : ℝ → ℂ} (hF : Continuous F)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤ ∫ t in -T..T, ‖F t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact setIntegral_mono_set
    (mrt_continuous_square_integrable hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)

theorem mrt_restricted_product_sum_energy {ι : Type*} (J : Finset ι)
    (Q R : ι → ℝ → ℂ) (hR : ∀ j ∈ J, Continuous (R j))
    (A : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J, ∀ t ∈ E, ‖Q j t‖ ≤ A j) :
    (∫ t in E, ‖∑ j ∈ J, Q j t * R j t‖ ^ 2) ≤
      (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 *
        (∫ t in -T..T, ‖R j t‖ ^ 2) := by
  have hi (j : ι) (hj : j ∈ J) := mrt_continuous_square_integrable (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E, (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * ‖R j t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))).const_mul _)
      intro t ht
      apply (mrt_norm_sum_sq_le_card J (fun j => Q j t * R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * (∫ t in E, ‖R j t‖ ^ 2) := by
      rw [integral_const_mul, integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))]
      simp only [integral_const_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (mrt_restricted_square_le_interval (hR j hj) hT hE) (sq_nonneg _)

theorem mrt_restricted_energy_split (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖F t‖ ^ 2) ≤
      2 * (∫ t in -T..T, ‖F t - G t‖ ^ 2) + 2 * (∫ t in E, ‖G t‖ ^ 2) := by
  have hiG := mrt_continuous_square_integrable hG hT hE
  have hiD : IntegrableOn (fun t => ‖F t - G t‖ ^ 2) E :=
    mrt_continuous_square_integrable (hF.sub hG) hT hE
  calc
    _ ≤ ∫ t in E, (2 * ‖F t - G t‖ ^ 2 + 2 * ‖G t‖ ^ 2) := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiD.const_mul 2).add (hiG.const_mul 2))
      intro t _
      change ‖F t‖ ^ 2 ≤ 2 * ‖F t - G t‖ ^ 2 + 2 * ‖G t‖ ^ 2
      have ht := norm_add_le (F t - G t) (G t)
      rw [sub_add_cancel] at ht
      nlinarith [sq_nonneg (‖F t - G t‖ - ‖G t‖), norm_nonneg (F t),
        norm_nonneg (F t - G t), norm_nonneg (G t)]
    _ = 2 * (∫ t in E, ‖F t - G t‖ ^ 2) + 2 * (∫ t in E, ‖G t‖ ^ 2) := by
      rw [integral_add (hiD.const_mul 2) (hiG.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (mrt_restricted_square_le_interval (hF.sub hG) hT hE) (by norm_num)) le_rfl

end TwoPointCorrelations

end OAI
end U20_1

section U20_2
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable def mrtLogWindowAtom (b a y : ℝ) : ℂ :=
  (Ico (b - a) b).indicator (fun y => (Real.exp (-y) : ℂ)) y

noncomputable def mrtWindowMultiplier (a t : ℝ) : ℂ :=
  (Complex.exp (((1 : ℂ) + (t : ℂ) * I) * a) - 1) / ((1 : ℂ) + (t : ℂ) * I)

lemma mrtLogWindowAtom_memLp (b a : ℝ) (p : ℝ≥0∞) :
    MemLp (mrtLogWindowAtom b a) p := by
  have hs : volume (Ico (b - a) b) ≠ ⊤ :=
    ne_of_lt ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
  have hh := memLp_indicator_const p measurableSet_Ico.nullMeasurableSet (Real.exp (a - b)) (Or.inr hs)
  apply hh.mono'
  · exact (Continuous.aestronglyMeasurable (by fun_prop :
      Continuous (fun y : ℝ => (Real.exp (-y) : ℂ)))).indicator measurableSet_Ico
  · filter_upwards with y
    by_cases hy : y ∈ Ico (b - a) b
    · simp only [mrtLogWindowAtom, indicator_of_mem hy, norm_real, Real.norm_eq_abs,
        Real.abs_exp]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    · simp [mrtLogWindowAtom, hy]

lemma mrtLogWindowAtom_integrable (b a : ℝ) : Integrable (mrtLogWindowAtom b a) :=
  (memLp_one_iff_integrable).mp (mrtLogWindowAtom_memLp b a 1)

lemma mrt_one_add_imaginary_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem mrt_log_window_fourier (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    𝓕 (mrtLogWindowAtom b a) t =
      Complex.exp (-((1 : ℂ) + (2 * Real.pi * t : ℝ) * I) * b) *
        mrtWindowMultiplier a (2 * Real.pi * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let d : ℂ := 1 + (2 * Real.pi * t : ℝ) * I
  have hd : d ≠ 0 := mrt_one_add_imaginary_ne_zero _
  have he : (fun y : ℝ =>
      Complex.exp ((-2 * Real.pi * y * t : ℝ) * I) • mrtLogWindowAtom b a y) =
      (Ico (b - a) b).indicator (fun y => Complex.exp (-d * y)) := by
    funext y
    by_cases hy : y ∈ Ico (b - a) b
    · simp only [mrtLogWindowAtom, indicator_of_mem hy, smul_eq_mul,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [d]
      push_cast
      ring
    · simp [mrtLogWindowAtom, hy]
  rw [he, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show b - a ≤ b by linarith),
    integral_exp_mul_complex (neg_ne_zero.mpr hd)]
  have hex : -d * ((b - a : ℝ) : ℂ) = -d * b + d * a := by push_cast; ring
  rw [hex, Complex.exp_add]
  change (Complex.exp (-d * b) - Complex.exp (-d * b) * Complex.exp (d * a)) / -d =
    Complex.exp (-d * b) * ((Complex.exp (d * a) - 1) / d)
  field_simp
  ring

lemma mrt_log_window_membership {n : ℕ} (hn : 0 < n) (a y : ℝ) :
    y ∈ Ico (Real.log (n : ℝ) - a) (Real.log (n : ℝ)) ↔
      Real.exp y < n ∧ (n : ℝ) ≤ Real.exp a * Real.exp y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hhi : Real.exp y < n ↔ y < Real.log (n : ℝ) := by
    nth_rewrite 1 [← Real.exp_log hn0]
    exact Real.exp_lt_exp
  have hlo : (n : ℝ) ≤ Real.exp a * Real.exp y ↔ Real.log (n : ℝ) - a ≤ y := by
    rw [← Real.exp_add]
    nth_rewrite 1 [← Real.exp_log hn0]
    rw [Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  simp only [mem_Ico, hhi, hlo, and_comm]

noncomputable def mrtLogWindow (S : Finset ℕ) (a : ℕ → ℂ) (v y : ℝ) : ℂ :=
  ∑ n ∈ S, a n * mrtLogWindowAtom (Real.log (n : ℝ)) v y

theorem mrt_log_window_interval (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) (v y : ℝ) :
    mrtLogWindow S a v y = (Real.exp (-y) : ℂ) *
      mrtIntervalSum S a (Real.exp y) ((Real.exp v - 1) * Real.exp y) := by
  have he : Real.exp y + (Real.exp v - 1) * Real.exp y = Real.exp v * Real.exp y := by ring
  simp only [mrtLogWindow, mrtIntervalSum, Finset.mul_sum, he]
  apply Finset.sum_congr rfl
  intro n hnS
  have hm := mrt_log_window_membership (hn n hnS) v y
  by_cases hy : y ∈ Ico (Real.log (n : ℝ) - v) (Real.log (n : ℝ))
  · have hi := hm.mp hy
    simp only [mrtLogWindowAtom, indicator_of_mem hy, ite_eq_left hi]
    ring
  · have hi : ¬(Real.exp y < n ∧ (n : ℝ) ≤ Real.exp v * Real.exp y) :=
      fun h => hy (hm.mpr h)
    simp only [mrtLogWindowAtom, indicator_of_notMem hy, ite_eq_right hi, mul_zero]

end TwoPointCorrelations

end OAI
end U20_2

section U20_3
namespace Erdos970

open Complex Topology Filter Interval Set Asymptotics

lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -((deriv riemannZeta) / riemannZeta) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by

  let F := fun s : ℂ => -((deriv riemannZeta) / riemannZeta) s - (s - 1)⁻¹

  have h_F_bigO : F =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
    have h_fun_eq : F = (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
      ext s
      simp only [F, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, neg_div]
    rw [h_fun_eq]
    exact riemannZetaLogDerivResidueBigO

  let u := fun (delta : ℝ) => (1 : ℂ) + delta
  have h_tendsto : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] 1) := by

    apply tendsto_inf.mpr
    constructor
    ·
      have h_cont : Continuous u := continuous_const.add continuous_ofReal

      have h_tendsto_nhds : Tendsto u (𝓝 0) (𝓝 (u 0)) := h_cont.continuousAt.tendsto

      simp only [u, Complex.ofReal_zero, add_zero] at h_tendsto_nhds

      exact h_tendsto_nhds.mono_left nhdsWithin_le_nhds
    ·

      simp

      filter_upwards [self_mem_nhdsWithin] with delta h_delta_pos
      simp only [u]

      refine add_ne_left.mpr ?_
      rw [Complex.ofReal_ne_zero]
      exact ne_of_gt h_delta_pos

  have h_comp := h_F_bigO.comp_tendsto h_tendsto

  convert h_comp using 1
  ext delta

  simp only [F, u, Function.comp_apply, Pi.div_apply]
  rw [inv_eq_one_div]
  aesop
  all_goals rfl

lemma Z0bound :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := Z0bound_aux

end Erdos970
end U20_3

section U20_4
namespace OAI
noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.GoldbachSelberg

def sieve (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Icc 1 (N - 1)) (fun x => x * (N - x)) P hP
    (goldbachSieveDensity N) (goldbachSieveDensity_isMultiplicative N)
    (fun p hp _ => goldbachSieveDensity_prime_pos N p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one N p hp (fun _ => hN))

def denominator (N P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, if d ≤ z then
    goldbachSieveDensity N d *
      ∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹ else 0

theorem normalizer_eq_denominator (N P z : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) :
    SelbergOptimal.normalizer (sieve N P hN hP) z = denominator N P z := by
  unfold SelbergOptimal.normalizer denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem denominator_pos (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) : 0 < denominator N P z := by
  rw [← normalizer_eq_denominator N P z hN hP]
  exact SelbergOptimal.normalizer_pos _ hz

theorem rem_bound (N P d : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) [NeZero d] :
    |(sieve N P hN hP).rem d| ≤ goldbachSieveRootCount N d := by
  unfold sieve
  rw [PrimePairSieve.imageSieve_rem]
  simpa using goldbach_polynomial_count_density_discrepancy N d

theorem rem_lcm_bound (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(sieve N P hN hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha2 := goldbachSieveRootCount_le_two_pow N a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow N b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (goldbachSieveRootCount N (Nat.lcm a b) : ℝ) := rem_bound N P _ hN hP
    _ ≤ (goldbachSieveRootCount N a : ℝ) * goldbachSieveRootCount N b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le N a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

theorem primePairs_le (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) :
    ((PrimePairSieve.primePairs N).card : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) / denominator N P z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * P.primeFactors.card := by
  let s := sieve N P hN hP
  have he := SelbergOptimal.siftedSum_le_log_error s hz
    (fun a ha b hb => rem_lcm_bound N P hN hP a ha b hb)
  have hsum : s.siftedSum = ((PrimePairSieve.siftedPairs N P).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = ((N - 1 : ℕ) : ℝ) := by
    simp [s, sieve, PrimePairSieve.imageSieve]
  have hnorm : SelbergOptimal.normalizer s z = denominator N P z :=
    normalizer_eq_denominator N P z hN hP
  rw [hsum, hmass, hnorm] at he
  have hpairs : ((PrimePairSieve.primePairs N).card : ℝ) ≤
      (PrimePairSieve.siftedPairs N P).card + 2 * P.primeFactors.card := by
    exact_mod_cast PrimePairSieve.card_primePairs_le_sifted N P hP.ne_zero
  linarith

theorem denominator_primorial (N z : ℕ) :
    denominator N (primorial z) z =
      ∑ d ∈ Icc 1 z, if Squarefree d then
        goldbachSieveDensity N d *
          ∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹ else 0 := by
  classical
  unfold denominator
  rw [← sum_filter]
  have hsets : (primorial z).divisors.filter (fun d => d ≤ z) =
      (Icc 1 z).filter Squarefree := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hdz⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hd, hdz⟩,
        (squarefree_primorial z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)⟩
    · rintro ⟨⟨hdpos, hdz⟩, hsq⟩
      exact ⟨Nat.mem_divisors.mpr
        ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial hdz),
          primorial_ne_zero z⟩, hdz⟩
  rw [hsets, sum_filter]

theorem primePairs_le_primorial (N : ℕ) (hN : 2 ∣ N) {z : ℕ} (hz : 1 ≤ z) :
    ((PrimePairSieve.primePairs N).card : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) / denominator N (primorial z) z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * (Nat.primesLE z).card := by
  simpa only [primeFactors_primorial] using
    primePairs_le N (primorial z) hN (squarefree_primorial z) hz

end Problem337.GoldbachSelberg

end

end OAI
end U20_4

section U20_5
namespace OAI

namespace J970

section

open Filter Set
open scoped Topology ContDiff
namespace ErdosLocalFiberGraphs
open ErdosImplicitCurvature ErdosDivisibleInflection

theorem exists_local_graph_iff (Q : Bivariate) (x y : ℝ)
    (hQ : peval Q x y = 0) (hQy : peval (partialY Q) x y ≠ 0)
    (V : Set ℝ) (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ (a b : ℝ) (W : Set ℝ) (f : ℝ → ℝ),
      a < x ∧ x < b ∧ IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧ f x = y ∧
      ContDiffOn ℝ 2 f (Ioo a b) ∧
      (∀ t ∈ Ioo a b, f t ∈ W) ∧
      (∀ t ∈ Ioo a b, peval (partialY Q) t (f t) ≠ 0) ∧
      (∀ t ∈ Ioo a b, ∀ z ∈ W, peval Q t z = 0 ↔ z = f t) := by
  have hc : ContDiffAt ℝ 2 (planeEval Q) (x,y) := (contDiff_planeEval Q 2).contDiffAt
  have hi : (fderiv ℝ (planeEval Q) (x,y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [fderiv_planeEval_inr]
    exact scalar_map_invertible _ hQy
  let f := hc.implicitFunction (by norm_num) hi
  have hfx : f x = y := hc.implicitFunction_apply_self (by norm_num) hi
  have hcf : ContDiffAt ℝ 2 f x := hc.contDiffAt_implicitFunction (by norm_num) hi
  have heq : ∀ᶠ v in 𝓝 (x,y), peval Q v.1 v.2 = 0 ↔ v.2 = f v.1 := by
    have h := hc.eventually_apply_eq_iff_implicitFunction (by norm_num) hi
    exact h.mono fun v hv => by simpa only [planeEval, hQ, eq_comm] using hv
  obtain ⟨U,V₀,hU,hxU,hV₀,hyV₀,hUV⟩ := mem_nhds_prod_iff'.mp heq
  let W := V ∩ V₀
  have hW : IsOpen W := hV.inter hV₀
  have hyW : y ∈ W := ⟨hyV,hyV₀⟩
  have hmem : ∀ᶠ t in 𝓝 x, f t ∈ W :=
    hcf.continuousAt.preimage_mem_nhds (hfx ▸ hW.mem_nhds hyW)
  have hpair : ContinuousAt (fun t : ℝ => (t,f t)) x :=
    continuousAt_id.prodMk hcf.continuousAt
  have hplane : ContinuousAt (planeEval (partialY Q)) (x,f x) :=
    (contDiff_planeEval (partialY Q) 0).continuous.continuousAt
  have hcy : ContinuousAt (fun t => peval (partialY Q) t (f t)) x := by
    change ContinuousAt (planeEval (partialY Q) ∘ (fun t : ℝ => (t,f t))) x
    exact ContinuousAt.comp (f := fun t : ℝ => (t,f t)) hplane hpair
  have hny : ∀ᶠ t in 𝓝 x, peval (partialY Q) t (f t) ≠ 0 := by
    apply hcy.eventually_ne
    rwa [hfx]
  obtain ⟨D,hD,hfD⟩ := hcf.contDiffOn (m := 2) le_rfl (by norm_num)
  have hN : U ∩ D ∩ {t | f t ∈ W} ∩ {t | peval (partialY Q) t (f t) ≠ 0} ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hxU) hD) hmem) hny
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hs : Ioo (x-eps) (x+eps) ⊆
      U ∩ D ∩ {t | f t ∈ W} ∩ {t | peval (partialY Q) t (f t) ≠ 0} := by
    simpa only [Real.ball_eq_Ioo] using hball
  refine ⟨x-eps,x+eps,W,f,by linarith,by linarith,hW,hyW,
    inter_subset_left,hfx,hfD.mono (fun t ht => (hs ht).1.1.2),
    (fun t ht => (hs ht).1.2),(fun t ht => (hs ht).2),?_⟩
  intro t ht z hz
  exact hUV (a := (t,z)) ⟨(hs ht).1.1.1,hz.2⟩

end ErdosLocalFiberGraphs

end

end J970

end OAI
end U20_5

section U20_6
namespace OAI

namespace J970

namespace ErdosInverseCRT
open scoped Classical

noncomputable def crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) : Finset (ZMod (∏ i,m i)) :=
  (Fintype.piFinset E).map (ZMod.prodEquivPi m hcop).symm.toEquiv.toEmbedding

theorem mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (r : ZMod (∏ i,m i)) :
    r ∈ crtResidues m hcop E ↔ ∀ i,(ZMod.prodEquivPi m hcop r) i ∈ E i := by
  constructor
  · intro hr
    obtain ⟨f,hf,hfr⟩ := Finset.mem_map.mp hr
    have he : ZMod.prodEquivPi m hcop r = f := by
      rw [← hfr]
      exact (ZMod.prodEquivPi m hcop).apply_symm_apply f
    rw [he]
    exact Fintype.mem_piFinset.mp hf
  · intro hr
    exact Finset.mem_map.mpr ⟨ZMod.prodEquivPi m hcop r,Fintype.mem_piFinset.mpr hr,
      (ZMod.prodEquivPi m hcop).symm_apply_apply r⟩

theorem crtResidues_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (E : ∀ i,Finset (ZMod (m i))) :
    (crtResidues m hcop E).card = ∏ i,(E i).card := by
  rw [crtResidues,Finset.card_map,Fintype.card_piFinset]

theorem intCast_mem_crtResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (s : ℤ) :
    (s : ZMod (∏ i,m i)) ∈ crtResidues m hcop E ↔ ∀ i,(s : ZMod (m i)) ∈ E i := by
  rw [mem_crtResidues]
  have he (i : ι) : ZMod.prodEquivPi m hcop (s : ZMod (∏ j,m j)) i = (s : ZMod (m i)) := by
    rw [ZMod.prodEquivPi_apply]
    exact map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) s
  simp only [he]

end ErdosInverseCRT

namespace Erdos66Dependency.SingleResidueCount

open Finset

noncomputable def residueClass (a b Q r : ℤ) : Finset ℤ :=
  (Ico a b).filter (fun x => Int.ModEq Q x r)

theorem count_exact (a b Q r : ℤ) (hQ : 0 < Q) :
    ((residueClass a b Q r).card : ℤ) =
      max (⌈((b : ℚ) - r) / Q⌉ - ⌈((a : ℚ) - r) / Q⌉) 0 :=
  Int.Ico_filter_modEq_card a b hQ r

lemma count_error_rat (a b Q r : ℤ) (hQ : 0 < Q) (hab : a ≤ b) :
    |((residueClass a b Q r).card : ℚ) - ((b : ℚ) - a) / Q| ≤ 1 := by
  have hQQ : (0:ℚ) < Q := by exact_mod_cast hQ
  have hx : ((a : ℚ) - r) / Q ≤ ((b : ℚ) - r) / Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast sub_le_sub_right hab r) hQQ.le
  have hceil := Int.ceil_mono hx
  have hcount := count_exact a b Q r hQ
  rw [max_eq_left (sub_nonneg.mpr hceil)] at hcount
  have hcast := congrArg (fun z : ℤ => (z : ℚ)) hcount
  push_cast at hcast
  rw [hcast]
  have ha := Int.le_ceil (((a : ℚ) - r) / Q)
  have ha' := Int.ceil_lt_add_one (((a : ℚ) - r) / Q)
  have hb := Int.le_ceil (((b : ℚ) - r) / Q)
  have hb' := Int.ceil_lt_add_one (((b : ℚ) - r) / Q)
  have heq : ((b : ℚ) - a) / Q = ((b : ℚ) - r) / Q - ((a : ℚ) - r) / Q := by ring
  rw [heq,abs_le]
  constructor <;> linarith

theorem count_error_length (a b Q r : ℤ) (hQ : 0 < Q) (hab : a ≤ b) :
    |((residueClass a b Q r).card : ℝ) - ((b : ℝ) - a) / Q| ≤ 1 := by
  have h := count_error_rat a b Q r hQ hab
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

theorem count_error (a b Q r : ℤ) (hQ : 0 < Q) :
    |((residueClass a b Q r).card : ℝ) - ((Ico a b).card : ℝ) / Q| ≤ 1 := by
  by_cases hab : a ≤ b
  · have hc : ((Ico a b).card : ℤ) = b-a := by
      rw [Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hc
    push_cast at hcast
    rw [hcast]
    exact count_error_length a b Q r hQ hab
  · have he : Ico a b = (∅ : Finset ℤ) := Ico_eq_empty_of_le (le_of_not_ge hab)
    simp [residueClass,he]

end Erdos66Dependency.SingleResidueCount

namespace ErdosVarianceMoments
open scoped Classical
open scoped Classical

theorem crt_coordinate_val {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    [NeZero (∏ i,m i)] (r : ZMod (∏ i,m i)) (i : ι) :
    (ZMod.prodEquivPi m hcop r) i = (r.val : ZMod (m i)) := by
  calc
    (ZMod.prodEquivPi m hcop r) i =
        (ZMod.prodEquivPi m hcop (r.val : ZMod (∏ j,m j))) i := by
      rw [ZMod.natCast_zmod_val]
    _ = (r.val : ZMod (m i)) := by
      rw [ZMod.prodEquivPi_apply]
      exact map_natCast (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))) r.val

theorem literal_residue_choices_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    [NeZero (∏ i,m i)] (E : ∀ i,Finset (ZMod (m i))) :
    (Finset.univ.filter (fun r : ZMod (∏ i,m i) => ∀ i,(r.val : ZMod (m i)) ∈ E i)).card =
      ∏ i,(E i).card := by
  have he : Finset.univ.filter (fun r : ZMod (∏ i,m i) => ∀ i,(r.val : ZMod (m i)) ∈ E i) =
      ErdosInverseCRT.crtResidues m hcop E := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ErdosInverseCRT.mem_crtResidues,
      crt_coordinate_val]
  rw [he,ErdosInverseCRT.crtResidues_card]

theorem canonical_filter_card (N : ℕ) [NeZero N] (f : ℕ → Prop) [DecidablePred f] :
    (Finset.univ.filter (fun r : ZMod N => f r.val)).card =
      ((Finset.range N).filter f).card := by
  apply Finset.card_bij (fun r _ => r.val)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.val_lt,(Finset.mem_filter.mp hr).2⟩
  · intro r _hr s _hs he
    exact ZMod.val_injective N he
  · intro n hn
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    refine ⟨(n : ZMod N),?_,?_⟩
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
      exact (Finset.mem_filter.mp hn).2
    · simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hlt]

noncomputable def allowedClasses (S : Finset ℕ) (p : ℕ) [NeZero p]
    (u : (ZMod p)ˣ) (c : ZMod p) : Finset (ZMod p) :=
  Finset.univ \ forbiddenClasses S p u c

theorem mem_allowedClasses (S : Finset ℕ) (p : ℕ) [NeZero p]
    (u : (ZMod p)ˣ) (c x : ZMod p) :
    x ∈ allowedClasses S p u c ↔ ∀ j ∈ S,x+(u : ZMod p)*(j : ZMod p) ≠ c := by
  simp only [allowedClasses,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_forbiddenClasses,
    not_exists,not_and]

theorem allowedClasses_card (S : Finset ℕ) (p : ℕ) [NeZero p]
    (u : (ZMod p)ˣ) (c : ZMod p) :
    (allowedClasses S p u c).card = p-(positionResidues S p).card := by
  rw [allowedClasses,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,ZMod.card,
    forbiddenClasses_card]

end ErdosVarianceMoments

namespace ErdosInverseCRT
open scoped Classical

noncomputable def integerCRTResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (E : ∀ i,Finset (ZMod (m i))) : Finset ℤ :=
  (crtResidues m hcop E).image (fun r => (r.val : ℤ))

theorem integerCRTResidues_card {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) :
    (integerCRTResidues m hcop E).card = ∏ i,(E i).card := by
  let : NeZero (∏ i,m i) := ⟨hN.ne'⟩
  have hinj : Function.Injective (fun r : ZMod (∏ i,m i) => (r.val : ℤ)) := by
    intro r s he
    exact ZMod.val_injective _ (Int.ofNat_inj.mp he)
  rw [integerCRTResidues,Finset.card_image_of_injective _ hinj,crtResidues_card]

theorem integerCRTResidues_subset {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) :
    integerCRTResidues m hcop E ⊆ Finset.Ico 0 (∏ i,m i : ℕ) := by
  let : NeZero (∏ i,m i) := ⟨hN.ne'⟩
  intro s hs
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt r⟩

theorem emod_mem_integerCRTResidues {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) (s : ℤ) :
    s % (∏ i,m i : ℕ) ∈ integerCRTResidues m hcop E ↔ ∀ i,(s : ZMod (m i)) ∈ E i := by
  let : NeZero (∏ i,m i) := ⟨hN.ne'⟩
  rw [← intCast_mem_crtResidues m hcop E s,← ZMod.val_intCast s]
  constructor
  · intro hs
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hs
    have heq : r = (s : ZMod (∏ i,m i)) := ZMod.val_injective _ (Int.ofNat_inj.mp he)
    rwa [← heq]
  · intro hs
    exact Finset.mem_image.mpr ⟨(s : ZMod (∏ i,m i)),hs,rfl⟩

theorem product_card_le_moduli {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (E : ∀ i,Finset (ZMod (m i))) (hm : ∀ i,0 < m i) :
    (∏ i,(E i).card) ≤ ∏ i,m i := by
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro i hi
  let : NeZero (m i) := ⟨(hm i).ne'⟩
  simpa only [ZMod.card] using Finset.card_le_univ (E i)

end ErdosInverseCRT

namespace Erdos66Dependency.ResidueLifts

open Finset SingleResidueCount

noncomputable def liftsOn (J : Finset ℤ) (Q : ℤ) (A : Finset ℤ) : Finset ℤ :=
  J.filter (fun x => x % Q ∈ A)

theorem lifts_eq_union (a b Q : ℤ) (A : Finset ℤ) (hA : A ⊆ Ico 0 Q) :
    liftsOn (Ico a b) Q A = A.biUnion (residueClass a b Q) := by
  classical
  ext x
  simp only [liftsOn,mem_filter,mem_biUnion,residueClass]
  constructor
  · rintro ⟨hx,hA⟩
    exact ⟨x % Q,hA,hx,by unfold Int.ModEq; rw [Int.emod_emod]⟩
  · rintro ⟨r,hr,hx,hmod⟩
    have hrange := mem_Ico.mp (hA hr)
    have he : x % Q=r := by simpa only [Int.ModEq,Int.emod_eq_of_lt hrange.1 hrange.2] using hmod
    exact ⟨hx,he ▸ hr⟩

theorem classes_disjoint (a b Q : ℤ) (A : Finset ℤ) (hA : A ⊆ Ico 0 Q) :
    (A : Set ℤ).PairwiseDisjoint (residueClass a b Q) := by
  intro r hr s hs hne
  apply Finset.disjoint_left.mpr
  intro x hxr hxs
  have hrange := mem_Ico.mp (hA hr)
  have hsrange := mem_Ico.mp (hA hs)
  have hmodr := (mem_filter.mp hxr).2
  have hmods := (mem_filter.mp hxs).2
  have heqR : x % Q=r := by simpa only [Int.ModEq,Int.emod_eq_of_lt hrange.1 hrange.2] using hmodr
  have heqS : x % Q=s := by simpa only [Int.ModEq,Int.emod_eq_of_lt hsrange.1 hsrange.2] using hmods
  exact hne (heqR.symm.trans heqS)

theorem count_eq_sum (a b Q : ℤ) (A : Finset ℤ) (hA : A ⊆ Ico 0 Q) :
    (liftsOn (Ico a b) Q A).card = ∑ r ∈ A, (residueClass a b Q r).card := by
  rw [lifts_eq_union a b Q A hA,card_biUnion (classes_disjoint a b Q A hA)]

theorem count_error (a b Q : ℤ) (A : Finset ℤ) (hQ : 0 < Q) (hA : A ⊆ Ico 0 Q) :
    |((liftsOn (Ico a b) Q A).card : ℝ) - ((Ico a b).card : ℝ) * A.card / Q| ≤ A.card := by
  rw [count_eq_sum a b Q A hA,Nat.cast_sum]
  have heq : (∑ r ∈ A, ((residueClass a b Q r).card : ℝ)) - ((Ico a b).card : ℝ)*A.card/Q =
      ∑ r ∈ A, (((residueClass a b Q r).card : ℝ) - ((Ico a b).card : ℝ)/Q) := by
    rw [sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ∑ r ∈ A, |((residueClass a b Q r).card : ℝ) - ((Ico a b).card : ℝ)/Q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ A, (1:ℝ) := sum_le_sum (fun r _ => SingleResidueCount.count_error a b Q r hQ)
    _ = (A.card:ℝ) := by simp

lemma card_Ico_real {a b : ℤ} (hab : a ≤ b) : ((Ico a b).card : ℝ) = (b:ℝ)-a := by
  have h : ((Ico a b).card : ℤ) = b-a := by rw [Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  have hh := congrArg (fun z : ℤ => (z:ℝ)) h
  push_cast at hh
  exact hh

theorem count_error_length (a b Q : ℤ) (A : Finset ℤ) (hQ : 0 < Q)
    (hA : A ⊆ Ico 0 Q) (hab : a ≤ b) :
    |((liftsOn (Ico a b) Q A).card : ℝ) - ((b:ℝ)-a)*A.card/Q| ≤ A.card := by
  simpa only [card_Ico_real hab] using count_error a b Q A hQ hA

theorem count_error_Icc (a b Q : ℤ) (A : Finset ℤ) (hQ : 0 < Q) (hA : A ⊆ Ico 0 Q) :
    |((liftsOn (Icc a b) Q A).card : ℝ) - ((Icc a b).card : ℝ)*A.card/Q| ≤ A.card := by
  have he : Icc a b = Ico a (b+1) := by ext x; simp only [mem_Icc,mem_Ico]; omega
  rw [he]
  exact count_error a (b+1) Q A hQ hA

theorem count_error_Ioc (a b Q : ℤ) (A : Finset ℤ) (hQ : 0 < Q) (hA : A ⊆ Ico 0 Q) :
    |((liftsOn (Ioc a b) Q A).card : ℝ) - ((Ioc a b).card : ℝ)*A.card/Q| ≤ A.card := by
  have he : Ioc a b = Ico (a+1) (b+1) := by ext x; simp only [mem_Ioc,mem_Ico]; omega
  rw [he]
  exact count_error (a+1) (b+1) Q A hQ hA

theorem count_error_Ioo (a b Q : ℤ) (A : Finset ℤ) (hQ : 0 < Q) (hA : A ⊆ Ico 0 Q) :
    |((liftsOn (Ioo a b) Q A).card : ℝ) - ((Ioo a b).card : ℝ)*A.card/Q| ≤ A.card := by
  have he : Ioo a b = Ico (a+1) b := by ext x; simp only [mem_Ioo,mem_Ico]; omega
  rw [he]
  exact count_error (a+1) b Q A hQ hA

end Erdos66Dependency.ResidueLifts

namespace ErdosInverseCRT
open Erdos66Dependency
open scoped Classical
open scoped Classical

noncomputable def crtSlopes {ι : Type*} [Fintype ι] (a b : ℤ) (m : ι → ℕ)
    (E : ∀ i,Finset (ZMod (m i))) : Finset ℤ :=
  (Finset.Ico a b).filter (fun s => ∀ i,(s : ZMod (m i)) ∈ E i)

theorem crtSlopes_eq_lifts {ι : Type*} [Fintype ι] (a b : ℤ) (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) :
    crtSlopes a b m E = ResidueLifts.liftsOn (Finset.Ico a b) (∏ i,m i : ℕ) (integerCRTResidues m hcop E) := by
  ext s
  simp only [crtSlopes,ResidueLifts.liftsOn,Finset.mem_filter,emod_mem_integerCRTResidues m hcop E hN s]

theorem crt_interval_count_upper {ι : Type*} [Fintype ι] (a b : ℤ) (hab : a ≤ b) (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) :
    ((crtSlopes a b m E).card : ℝ) ≤
      ((b : ℝ)-(a : ℝ))*((∏ i,(E i).card : ℕ) : ℝ)/(∏ i,m i : ℕ)+((∏ i,(E i).card : ℕ) : ℝ) := by
  have hQ : (0 : ℤ) < (∏ i,m i : ℕ) := by exact_mod_cast hN
  have hh := ResidueLifts.count_error_length a b (∏ i,m i : ℕ) (integerCRTResidues m hcop E)
    hQ (integerCRTResidues_subset m hcop E hN) hab
  rw [← crtSlopes_eq_lifts a b m hcop E hN,integerCRTResidues_card m hcop E hN] at hh
  have hup := (abs_le.mp hh).2
  push_cast at hup ⊢
  linarith

theorem crt_initial_count_upper {ι : Type*} [Fintype ι] (p : ℕ) (m : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (E : ∀ i,Finset (ZMod (m i))) (hN : 0 < ∏ i,m i) :
    ((crtSlopes 0 p m E).card : ℝ) ≤
      (p : ℝ)*((∏ i,(E i).card : ℕ) : ℝ)/(∏ i,m i : ℕ)+((∏ i,(E i).card : ℕ) : ℝ) := by
  simpa only [Int.cast_natCast,Int.cast_zero,sub_zero] using
    crt_interval_count_upper 0 p (Int.natCast_nonneg p) m hcop E hN

end ErdosInverseCRT

namespace ErdosCoprimeResidueInterval
open scoped Classical

abbrev binaryModuli (d l : ℕ) (i : Bool) : ℕ := match i with
  | false => d
  | true => l

theorem binary_coprime (d l : ℕ) (h : d.Coprime l) :
    Pairwise (fun i j => Nat.Coprime (binaryModuli d l i) (binaryModuli d l j)) := by
  intro i j hij
  cases i <;> cases j
  · exact False.elim (hij rfl)
  · exact h
  · exact h.symm
  · exact False.elim (hij rfl)

noncomputable def binaryClasses (d l : ℕ) (A : Finset (ZMod l)) (i : Bool) :
    Finset (ZMod (binaryModuli d l i)) := match i with
  | false => {0}
  | true => A

theorem binary_modulus_product (d l : ℕ) : (∏ i : Bool,binaryModuli d l i) = d*l := by
  simp [binaryModuli,mul_comm]

noncomputable def divisibleResidues (d l : ℕ) (h : d.Coprime l) (A : Finset (ZMod l)) : Finset ℤ :=
  ErdosInverseCRT.integerCRTResidues (binaryModuli d l) (binary_coprime d l h) (binaryClasses d l A)

theorem divisibleResidues_card (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (h : d.Coprime l) (A : Finset (ZMod l)) : (divisibleResidues d l h A).card = A.card := by
  have hN : 0 < ∏ i : Bool,binaryModuli d l i := by rw [binary_modulus_product]; positivity
  unfold divisibleResidues
  rw [ErdosInverseCRT.integerCRTResidues_card _ _ _ hN]
  simp only [Fintype.prod_bool,binaryClasses,Finset.card_singleton,mul_one]

theorem divisibleResidues_range (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (h : d.Coprime l) (A : Finset (ZMod l)) :
    divisibleResidues d l h A ⊆ Finset.Ico 0 (d*l : ℕ) := by
  have hN : 0 < ∏ i : Bool,binaryModuli d l i := by rw [binary_modulus_product]; positivity
  simpa only [divisibleResidues,binary_modulus_product] using ErdosInverseCRT.integerCRTResidues_subset
    (binaryModuli d l) (binary_coprime d l h) (binaryClasses d l A) hN

theorem mem_divisibleResidues (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (h : d.Coprime l) (A : Finset (ZMod l)) (m : ℤ) :
    m % (d*l : ℕ) ∈ divisibleResidues d l h A ↔ (d : ℤ) ∣ m ∧ (m : ZMod l) ∈ A := by
  have hN : 0 < ∏ i : Bool,binaryModuli d l i := by rw [binary_modulus_product]; positivity
  unfold divisibleResidues
  rw [← binary_modulus_product d l,ErdosInverseCRT.emod_mem_integerCRTResidues _ _ _ hN]
  simp only [Bool.forall_bool,binaryClasses,binaryModuli]
  change ((m : ZMod d) ∈ ({0} : Finset (ZMod d)) ∧ (m : ZMod l) ∈ A) ↔ _
  rw [Finset.mem_singleton,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem divisible_residue_count (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (h : d.Coprime l) (A : Finset (ZMod l)) (b c : ℤ) :
    |(((Finset.Ico b c).filter (fun m : ℤ => (d : ℤ) ∣ m ∧ (m : ZMod l) ∈ A)).card : ℝ) -
      ((Finset.Ico b c).card : ℝ)*(A.card : ℝ)/((d : ℝ)*l)| ≤ A.card := by
  have he : (Finset.Ico b c).filter (fun m : ℤ => (d : ℤ) ∣ m ∧ (m : ZMod l) ∈ A) =
      Erdos66Dependency.ResidueLifts.liftsOn (Finset.Ico b c) (d*l : ℕ) (divisibleResidues d l h A) := by
    ext m
    simp only [Erdos66Dependency.ResidueLifts.liftsOn,Finset.mem_filter,
      mem_divisibleResidues d l hd hl h A]
  rw [he]
  have hh := Erdos66Dependency.ResidueLifts.count_error b c (d*l : ℕ) (divisibleResidues d l h A)
    (by exact_mod_cast Nat.mul_pos hd hl) (divisibleResidues_range d l hd hl h A)
  simpa only [divisibleResidues_card d l hd hl h A,Nat.cast_mul,Int.cast_mul,Int.cast_natCast] using hh

end ErdosCoprimeResidueInterval

namespace ErdosInverseCRT
open scoped Classical

def affineEquiv {R : Type*} [CommRing R] (c : Rˣ) (b : R) : R ≃ R where
  toFun s := (c : R)*s+b
  invFun t := (↑(c⁻¹) : R)*(t-b)
  left_inv s := by
    change (↑(c⁻¹) : R)*((c : R)*s+b-b) = s
    have he : (c : R)*s+b-b = (c : R)*s := by ring
    rw [he,Units.inv_mul_cancel_left]
  right_inv t := by
    change (c : R)*((↑(c⁻¹) : R)*(t-b))+b = t
    rw [Units.mul_inv_cancel_left]
    ring

noncomputable def affineResidues {R : Type*} [CommRing R] (c : Rˣ) (b : R) (E : Finset R) : Finset R :=
  E.map (affineEquiv c b).symm.toEmbedding

theorem mem_affineResidues {R : Type*} [CommRing R] (c : Rˣ) (b : R) (E : Finset R) (s : R) :
    s ∈ affineResidues c b E ↔ (c : R)*s+b ∈ E := by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hs
    have hh : (c : R)*s+b = t := by
      rw [← he]
      exact (affineEquiv c b).apply_symm_apply t
    rwa [hh]
  · intro hs
    exact Finset.mem_map.mpr ⟨(c : R)*s+b,hs,(affineEquiv c b).symm_apply_apply s⟩

theorem affineResidues_card {R : Type*} [CommRing R] (c : Rˣ) (b : R) (E : Finset R) :
    (affineResidues c b E).card = E.card := Finset.card_map _

theorem source_edge_class_affine {R : Type*} [CommRing R] (p q : Rˣ) (a b s : R) :
    (a-b-(q : R)*s)*(↑((p*q)⁻¹) : R) =
      (↑(-(p⁻¹)) : R)*s+(a-b)*(↑((p*q)⁻¹) : R) := by
  have hc : (q : R)*(↑((p*q)⁻¹) : R) = (↑(p⁻¹) : R) := by
    change (↑(q*(p*q)⁻¹) : R) = (↑(p⁻¹) : R)
    congr 1
    simp [mul_inv_rev]
  calc
    _ = (a-b)*(↑((p*q)⁻¹) : R)-s*((q : R)*(↑((p*q)⁻¹) : R)) := by ring
    _ = _ := by rw [hc];simp only [Units.val_neg];ring

end ErdosInverseCRT

namespace ErdosCoprimeResidueInterval
open scoped ArithmeticFunction.Moebius
open scoped Classical

noncomputable def coprimeResidues (H l : ℕ) (A : Finset (ZMod l)) (b c : ℤ) : Finset ℤ :=
  (Finset.Ico b c).filter (fun m => H.Coprime m.natAbs ∧ (m : ZMod l) ∈ A)

theorem coprime_residue_count (H l : ℕ) (hH : 0 < H) (hl : 0 < l)
    (hcop : H.Coprime l) (A : Finset (ZMod l)) (b c : ℤ) :
    |((coprimeResidues H l A b c).card : ℝ) - ((Finset.Ico b c).card : ℝ)*
      ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))| ≤
        (H.divisors.card : ℝ)*(A.card : ℝ) := by
  classical
  let f (d : ℕ) := (((Finset.Ico b c).filter
    (fun m : ℤ => (d : ℤ) ∣ m ∧ (m : ZMod l) ∈ A)).card : ℝ)
  have hcount : ((coprimeResidues H l A b c).card : ℝ) =
      ∑ d ∈ H.divisors, (μ d : ℝ)*f d := by
    convert coprime_count_expansion H hH (Finset.Ico b c) (fun m : ℤ => (m : ZMod l) ∈ A) using 1
    · apply congrArg (fun S : Finset ℤ => (S.card : ℝ))
      ext m
      simp only [coprimeResidues,Finset.mem_filter]
    · apply Finset.sum_congr rfl
      intro d _
      congr 1
      apply congrArg (fun S : Finset ℤ => (S.card : ℝ))
      ext m
      simp only [Finset.mem_filter]
  have he : ((coprimeResidues H l A b c).card : ℝ) - ((Finset.Ico b c).card : ℝ)*
      ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ)) =
      ∑ d ∈ H.divisors, (μ d : ℝ)*(f d-((Finset.Ico b c).card : ℝ)*(A.card : ℝ)/((d : ℝ)*l)) := by
    rw [hcount]
    rw [← moebius_density H hH]
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [f]
    ring
  rw [he]
  calc
    _ ≤ ∑ d ∈ H.divisors, |(μ d : ℝ)*(f d-((Finset.Ico b c).card : ℝ)*(A.card : ℝ)/((d : ℝ)*l))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ H.divisors, (A.card : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdl : d.Coprime l := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hd) hcop
      have herr := divisible_residue_count d l hd0 hl hdl A b c
      change |(μ d : ℝ)*(f d-((Finset.Ico b c).card : ℝ)*(A.card : ℝ)/((d : ℝ)*l))| ≤ (A.card : ℝ)
      rw [abs_mul]
      exact (mul_le_mul (moebius_abs_le_one d) herr (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp

theorem coprime_residue_count_length (H l : ℕ) (hH : 0 < H) (hl : 0 < l)
    (hcop : H.Coprime l) (A : Finset (ZMod l)) (b c : ℤ) (hbc : b ≤ c) :
    |((coprimeResidues H l A b c).card : ℝ) - ((c : ℝ)-b)*
      ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))| ≤
        (H.divisors.card : ℝ)*(A.card : ℝ) := by
  simpa only [Erdos66Dependency.ResidueLifts.card_Ico_real hbc] using
    coprime_residue_count H l hH hl hcop A b c

end ErdosCoprimeResidueInterval

namespace ErdosCoprimeResidueInterval
open scoped Classical

noncomputable def realCoprimeResidues (H l : ℕ) (A : Finset (ZMod l)) (b c : ℝ) : Finset ℤ :=
  coprimeResidues H l A ⌈b⌉ ⌈c⌉

theorem mem_realCoprimeResidues (H l : ℕ) (A : Finset (ZMod l)) (b c : ℝ) (m : ℤ) :
    m ∈ realCoprimeResidues H l A b c ↔
      b ≤ (m : ℝ) ∧ (m : ℝ) < c ∧ H.Coprime m.natAbs ∧ (m : ZMod l) ∈ A := by
  simp only [realCoprimeResidues,coprimeResidues,Finset.mem_filter,Finset.mem_Ico,
    Int.ceil_le,Int.lt_ceil,and_assoc]

theorem ceiling_interval_error (b c : ℝ) (hbc : b ≤ c) :
    |((Finset.Ico ⌈b⌉ ⌈c⌉).card : ℝ)-(c-b)| ≤ 1 := by
  rw [Erdos66Dependency.ResidueLifts.card_Ico_real (Int.ceil_mono hbc),abs_le]
  constructor <;> linarith [Int.le_ceil b,Int.ceil_lt_add_one b,Int.le_ceil c,Int.ceil_lt_add_one c]

theorem coprime_density_bounds (H l : ℕ) (hH : 0 < H) (hl : 0 < l) (A : Finset (ZMod l)) :
    0 ≤ ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ)) ∧
      ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ)) ≤ (A.card : ℝ) := by
  have hV : (H.totient : ℝ)/(H : ℝ) ≤ 1 :=
    (div_le_one (show (0 : ℝ) < H by exact_mod_cast hH)).mpr (by exact_mod_cast Nat.totient_le H)
  have hAl : (A.card : ℝ)/(l : ℝ) ≤ A.card :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hl)
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right hV (by positivity)).trans (by simpa only [one_mul] using hAl)

theorem real_coprime_residue_count (H l : ℕ) (hH : 0 < H) (hl : 0 < l)
    (hcop : H.Coprime l) (A : Finset (ZMod l)) (b c : ℝ) (hbc : b ≤ c) :
    |((realCoprimeResidues H l A b c).card : ℝ) - (c-b)*
      ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))| ≤
        2*(H.divisors.card : ℝ)*(A.card : ℝ) := by
  let rho := ((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))
  let L := ((Finset.Ico ⌈b⌉ ⌈c⌉).card : ℝ)
  have hr := coprime_density_bounds H l hH hl A
  have hbase := coprime_residue_count H l hH hl hcop A ⌈b⌉ ⌈c⌉
  have hround := ceiling_interval_error b c hbc
  have hpert : |(L-(c-b))*rho| ≤ A.card := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right hround hr.1).trans (by simpa only [one_mul] using hr.2)
  have ht : (1 : ℝ) ≤ H.divisors.card := by
    exact_mod_cast Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hH.ne'⟩)
  have htA := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg A.card)
  have he : ((realCoprimeResidues H l A b c).card : ℝ)-(c-b)*rho =
      (((coprimeResidues H l A ⌈b⌉ ⌈c⌉).card : ℝ)-L*rho)+(L-(c-b))*rho := by
    dsimp [realCoprimeResidues]
    ring
  change |((realCoprimeResidues H l A b c).card : ℝ)-(c-b)*((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))| ≤ _
  rw [mul_assoc,he]
  have hh := abs_add_le (((coprimeResidues H l A ⌈b⌉ ⌈c⌉).card : ℝ)-L*rho) ((L-(c-b))*rho)
  change |((coprimeResidues H l A ⌈b⌉ ⌈c⌉).card : ℝ)-L*((H.totient : ℝ)/(H : ℝ))*((A.card : ℝ)/(l : ℝ))| ≤ _ at hbase
  rw [mul_assoc] at hbase
  nlinarith [hh,hpert,hbase,htA]

end ErdosCoprimeResidueInterval

end J970

end OAI
end U20_6

section U20_7
namespace OAI

namespace J970

section

namespace ErdosDivisibleInflection

open ErdosImplicitCurvature ErdosCriticalGeometry

theorem peval_eq_eval_pair (Q : MV ℝ) (x y : ℝ) :
    peval Q x y = MvPolynomial.eval ![x,y] Q := by
  have h : (fun i : Fin 2 => if i = 0 then x else y) = ![x,y] := by
    funext i
    fin_cases i <;> simp
  simp only [peval,h]

theorem complexify_inflection (Q : MV ℝ) :
    complexify (inflectionPolynomial Q) = inflection (complexify Q) := by
  unfold inflectionPolynomial partialX partialY inflection
  simp only [complexify, map_add, map_sub, map_mul, map_pow, map_ofNat,
    ← MvPolynomial.pderiv_map, map_neg]
  ring

theorem inflection_zero_of_complex_divisibility (Q : MV ℝ)
    (hdiv : complexify Q ∣ inflection (complexify Q)) (x y : ℝ)
    (hQ : peval Q x y = 0) : peval (inflectionPolynomial Q) x y = 0 := by
  have hQC : MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (complexify Q) = 0 := by
    rw [complexify_eval, ← peval_eq_eval_pair, hQ]
    simp
  obtain ⟨H,hH⟩ := hdiv
  have hIC : MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (inflection (complexify Q)) = 0 := by
    rw [hH, map_mul, hQC, zero_mul]
  rw [← complexify_inflection, complexify_eval, Complex.ofReal_eq_zero] at hIC
  rwa [peval_eq_eval_pair]

theorem real_divisibility_to_complex (Q : MV ℝ) (hdiv : Q ∣ inflectionPolynomial Q) :
    complexify Q ∣ inflection (complexify Q) := by
  rw [← complexify_inflection]
  exact map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hdiv

theorem zero_second_derivative_on_divisible_graph (Q : MV ℝ) (f : ℝ → ℝ) (a b : ℝ)
    (hdiv : complexify Q ∣ inflection (complexify Q))
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hcurve : ∀ t ∈ Set.Ioo a b, peval Q t (f t) = 0)
    (hQy : ∀ t ∈ Set.Ioo a b, peval (partialY Q) t (f t) ≠ 0) :
    ∀ t ∈ Set.Ioo a b, deriv (deriv f) t = 0 := by
  intro t ht
  apply (curvature_zero_iff Q f isOpen_Ioo hf hcurve ht (hQy t ht)).mpr
  exact inflection_zero_of_complex_divisibility Q hdiv t (f t) (hcurve t ht)

end ErdosDivisibleInflection

end

end J970

end OAI
end U20_7

section U20_8
namespace OAI

open scoped BigOperators ComplexConjugate

namespace TwoPointCorrelations

noncomputable def naturalCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q)

lemma naturalCharacter_multiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Multiplicative (naturalCharacter χ) := by
  intro m n _ _ _
  simp [naturalCharacter, map_mul]

lemma naturalCharacter_oneBounded {q : ℕ} (χ : DirichletCharacter ℂ q) :
    OneBounded (naturalCharacter χ) := by
  intro n _
  exact χ.norm_le_one _

@[simp] lemma naturalCharacter_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    naturalCharacter χ 1 = 1 := by simp [naturalCharacter]

lemma character_conj_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  rw [show conj (χ a) = χ⁻¹ a from MulChar.star_apply' χ a, MulChar.inv_apply]
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]

lemma residue_character_orthogonality {q c k : ℕ} (hq : 0 < q)
    (hc : c.Coprime q) :
    (if k % q = c % q then (1 : ℂ) else 0) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, conj (naturalCharacter χ c) * naturalCharacter χ k := by
  let : NeZero q := ⟨hq.ne'⟩
  have hcunit : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hc
  have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hcunit (k : ZMod q)
  have htot : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have heq : ((c : ZMod q) = (k : ZMod q)) ↔ k % q = c % q := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact eq_comm
  simp_rw [naturalCharacter, character_conj_unit _ hcunit]
  simp only [hs, heq]
  split_ifs <;> simp_all

lemma scaled_residue_iff {d q c n : ℕ} (hd : 0 < d) (hn : d ∣ n) :
    n % (d * q) = (d * c) % (d * q) ↔ (n / d) % q = c % q := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left k hd, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact Nat.mul_left_cancel_iff hd

lemma dvd_of_scaled_residue {d q c n : ℕ}
    (h : n % (d * q) = (d * c) % (d * q)) : d ∣ n := by
  have hr : d ∣ n % (d * q) := by
    rw [h, Nat.mul_mod_mul_left]
    exact dvd_mul_right d _
  have ht : d ∣ (d * q) * (n / (d * q)) := dvd_mul_of_dvd_left (dvd_mul_right d q) _
  simpa only [Nat.mod_add_div] using dvd_add hr ht

theorem residue_indicator_eq_character_dilations (l b n : ℕ) (hl : 0 < l) :
    (if n % l = b % l then (1 : ℂ) else 0) =
      ((l / b.gcd l).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (l / b.gcd l),
          conj (naturalCharacter χ (b / b.gcd l)) *
            dilate (b.gcd l) (naturalCharacter χ) n := by
  let d := b.gcd l
  let q := l / d
  let c := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b hl
  have hdl : d ∣ l := Nat.gcd_dvd_right b l
  have hdb : d ∣ b := Nat.gcd_dvd_left b l
  have hlq : l = d * q := (Nat.mul_div_cancel' hdl).symm
  have hbc : b = d * c := (Nat.mul_div_cancel' hdb).symm
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hl hdl) hd
  have hc : c.Coprime q := Nat.coprime_div_gcd_div_gcd hd
  change (if n % l = b % l then (1 : ℂ) else 0) =
    (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      conj (naturalCharacter χ c) * dilate d (naturalCharacter χ) n
  by_cases hn : d ∣ n
  · simp only [dilate, ite_eq_left hn]
    rw [hlq, hbc]
    simp only [scaled_residue_iff hd hn]
    exact residue_character_orthogonality hq hc
  · have hnres : n % l ≠ b % l := by
      intro h
      apply hn
      apply dvd_of_scaled_residue (q := q) (c := c)
      simpa only [← hlq, ← hbc] using h
    simp [hnres, dilate, hn]

theorem residue_indicator_eq_components (l b n : ℕ) (hl : 0 < l) (hn : 0 < n) :
    (if n % l = b % l then (1 : ℂ) else 0) =
      ((l / b.gcd l).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (l / b.gcd l),
          ∑ E ∈ (b.gcd l).primeFactors.powerset,
            (conj (naturalCharacter χ (b / b.gcd l)) * (-1 : ℂ) ^ E.card) *
              dilationComponent (b.gcd l) (naturalCharacter χ) E n := by
  rw [residue_indicator_eq_character_dilations l b n hl]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [dilate_eq_sum_components (b.gcd l) (naturalCharacter χ)
    (Nat.gcd_pos_of_pos_right b hl) (naturalCharacter_multiplicative χ)
    (naturalCharacter_one χ) hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E _
  ring

lemma Multiplicative.mul {f g : ℕ → ℂ} (hf : Multiplicative f) (hg : Multiplicative g) :
    Multiplicative (fun n => f n * g n) := by
  intro m n hm hn hcop
  dsimp only
  rw [hf m n hm hn hcop, hg m n hm hn hcop]
  ring

lemma OneBounded.mul {f g : ℕ → ℂ} (hf : OneBounded f) (hg : OneBounded g) :
    OneBounded (fun n => f n * g n) := by
  intro n hn
  rw [norm_mul]
  exact (mul_le_mul (hf n hn) (hg n hn) (norm_nonneg _) zero_le_one).trans_eq
    (by norm_num)

noncomputable def residueComponent {q : ℕ} (f : ℕ → ℂ) (d : ℕ)
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) (n : ℕ) : ℂ :=
  f n * dilationComponent d (naturalCharacter χ) E n

lemma residueComponent_multiplicative {q : ℕ} (f : ℕ → ℂ) (d : ℕ)
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) (hf : Multiplicative f) :
    Multiplicative (residueComponent f d χ E) :=
  hf.mul (dilationComponent_multiplicative d (naturalCharacter χ) E)

lemma residueComponent_oneBounded {q : ℕ} (f : ℕ → ℂ) (d : ℕ)
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) (hf : OneBounded f) :
    OneBounded (residueComponent f d χ E) :=
  hf.mul (dilationComponent_oneBounded d (naturalCharacter χ) E
    (naturalCharacter_oneBounded χ))

lemma residueComponent_nonpretentious {q : ℕ} (f : ℕ → ℂ) (d : ℕ)
    (χ : DirichletCharacter ℂ q) (E : Finset ℕ) (hq : 0 < q)
    (hf : OneBounded f) (hfnp : UniformlyNonpretentious f) :
    UniformlyNonpretentious (residueComponent f d χ E) := by
  apply (hfnp.twistByCharacter χ hq).finite_prime_change d.primeFactors
    (hf.twistByCharacter χ) (residueComponent_oneBounded f d χ E hf)
  intro p hp hpD
  unfold residueComponent TwoPointCorrelations.twistByCharacter
  congr 1
  simpa only [pow_one, naturalCharacter] using
    dilationComponent_prime_pow d (naturalCharacter χ) E (naturalCharacter_one χ) hp hpD 1

theorem residue_weight_eq_components (f : ℕ → ℂ) (l b n : ℕ)
    (hl : 0 < l) (hn : 0 < n) :
    (if n % l = b % l then f n else 0) =
      ((l / b.gcd l).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (l / b.gcd l),
          ∑ E ∈ (b.gcd l).primeFactors.powerset,
            (conj (naturalCharacter χ (b / b.gcd l)) * (-1 : ℂ) ^ E.card) *
              residueComponent f (b.gcd l) χ E n := by
  calc
    _ = f n * (if n % l = b % l then (1 : ℂ) else 0) := by split_ifs <;> simp
    _ = _ := by
      rw [residue_indicator_eq_components l b n hl hn, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E _
      unfold residueComponent
      ring

end TwoPointCorrelations

end OAI
end U20_8

section U20_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical BigOperators

noncomputable def mrtCorrectionWeight (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (mrtCorrection f) n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))

noncomputable def mrtCorrectionEulerConstant : ℝ :=
  2 / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))

noncomputable def mrtCorrectionBound : ℝ :=
  Real.exp (mrtCorrectionEulerConstant * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))

lemma mrtCorrectionWeight_nonneg (f : ℕ → ℂ) (n : ℕ) :
    0 ≤ mrtCorrectionWeight f n := by
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma mrtCorrectionWeight_zero (f : ℕ → ℂ) : mrtCorrectionWeight f 0 = 0 := by
  simp [mrtCorrectionWeight]

lemma mrtCorrectionWeight_one (f : ℕ → ℂ) : mrtCorrectionWeight f 1 = 1 := by
  simp [mrtCorrectionWeight, mrtCorrection, mrtArithmetic]

lemma mrtCorrectionWeight_mul (f : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    mrtCorrectionWeight f (m * n) = mrtCorrectionWeight f m * mrtCorrectionWeight f n := by
  have hmult : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  unfold mrtCorrectionWeight
  rw [hmult.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

lemma mrtCorrectionWeight_prime_pow (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCorrectionWeight f (p ^ k) =
      ‖mrtCorrectionLocal f p k‖ * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
  unfold mrtCorrectionWeight
  rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos k), mrtCorrection_prime_pow f hp,
    Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]

lemma mrtCorrectionEulerConstant_nonneg : 0 ≤ mrtCorrectionEulerConstant := by
  have hlt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hlt.le)

lemma mrt_correction_local_summable (f : ℕ → ℂ) (hf : OneBounded f)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => mrtCorrectionWeight f (p ^ k)) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp.one_lt) (by norm_num)
  apply Summable.of_nonneg_of_le (fun k => mrtCorrectionWeight_nonneg f (p ^ k))
    (f := fun k => 2 * r ^ k)
  · intro k
    rw [mrtCorrectionWeight_prime_pow f hp]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 k)
    rcases k with _ | k
    · simp
    · exact mrtCorrectionLocal_norm_le f hf hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one hr0 hr1).mul_left 2

lemma mrt_correction_local_sum_bound (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, mrtCorrectionWeight f (p ^ k)) ≤
      Real.exp (mrtCorrectionEulerConstant * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  let rho : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrho : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrle : r ≤ rho := Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by exact_mod_cast hp.two_le) (by norm_num)
  have hr1 : r < 1 := hrle.trans_lt hrho
  have hsum := mrt_correction_local_summable f hf hp
  have htail := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
  have ht : (∑' k : ℕ, mrtCorrectionWeight f (p ^ (k + 2))) ≤
      (2 * r ^ 2) * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
      (fun k => ?_) htail
    change mrtCorrectionWeight f (p ^ (k + 2)) ≤ _
    rw [mrtCorrectionWeight_prime_pow f hp, pow_add]
    have hb := mrtCorrectionLocal_norm_le f hf hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * (r ^ k * r ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hs : (∑' k : ℕ, mrtCorrectionWeight f (p ^ k)) ≤
      1 + (2 * r ^ 2) * (1 - r)⁻¹ := by
    calc
      _ = 1 + ∑' k : ℕ, mrtCorrectionWeight f (p ^ (k + 2)) := by
        simpa [sum_range_succ, mrtCorrectionWeight_prime_pow f hp,
          mrtCorrectionLocal_one f h1] using (hsum.sum_add_tsum_nat_add 2).symm
      _ ≤ _ := add_le_add le_rfl ht
  have hinv : (1 - r)⁻¹ ≤ (1 - rho)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hrho) (sub_le_sub_left hrle 1)
  have hsq : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    norm_num
  calc
    _ ≤ 1 + (2 * r ^ 2) * (1 - r)⁻¹ := hs
    _ ≤ 1 + (2 * r ^ 2) * (1 - rho)⁻¹ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 2 * r ^ 2 by positivity))
    _ = 1 + mrtCorrectionEulerConstant * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hsq]
      unfold mrtCorrectionEulerConstant
      dsimp [rho]
      ring
    _ ≤ _ := by
      simpa only [add_comm] using (Real.add_one_le_exp
        (mrtCorrectionEulerConstant * (p : ℝ) ^ (-(3 / 2 : ℝ))))

theorem mrt_correction_summable (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1) :
    Summable (mrtCorrectionWeight f) ∧
      (∑' n : ℕ, mrtCorrectionWeight f n) ≤ mrtCorrectionBound := by
  exact mrt_summable_of_local_euler_bound _ (mrtCorrectionWeight_zero f)
    (mrtCorrectionWeight_one f) (mrtCorrectionWeight_nonneg f)
    (mrtCorrectionWeight_mul f) (fun _ hp => mrt_correction_local_summable f hf hp)
    _ mrtCorrectionEulerConstant_nonneg
    (fun _ hp => mrt_correction_local_sum_bound f hf h1 hp)

theorem mrt_correction_tail_bound (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {W : ℕ} (hW : 0 < W) (S : Finset ℕ) (hS : ∀ n ∈ S, W ≤ n) :
    (∑ n ∈ S, ‖mrtCorrection f n‖ / (n : ℝ)) ≤
      mrtCorrectionBound * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hsum := mrt_correction_summable f hf h1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  calc
    _ ≤ ∑ n ∈ S, mrtCorrectionWeight f n * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hn0 : 0 < n := hW.trans_le (hS n hn)
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
      have hid : ‖mrtCorrection f n‖ / (n : ℝ) =
          mrtCorrectionWeight f n * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold mrtCorrectionWeight
        rw [mrtArithmetic_apply_pos _ hn0, mul_assoc, ← Real.rpow_add hnr]
        norm_num
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hid]
      apply mul_le_mul_of_nonneg_left _ (mrtCorrectionWeight_nonneg f n)
      exact Real.rpow_le_rpow_of_nonpos hWr (by exact_mod_cast hS n hn) (by norm_num)
    _ = (∑ n ∈ S, mrtCorrectionWeight f n) * (W : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hsum.1.sum_le_tsum S (fun n _ => mrtCorrectionWeight_nonneg f n)).trans hsum.2)
      (Real.rpow_nonneg hWr.le _)

end TwoPointCorrelations

end OAI
end U20_9

section U20_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimePowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

lemma halaszPrimePowerWeight_nonneg (n : ℕ) : 0 ≤ halaszPrimePowerWeight n := by
  unfold halaszPrimePowerWeight
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma halaszPrimePowerWeight_summable :
    Summable (fun n : ℕ => halaszPrimePowerWeight n / (n : ℝ)) := by
  have hh := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (0 : ZMod 1)
  convert hh using 1
  funext n
  simp only [halaszPrimePowerWeight, ArithmeticFunction.vonMangoldt.residueClass]
  have he : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [he]

noncomputable def halaszPrimePowerConstant : ℝ :=
  ∑' n : ℕ, halaszPrimePowerWeight n / (n : ℝ)

lemma halaszPrimePowerConstant_nonneg : 0 ≤ halaszPrimePowerConstant :=
  tsum_nonneg (fun n => div_nonneg (halaszPrimePowerWeight_nonneg n) (Nat.cast_nonneg _))

lemma halasz_bounded_prefix_norm (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, f n‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) :=
      sum_le_sum (fun n hn => hf n (mem_Icc.mp hn).1)
    _ = _ := by simp

theorem halasz_prime_power_error (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    ‖∑ d ∈ Icc 1 N, (halaszPrimePowerWeight d : ℂ) * f d *
      (∑ m ∈ Icc 1 (N / d), f m)‖ ≤ (N : ℝ) * halaszPrimePowerConstant := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) * (halaszPrimePowerWeight d / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdpos := (mem_Icc.mp hd).1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hw := halaszPrimePowerWeight_nonneg d
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        apply (le_div_iff₀ hdr).mpr
        exact_mod_cast Nat.div_mul_le_self N d
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      calc
        _ ≤ halaszPrimePowerWeight d * 1 * ((N / d : ℕ) : ℝ) := by
          gcongr
          · exact hf d hdpos
          · exact halasz_bounded_prefix_norm f hf (N / d)
        _ ≤ halaszPrimePowerWeight d * ((N : ℝ) / (d : ℝ)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hw
        _ = _ := by ring
    _ = (N : ℝ) * ∑ d ∈ Icc 1 N, halaszPrimePowerWeight d / (d : ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact halaszPrimePowerWeight_summable.sum_le_tsum _
        (fun d _ => div_nonneg (halaszPrimePowerWeight_nonneg d) (Nat.cast_nonneg _))

end TwoPointCorrelations

end OAI
end U20_10

section U20_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszUnitCorrectionLocal (F : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else F (p ^ k) - F (p ^ (k - 1))

noncomputable def halaszUnitCorrection (F : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (halaszUnitCorrectionLocal F)

@[simp] lemma halaszUnitCorrectionLocal_zero (F : ℕ → ℂ) (p : ℕ) :
    halaszUnitCorrectionLocal F p 0 = 1 := by simp [halaszUnitCorrectionLocal]

lemma halaszUnitCorrectionLocal_succ (F : ℕ → ℂ) (p k : ℕ) :
    halaszUnitCorrectionLocal F p (k + 1) = F (p ^ (k + 1)) - F (p ^ k) := by
  simp [halaszUnitCorrectionLocal]

lemma halasz_unit_correction_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    halaszUnitCorrection F (p ^ k) = halaszUnitCorrectionLocal F p k :=
  fromPrimePowers_prime_pow _ (halaszUnitCorrectionLocal_zero F) hp k

lemma halasz_unit_correction_prime (F : ℕ → ℂ) (hF : F 1 = 1)
    {p : ℕ} (hp : p.Prime) : halaszUnitCorrection F p = F p - 1 := by
  simpa [halaszUnitCorrectionLocal, hF] using halasz_unit_correction_prime_pow F hp 1

lemma halasz_unit_correction_local_sum (F : ℕ → ℂ) (hF : F 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i) = F (p ^ k) := by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [sum_range_succ, ih, halaszUnitCorrectionLocal_succ]
    ring

lemma halasz_unit_correction_convolution (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) :
    mrtArithmetic (halaszUnitCorrection F) * mrtArithmetic (fun _ => 1) = mrtArithmetic F := by
  have hh : (mrtArithmetic (halaszUnitCorrection F)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  have hu : (mrtArithmetic (fun _ => (1 : ℂ))).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fun _ _ _ _ _ => (one_mul (1 : ℂ)).symm) rfl
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hh.mul hu)
    _ (mrtArithmetic_isMultiplicative F hF hF1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos i), Nat.pow_div hik hp.pos,
        mrtArithmetic_apply_pos _ (pow_pos hp.pos (k - i)), mul_one,
        halasz_unit_correction_prime_pow F hp]
    _ = _ := by rw [halasz_unit_correction_local_sum F hF1,
      mrtArithmetic_apply_pos _ (pow_pos hp.pos k)]

lemma halasz_unit_correction_divisor_sum (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) {n : ℕ} (hn : 0 < n) :
    F n = ∑ d ∈ n.divisors, halaszUnitCorrection F d := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (halasz_unit_correction_convolution F hF hF1)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    mrtArithmetic_apply_pos _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [mrtArithmetic_apply_pos _ hd0, mrtArithmetic_apply_pos _ hquot, mul_one]

lemma halasz_unit_correction_local_bound (F : ℕ → ℂ) (hF : OneBounded F)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖halaszUnitCorrectionLocal F p k‖ ≤ 2 := by
  rw [halaszUnitCorrectionLocal, ite_eq_right hk.ne']
  exact (norm_sub_le _ _).trans (by
    linarith [hF (p ^ k) (pow_pos hp.pos k), hF (p ^ (k - 1)) (pow_pos hp.pos _)])

lemma halasz_unit_correction_prefix (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, F n) =
      ∑ d ∈ Icc 1 N, (N / d : ℕ) * halaszUnitCorrection F d := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, halaszUnitCorrection F p.1 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => halaszUnitCorrection F a)]
      exact halasz_unit_correction_divisor_sum F hF hF1 (mem_Icc.mp hn).1
    _ = ∑ p ∈ halaszHyperbola N, halaszUnitCorrection F p.1 :=
      halasz_sum_divisorsAntidiagonal (fun a _ => halaszUnitCorrection F a) N
    _ = _ := by
      rw [halasz_hyperbola_rows (fun a _ => halaszUnitCorrection F a) N]
      apply sum_congr rfl
      intro d _
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end TwoPointCorrelations

end OAI
end U20_11

section U20_12
namespace OAI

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

end OAI
end U20_12

section U20_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_square_sum_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨by have := hP p hp; omega,
      Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc
    _ ≤ ∑ p ∈ Ioo 1 (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (P.sup id + 1)
      norm_num at hh
      exact hh

lemma one_sub_product_le_exp {ι : Type*} [Fintype ι] (ν : ι → ℝ)
    (hν : ∀ i, ν i ≤ 1) :
    (∏ i, (1 - ν i)) ≤ Real.exp (-(∑ i, ν i)) := by
  calc
    _ ≤ ∏ i, Real.exp (-ν i) := by
      apply prod_le_prod₀
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh := Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i, -ν i) := (Real.exp_sum univ _).symm
    _ = _ := by rw [sum_neg_distrib]

theorem fourForm_product_bound (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp 6 * Real.exp (-4 * ∑ p ∈ P, 1 / (p : ℝ)) := by
  have hν (p : P) : fourFormBadDensity (p : ℕ) ≤ 1 :=
    (uniformResidueCubeLaw (p : ℕ)).probability_le_one fourFormBad
  have hlower : 4 * (∑ p ∈ P, 1 / (p : ℝ)) - 6 ≤
      ∑ p : P, fourFormBadDensity (p : ℕ) := by
    have hs := sum_le_sum (fun (p : P) (_ : p ∈ (univ : Finset P)) =>
      (fourFormBadDensity_bounds (p : ℕ)).1)
    have he₁ : (∑ p : P, 4 / (p : ℝ)) = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 4 / (p : ℝ))]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    have he₂ : (∑ p : P, 6 / (p : ℝ) ^ 2) = 6 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 6 / (p : ℝ) ^ 2)]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    rw [sum_sub_distrib, he₁, he₂] at hs
    have hsq := reciprocal_square_sum_le_one P hP
    linarith
  calc
    _ ≤ Real.exp (-(∑ p : P, fourFormBadDensity (p : ℕ))) :=
      one_sub_product_le_exp _ hν
    _ ≤ Real.exp (6 - 4 * ∑ p ∈ P, 1 / (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring

theorem oneForm_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := one_sub_product_le_exp (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh

theorem oneForm_product_scale (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp C * L ^ (-99 / 100 : ℝ) := by
  apply (oneForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp (C - (99 / 100 : ℝ) * Real.log L) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hL, ← Real.exp_add]; congr 1; ring

theorem fourForm_product_scale (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p : P, (1 - fourFormBadDensity (p : ℕ))) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) := by
  apply (fourForm_product_bound P hP).trans
  calc
    _ ≤ Real.exp 6 * Real.exp (4 * C - (99 / 25 : ℝ) * Real.log L) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations

end OAI
end U20_13

section U20_14
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def uniformFiniteLaw (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

lemma uniformFiniteLaw_average {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformFiniteLaw α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, uniformFiniteLaw, ← mul_sum, uniformAverage]
  ring

lemma intervalResidueLaw_average_uniform {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (intervalResidueLaw A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [intervalResidueLaw_average]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm

lemma uniformCube_average_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (f : (ZMod D × ZMod D × ZMod D) → ℝ) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).average
      (fun j => f (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).average f := by
  let μ₁ := intervalResidueLaw A.1 N (NeZero.pos N)
  let μ₂ := intervalResidueLaw A.2.1 N (NeZero.pos N)
  let μ₃ := intervalResidueLaw A.2.2 N (NeZero.pos N)
  have h₃ (i j : Fin N) :
      uniformAverage (fun k : Fin N => f (A.1 + (i.val : ZMod D),
        A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D))) =
      μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z)) :=
    (intervalResidueLaw_average_uniform A.2.2 N (NeZero.pos N)
      (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))).symm
  have h₂ (i : Fin N) :
      uniformAverage (fun j : Fin N =>
        μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))) =
      μ₂.average (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z))) :=
    (intervalResidueLaw_average_uniform A.2.1 N (NeZero.pos N)
      (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z)))).symm
  have hprod (i : Fin N) := uniformAverage_prod
    (fun (j k : Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D)))
  rw [uniformFiniteLaw_average, uniformAverage_prod
    (fun (i : Fin N) (jk : Fin N × Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (jk.1.val : ZMod D), A.2.2 + (jk.2.val : ZMod D)))]
  simp_rw [hprod, h₃, h₂]
  change _ = (μ₁.product (μ₂.product μ₃)).average f
  rw [FiniteLaw.average_product]
  simp_rw [FiniteLaw.average_product]
  exact (intervalResidueLaw_average_uniform A.1 N (NeZero.pos N)
    (fun x => μ₂.average (fun y => μ₃.average (fun z => f (x, y, z))))).symm

lemma uniformCube_probability_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
      (fun j => E (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).probability E :=
  uniformCube_average_residues A (fun z => if E z then 1 else 0)

theorem sieveCRT_cube_sample_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i))
    (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    |(uniformFiniteLaw (Fin N × Fin N × Fin N)).probability
        (fun j => ∀ i, E i (sieveCubeCRT s hcop
          (A.1 + (j.1.val : ZMod (∏ i, s i)),
            A.2.1 + (j.2.1.val : ZMod (∏ i, s i)),
            A.2.2 + (j.2.2.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformResidueCubeLaw (s i)).probability (E i)| ≤
      3 * (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [uniformCube_probability_residues A (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)),
    ← sieveCRT_cube_probability s hcop E]
  exact residueCube_probability_discrepancy A N (NeZero.pos N) _

lemma uniformInterval_probability_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (intervalResidueLaw A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [uniformFiniteLaw_average, intervalResidueLaw_average_uniform]

lemma interval_probability_discrepancy {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(intervalResidueLaw A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := finite_observable_difference (intervalResidueLaw A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := intervalResidueLaw_totalVariation A N hN
  change |(intervalResidueLaw A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * finiteTotalVariation (intervalResidueLaw A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring

theorem sieveCRT_one_sample_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(uniformFiniteLaw (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [uniformInterval_probability_residues A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← sieveCRT_one_probability s hcop E]
  exact interval_probability_discrepancy A N (NeZero.pos N) _

lemma sieveCubeCRT_natCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (a b c : ℕ) (i : ι) :
    sieveCubeCRT s hcop (a, b, c) i =
      ((a : ZMod (s i)), (b : ZMod (s i)), (c : ZMod (s i))) := by
  simp [sieveCubeCRT, ZMod.prodEquivPi_apply,
    ZMod.cast_natCast (dvd_prod_of_mem s (mem_univ i))]

end TwoPointCorrelations

end OAI
end U20_14

section U20_15
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def smoothReciprocalProduct (P : Finset ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹

noncomputable def natNegativePower (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

lemma smoothReciprocalProduct_hasSum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (s : ℝ) (hs : 0 < s) :
    HasSum (fun a : Nat.factoredNumbers P => (a.val : ℝ) ^ (-s))
      (smoothReciprocalProduct P s) := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := natNegativePower s) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-s)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)) P
  have he : P.filter Nat.Prime = P := filter_eq_self.mpr hP
  simpa [natNegativePower, smoothReciprocalProduct, he] using h.2

lemma smoothReciprocalProduct_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (s : ℝ) (hs : 0 < s) :
    0 ≤ smoothReciprocalProduct P s := by
  apply (smoothReciprocalProduct_hasSum P hP s hs).nonneg
  intro a
  exact Real.rpow_nonneg (Nat.cast_nonneg a.val) _

lemma smooth_reciprocal_sum_le (P A : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (s : ℝ) (hs : 0 < s)
    (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers P) :
    (∑ a ∈ A, (a : ℝ) ^ (-s)) ≤ smoothReciprocalProduct P s := by
  let e : A → Nat.factoredNumbers P := fun a => ⟨a.val, hA a.val a.property⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : Nat.factoredNumbers P => x.val) hab
  have hb := sum_le_hasSum (univ.image e)
    (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a.val) (-s))
    (smoothReciprocalProduct_hasSum P hP s hs)
  rw [sum_image (fun a _ b _ hab => he hab)] at hb
  rw [← sum_coe_sort A (fun a : ℕ => (a : ℝ) ^ (-s))]
  simpa only [e] using hb

lemma smooth_divisor_reciprocal_sum_le (q n : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ a ∈ n.divisors.filter (fun a => a.primeFactors ⊆ q.primeFactors),
      (a : ℝ) ^ (-s)) ≤ smoothReciprocalProduct q.primeFactors s := by
  apply smooth_reciprocal_sum_le _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) s hs
  intro a ha
  obtain ⟨ha, has⟩ := mem_filter.mp ha
  exact Nat.mem_factoredNumbers_of_primeFactors_subset
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2)).ne' has

end TwoPointCorrelations

end OAI
end U20_15

section U20_16
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def halaszRepresentationCount {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) : ℕ := by
  classical
  exact (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=w)).card

noncomputable def halaszRepresentationSum {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x, halaszVinogradovCharacter (f x) α

noncomputable def halaszRepresentationWeight {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  halaszRepresentationSum f α * conj (halaszRepresentationSum f α) *
    halaszVinogradovCharacter (-w) α

theorem halasz_representation_integral {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    (∫ α, halaszRepresentationWeight f w α ∂halaszVinogradovHaar k) =
      (halaszRepresentationCount f w:ℂ) := by
  classical
  have hi (x y : ι) : Integrable (fun α =>
      (halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (f y) α)) *
        halaszVinogradovCharacter (-w) α) (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  unfold halaszRepresentationWeight halaszRepresentationSum
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),← halasz_vinogradov_character_neg,
    ← halasz_vinogradov_character_add,halasz_vinogradov_character_integral,
    ← sub_eq_add_neg,sub_eq_zero]
  rw [← Fintype.sum_prod_type']
  simp only [sum_boole,halaszRepresentationCount]

lemma halasz_representation_weight_norm {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    ‖halaszRepresentationWeight f w α‖ = ‖halaszRepresentationSum f α‖^2 := by
  simp only [halaszRepresentationWeight,norm_mul,Complex.norm_conj,
    halasz_vinogradov_character_norm,mul_one,pow_two]

lemma halasz_representation_energy {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖halaszRepresentationSum f α‖^2 ∂halaszVinogradovHaar k) =
      (halaszRepresentationCount f 0:ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hc := halasz_representation_integral f 0
  convert hc using 1
  · apply integral_congr_ae
    filter_upwards [] with α
    simp [halaszRepresentationWeight,halaszVinogradovCharacter,Complex.mul_conj']

theorem halasz_zero_representation_dominates {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    halaszRepresentationCount f w ≤ halaszRepresentationCount f 0 := by
  have h := norm_integral_le_integral_norm (halaszRepresentationWeight f w)
    (μ := halaszVinogradovHaar k)
  rw [halasz_representation_integral] at h
  simp_rw [halasz_representation_weight_norm] at h
  rw [halasz_representation_energy,Complex.norm_natCast] at h
  exact_mod_cast h

end TwoPointCorrelations

end OAI
end U20_16

section U20_17
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_residue_fiber_card {n m a : ℕ} (hn : 0<n) (F : Finset ℕ)
    (hbound : ∀ x∈F, x<n*m) (hmod : ∀ x∈F, x % n=a) : F.card≤m := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => x/n) (F:Set ℕ) := by
    intro x hx y hy he
    change x/n=y/n at he
    calc
      x = x % n+n*(x/n) := (Nat.mod_add_div x n).symm
      _ = y % n+n*(y/n) := by rw [hmod x hx,hmod y hy,he]
      _ = y := Nat.mod_add_div y n
  have hsub : F.image (fun x => x/n) ⊆ range m := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (by simpa only [Nat.mul_comm] using hbound x hx))
  calc
    F.card = (F.image (fun x => x/n)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range m).card := card_le_card hsub
    _ = m := card_range m

lemma halasz_prime_power_residue_card {p r j a : ℕ} [Fact p.Prime] (hj : j≤r+1)
    (F : Finset (ZMod (p^(r+1))))
    (hmod : ∀ z∈F, z.val % (p^j)=a) : F.card≤p^(r+1-j) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsize : p^j*p^(r+1-j)=p^(r+1) := by rw [← pow_add,Nat.add_sub_of_le hj]
  have hb : ∀ z∈F.image ZMod.val, z<p^j*p^(r+1-j) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    rw [hsize]
    exact ZMod.val_lt w
  have hm : ∀ z∈F.image ZMod.val, z % (p^j)=a := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact hmod w hw
  calc
    F.card = (F.image ZMod.val).card :=
      (card_image_of_injective F (ZMod.val_injective (p^(r+1)))).symm
    _ ≤ p^(r+1-j) := halasz_residue_fiber_card (pow_pos hp.pos _) _ hb hm

end TwoPointCorrelations

end OAI
end U20_17

section U20_18
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_eq_Icc (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm

theorem divisibility_positivePrefix (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => natDivisibilityIndicator u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [positivePrefix_eq_Icc, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [natDivisibilityIndicator, hn, ite_true, ite_false,
        one_mul, zero_mul]
    _ = ∑ z ∈ Icc 1 (X / u), F (u * z) := by
      symm
      apply sum_bij (fun z _ => u * z)
      · intro z hz
        obtain ⟨hz₁, hzX⟩ := mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁, ?_⟩, dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        refine ⟨n / u, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _ := (positivePrefix_eq_Icc (fun z => F (u * z)) (X / u)).symm

end TwoPointCorrelations

end OAI
end U20_18

section U20_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

def finitePrimeDivisorCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0

lemma finitePrimeDivisorCount_mul (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (m n : ℕ) (hcop : m.Coprime n) :
    finitePrimeDivisorCount P (m * n) =
      finitePrimeDivisorCount P m + finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime := hP p hp
  have hboth : ¬(p ∣ m ∧ p ∣ n) := by
    rintro ⟨hm, hn⟩
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop hm hn)
  simp only [hprime.dvd_mul]
  by_cases hm : p ∣ m <;> by_cases hn : p ∣ n <;> simp_all

lemma finitePrimeDivisorCount_prime_outside (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) {p : ℕ} (hp : Nat.Prime p) (hout : p ∉ P) :
    finitePrimeDivisorCount P p = 0 := by
  apply sum_eq_zero
  intro q hq
  have hnot : ¬q ∣ p := by
    intro hdiv
    have heq : p = q := (hp.dvd_iff_eq (hP q hq).ne_one).mp hdiv
    exact hout (heq.symm ▸ hq)
  exact ite_eq_right hnot

noncomputable def finitePrimePhase (P : Finset ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  additiveCharacter t (finitePrimeDivisorCount P n)

lemma norm_finitePrimePhase (P : Finset ℕ) (t : ℝ) (n : ℕ) :
    ‖finitePrimePhase P t n‖ = 1 := norm_additiveCharacter _ _

lemma finitePrimePhase_mul (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (t : ℝ) (m n : ℕ) (hcop : m.Coprime n) :
    finitePrimePhase P t (m * n) = finitePrimePhase P t m * finitePrimePhase P t n := by
  unfold finitePrimePhase
  rw [finitePrimeDivisorCount_mul P hP m n hcop, additiveCharacter_nat_add]

noncomputable def twistByPrimePhase (f : ℕ → ℂ) (P : Finset ℕ) (t : ℝ)
    (n : ℕ) : ℂ := f n * finitePrimePhase P t n

lemma Multiplicative.twistByPrimePhase {f : ℕ → ℂ} (hf : Multiplicative f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (t : ℝ) :
    Multiplicative (TwoPointCorrelations.twistByPrimePhase f P t) := by
  intro m n hm hn hcop
  unfold TwoPointCorrelations.twistByPrimePhase
  rw [hf m n hm hn hcop, finitePrimePhase_mul P hP t m n hcop]
  ring

lemma OneBounded.twistByPrimePhase {f : ℕ → ℂ} (hf : OneBounded f)
    (P : Finset ℕ) (t : ℝ) : OneBounded (TwoPointCorrelations.twistByPrimePhase f P t) := by
  intro n hn
  simpa only [TwoPointCorrelations.twistByPrimePhase, norm_mul,
    norm_finitePrimePhase, mul_one] using hf n hn

lemma twistByPrimePhase_prime_outside (f : ℕ → ℂ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (t : ℝ) {p : ℕ}
    (hp : Nat.Prime p) (hout : p ∉ P) :
    twistByPrimePhase f P t p = f p := by
  simp [twistByPrimePhase, finitePrimePhase,
    finitePrimeDivisorCount_prime_outside P hP hp hout, additiveCharacter]

end TwoPointCorrelations

end OAI
end U20_19

section U20_20
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def forwardWindowPolynomial (f : ℕ → ℂ) (D v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 D) (fun m => (m : ℤ)) (fun m => f (v + m))

noncomputable def backwardWindowPolynomial (g : ℕ → ℂ) (Q v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 Q) (fun a => -(a : ℤ)) (fun a => g (v + a))

theorem rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (D h v : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughFourierPolynomial Z h θ * forwardWindowPolynomial f D v θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) v θ ∂AddCircle.haarAddCircle) =
      ∑ z ∈ Z, (z : ℂ)⁻¹ * ∑ m ∈ Icc 1 D, f (v + m) * g (v + m + h * z) := by
  unfold roughFourierPolynomial forwardWindowPolynomial backwardWindowPolynomial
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

theorem summed_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ)
    (D h Y : ℕ) (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z h θ * forwardWindowPolynomial f D (v + 1) θ *
      backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
        ∂AddCircle.haarAddCircle) =
      ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
  simp_rw [rough_shift_convolution f g Z D h _ hZ, mul_sum]
  calc
    _ = ∑ v ∈ range Y, ∑ m ∈ Icc 1 D, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = _ := sum_comm

end TwoPointCorrelations

end OAI
end U20_20

section U20_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma major_arc_abel_bound (a w : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ 1)
    (hstep : ∀ n, ‖w (n + 1) - w n‖ ≤ L) :
    ‖∑ n ∈ range N, a n * w n‖ ≤ ‖∑ n ∈ range N, a n‖ +
      L * ∑ n ∈ range (N - 1), ‖∑ j ∈ range (n + 1), a j‖ := by
  have he := sum_range_by_parts' a w N
  simp only [smul_eq_mul] at he
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw _)
  · calc
      _ ≤ ∑ n ∈ range (N - 1),
          ‖(∑ j ∈ range (n + 1), a j) * (w (n + 1) - w n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range (N - 1), L * ‖∑ j ∈ range (n + 1), a j‖ := by
        apply sum_le_sum
        intro n _
        rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hstep n) (norm_nonneg _)
      _ = _ := (mul_sum _ _ _).symm

lemma major_arc_character_step (β : ℝ) (n : ℕ) :
    ‖additiveCharacter β (n + 1) - additiveCharacter β n‖ ≤
      2 * Real.pi * |β| := by
  have he : additiveCharacter β (n + 1) - additiveCharacter β n =
      additiveCharacter β n * (additiveCharacter β 1 - 1) := by
    rw [additiveCharacter_nat_add]
    ring
  rw [he, norm_mul, norm_additiveCharacter, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
  have harg : additiveCharacter β 1 = Complex.exp (Complex.I * (2 * Real.pi * β : ℝ)) := by
    unfold additiveCharacter
    congr 1
    push_cast
    ring
  rw [harg]
  convert h using 1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

lemma major_arc_frequency_perturbation (a : ℕ → ℂ) (H v : ℕ) (α β : ℝ) :
    ‖shortExponentialSum a H (α + β) v‖ ≤
      ‖shortExponentialSum a H α v‖ + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), ‖shortExponentialSum a (h + 1) α v‖ := by
  have hb := major_arc_abel_bound
    (fun n => a (v + n + 1) * additiveCharacter α (v + n + 1))
    (fun n => additiveCharacter β (v + n + 1)) H (2 * Real.pi * |β|)
    (fun n => (norm_additiveCharacter β _).le)
    (fun n => by
      simpa only [Nat.add_assoc] using major_arc_character_step β (v + n + 1))
  simp only [shortExponentialSum_at_nat, sum_Icc_shift]
  convert hb using 1
  apply congrArg norm
  apply sum_congr rfl
  intro n _
  rw [additiveCharacter_add]
  ring

theorem major_arc_integral_perturbation (a : ℕ → ℂ) (X H : ℕ) (α β : ℝ) :
    shortExponentialIntegral a X H (α + β) ≤
      shortExponentialIntegral a X H α + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), shortExponentialIntegral a X (h + 1) α := by
  simp only [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X, (‖shortExponentialSum a H α v‖ + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), ‖shortExponentialSum a (h + 1) α v‖) :=
      sum_le_sum (fun v _ => major_arc_frequency_perturbation a H v α β)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_comm]

lemma major_arc_integral_perturbation_uniform (a : ℕ → ℂ) (X H : ℕ)
    (hH : 0 < H) (α β K : ℝ) (hK : 0 ≤ K)
    (hprefix : ∀ h : ℕ, 1 ≤ h → h ≤ H → shortExponentialIntegral a X h α ≤ K) :
    shortExponentialIntegral a X H (α + β) ≤
      (1 + 2 * Real.pi * |β| * H) * K := by
  apply (major_arc_integral_perturbation a X H α β).trans
  have hs : (∑ h ∈ range (H - 1), shortExponentialIntegral a X (h + 1) α) ≤
      (H : ℝ) * K := by
    calc
      _ ≤ ∑ _h ∈ range (H - 1), K := by
        apply sum_le_sum
        intro h hh
        exact hprefix (h + 1) (by omega) (by have := mem_range.mp hh; omega)
      _ = ((H - 1 : ℕ) : ℝ) * K := by simp
      _ ≤ (H : ℝ) * K := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le H 1) hK
  calc
    _ ≤ K + 2 * Real.pi * |β| * ((H : ℝ) * K) := add_le_add (hprefix H hH le_rfl) (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U20_21
