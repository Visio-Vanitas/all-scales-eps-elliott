import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P007
import Conjectures.Erdos.EpsMrtShortExponential.P008
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P029
import Conjectures.Erdos.EpsMrtShortExponential.P030

section U31_0
namespace OAI

namespace J970
open scoped Erdos970

namespace ErdosPrimeInputs.StrongChebyshev

open Filter Asymptotics
open scoped Topology

noncomputable def errorScale (c x : ℝ) : ℝ :=
  x * Real.exp (-c * Real.sqrt (Real.log x))

theorem errorScale_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ errorScale c x := by
  exact mul_nonneg hx (Real.exp_pos _).le

theorem psi_eq_original {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x = Erdos970.ChebyshevPsi x := by
  rw [Chebyshev.psi_eq_sum_Icc, Erdos970.ChebyshevPsi, Nat.floor_add_one hx,
    Nat.range_succ_eq_Icc_zero]

theorem sqrt_le_errorScale {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt x ≤ errorScale c x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2 * c) ^ 2))] with x hx hlog
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hy0 := Real.sqrt_nonneg (Real.log x)
  have hy2 := Real.sq_sqrt hl0
  have hy : 2 * c ≤ Real.sqrt (Real.log x) := by nlinarith
  have hmul := mul_nonneg hy0 (sub_nonneg.mpr hy)
  have hlin : Real.log x * (1 / 2) ≤ Real.log x - c * Real.sqrt (Real.log x) := by
    nlinarith
  calc
    Real.sqrt x = Real.exp (Real.log x * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    _ ≤ Real.exp (Real.log x - c * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr hlin
    _ = errorScale c x := by
      rw [Real.exp_sub, Real.exp_log hx0, errorScale, neg_mul, Real.exp_neg]
      ring

theorem sqrt_isBigO_errorScale {c : ℝ} (hc : 0 < c) :
    Real.sqrt =O[atTop] errorScale c := by
  apply IsBigO.of_bound 1
  filter_upwards [sqrt_le_errorScale hc, eventually_ge_atTop (0 : ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
    abs_of_nonneg (errorScale_nonneg c hx), one_mul] using hb

theorem psi_strong : ∃ c : ℝ, 0 < c ∧
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] errorScale c := by
  obtain ⟨c, hc, h⟩ := Erdos970.Strong_PNT
  refine ⟨c, hc, h.congr' ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Pi.sub_apply, id_eq, psi_eq_original hx]
  · filter_upwards [] with x
    simp only [errorScale, Real.sqrt_eq_rpow]

theorem theta_strong : ∃ c : ℝ, 0 < c ∧
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] errorScale c := by
  obtain ⟨c, hc, hpsi⟩ := psi_strong
  have hdiff := Chebyshev.isBigO_psi_sub_theta_sqrt.trans (sqrt_isBigO_errorScale hc)
  refine ⟨c, hc, (hpsi.sub hdiff).congr_left ?_⟩
  intro x
  simp only [Pi.sub_apply]
  ring

end ErdosPrimeInputs.StrongChebyshev

namespace ErdosPrimeInputs.PrimeAbel

open Set Finset MeasureTheory
open scoped Topology

noncomputable def primeLogWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
noncomputable def reciprocalPrimes (a b : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (n : ℝ)⁻¹
noncomputable def invLogWeight (t : ℝ) : ℝ := 1 / (t * Real.log t)
noncomputable def errorKernel (t : ℝ) : ℝ := (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)

theorem prefix_primeLogWeight (x : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogWeight n = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem reciprocal_eq_weighted (a b : ℝ) :
    reciprocalPrimes a b = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, invLogWeight n * primeLogWeight n := by
  rw [reciprocalPrimes, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hnl : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt))
    simp only [primeLogWeight, hp, ite_true, invLogWeight]
    field_simp
  · simp [primeLogWeight, hp]

theorem hasDerivAt_invLogWeight {t : ℝ} (ht : 1 < t) :
    HasDerivAt invLogWeight (-errorKernel t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  convert! ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).inv (mul_ne_zero ht0 hl0) using 1
  · ext x
    simp [invLogWeight, one_div]
  · dsimp [errorKernel]
    field_simp

theorem deriv_invLogWeight {t : ℝ} (ht : 1 < t) : deriv invLogWeight t = -errorKernel t :=
  (hasDerivAt_invLogWeight ht).deriv

theorem invLogWeight_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn invLogWeight (Set.Icc a b) := by
  intro t ht
  exact (hasDerivAt_invLogWeight (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt

theorem deriv_invLogWeight_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv invLogWeight) (Set.Icc a b) := by
  have hc : ContinuousOn (fun t => -errorKernel t) (Set.Icc a b) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht1)
    have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    apply ContinuousAt.continuousWithinAt
    unfold errorKernel
    fun_prop (disch := simp [ht0, hl0])
  apply hc.congr
  intro t ht
  exact deriv_invLogWeight (lt_of_lt_of_le ha ht.1)

theorem abel_theta {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    reciprocalPrimes a b = invLogWeight b * Chebyshev.theta b - invLogWeight a * Chebyshev.theta a -
      ∫ t in Set.Ioc a b, deriv invLogWeight t * Chebyshev.theta t := by
  rw [reciprocal_eq_weighted]
  have h := sum_mul_eq_sub_sub_integral_mul primeLogWeight (le_of_lt (lt_trans zero_lt_one ha)) hab
    (fun t ht => (hasDerivAt_invLogWeight (lt_of_lt_of_le ha ht.1)).differentiableAt)
    (deriv_invLogWeight_continuousOn ha).integrableOn_Icc
  simpa only [prefix_primeLogWeight] using h

theorem error_identity {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    reciprocalPrimes a b - (∫ t in Set.Ioc a b, invLogWeight t) =
      invLogWeight b * (Chebyshev.theta b - b) - invLogWeight a * (Chebyshev.theta a - a) -
      ∫ t in Set.Ioc a b, deriv invLogWeight t * (Chebyshev.theta t - t) := by
  have hf : IntegrableOn invLogWeight (Set.Ioc a b) :=
    (invLogWeight_continuousOn ha).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfd : ContinuousOn (deriv invLogWeight) (Set.Icc a b) := deriv_invLogWeight_continuousOn ha
  have hlin : IntegrableOn (fun t => deriv invLogWeight t * t) (Set.Ioc a b) :=
    (hfd.mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htheta : IntegrableOn (fun t => deriv invLogWeight t * Chebyshev.theta t) (Set.Ioc a b) := by
    have h := integrableOn_mul_sum_Icc primeLogWeight (m := 0)
      (le_of_lt (lt_trans zero_lt_one ha)) hfd.integrableOn_Icc
    simp only [prefix_primeLogWeight] at h
    exact h.mono_set Set.Ioc_subset_Icc_self
  have hmain : (∫ t in Set.Ioc a b, deriv invLogWeight t * t) +
      (∫ t in Set.Ioc a b, invLogWeight t) = invLogWeight b * b - invLogWeight a * a := by
    rw [← integral_add hlin hf, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      rw [deriv_invLogWeight (lt_of_lt_of_le ha ht.1)]
      simpa only [one_mul, mul_one] using!
        ((hasDerivAt_invLogWeight (lt_of_lt_of_le ha ht.1)).mul (hasDerivAt_id t))
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hlin.add hf)
  have hrem : (∫ t in Set.Ioc a b, deriv invLogWeight t * (Chebyshev.theta t - t)) =
      (∫ t in Set.Ioc a b, deriv invLogWeight t * Chebyshev.theta t) -
      (∫ t in Set.Ioc a b, deriv invLogWeight t * t) := by
    simp_rw [mul_sub]
    exact integral_sub htheta hlin
  have hAbel := abel_theta ha hab
  linear_combination hAbel - hmain + hrem

theorem hasDerivAt_loglog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => Real.log (Real.log x)) (invLogWeight t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  convert! (Real.hasDerivAt_log hl0).comp t (Real.hasDerivAt_log ht0) using 1
  simp [invLogWeight, one_div, mul_inv_rev, mul_comm]

theorem integral_invLogWeight {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, invLogWeight t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_loglog (lt_of_lt_of_le ha ht.1)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((invLogWeight_continuousOn ha).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

end ErdosPrimeInputs.PrimeAbel

namespace ErdosPrimeInputs.PrimeEndpoints

open Finset
open PrimeAbel

noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)

noncomputable def intervalSum (leftClosed rightClosed : Bool) (a b : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Nat.primesLE ⌊b⌋₊,
    if intervalGuard leftClosed rightClosed a b (n : ℝ) then (n : ℝ)⁻¹ else 0

lemma reciprocal_eq_core {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    reciprocalPrimes a b = ∑ n ∈ Nat.primesLE ⌊b⌋₊, if a < (n : ℝ) then (n : ℝ)⁻¹ else 0 := by
  rw [reciprocalPrimes, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
  rw [Nat.floor_lt ha]
  tauto

lemma selection_difference_bound (p q : Prop) [Decidable p] [Decidable q] {w : ℝ} (hw : 0 ≤ w) :
    |(if p then w else 0) - (if q then w else 0)| ≤ w := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, abs_of_nonneg hw, hw]

lemma fiber_sum_le (s : Finset ℕ) (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ n ∈ s, if (n : ℝ) = x then w else 0) ≤ w := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc : (s.filter (fun n : ℕ => (n : ℝ) = x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro n hn m hm
    have h := (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
    exact_mod_cast h
  have hr : ((s.filter (fun n : ℕ => (n : ℝ) = x)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hw

theorem endpoint_difference {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (lc rc : Bool) : |intervalSum lc rc a b - reciprocalPrimes a b| ≤ 2 / a := by
  classical
  have hw : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  rw [intervalSum, reciprocal_eq_core ha.le hab, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Nat.primesLE ⌊b⌋₊,
        |(if intervalGuard lc rc a b (n : ℝ) then (n : ℝ)⁻¹ else 0) -
          (if a < (n : ℝ) then (n : ℝ)⁻¹ else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Nat.primesLE ⌊b⌋₊,
        ((if (n : ℝ) = a then a⁻¹ else 0) + (if (n : ℝ) = b then a⁻¹ else 0)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hp : n.Prime := (Nat.mem_primesLE.mp hn).2
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp.pos
      have hnw : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
      have hnb : (n : ℝ) ≤ b := (Nat.le_floor_iff (le_trans ha.le hab)).mp (Nat.mem_primesLE.mp hn).1
      by_cases hna : (n : ℝ) = a
      · have hd := selection_difference_bound (intervalGuard lc rc a b (n : ℝ)) (a < (n : ℝ)) hnw
        calc
          _ ≤ (n : ℝ)⁻¹ := hd
          _ ≤ _ := by rw [hna]; split_ifs <;> simp_all
      · by_cases hneqb : (n : ℝ) = b
        · calc
            _ ≤ (n : ℝ)⁻¹ := selection_difference_bound _ _ hnw
            _ ≤ a⁻¹ := by rw [hneqb]; exact inv_anti₀ ha hab
            _ = _ := by rw [ite_eq_right hna, ite_eq_left hneqb, zero_add]
        · have hguard : intervalGuard lc rc a b (n : ℝ) ↔ a < (n : ℝ) := by
            have hne : a ≠ (n : ℝ) := Ne.symm hna
            cases lc <;> cases rc <;> simp_all [intervalGuard, le_iff_lt_or_eq]
          simp [hguard, hna, hneqb]
    _ ≤ a⁻¹ + a⁻¹ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (fiber_sum_le _ _ hw) (fiber_sum_le _ _ hw)
    _ = 2 / a := by ring

end ErdosPrimeInputs.PrimeEndpoints

namespace ErdosPrimeInputs.PrimeErrorDecay

open Set MeasureTheory Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel

noncomputable def decay (c t : ℝ) : ℝ := Real.exp (-c * Real.sqrt (Real.log t))
noncomputable def tailKernel (c t : ℝ) : ℝ := decay c t / (t * Real.sqrt (Real.log t))

lemma decay_pos (c t : ℝ) : 0 < decay c t := Real.exp_pos _

lemma decay_antitone {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    decay c b ≤ decay c a := by
  apply Real.exp_le_exp.mpr
  have h := Real.sqrt_le_sqrt (Real.log_le_log ha hab)
  nlinarith

lemma hasDerivAt_decay {c t : ℝ} (ht : 1 < t) :
    HasDerivAt (decay c) (-(c / 2) * tailKernel c t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hs0 : Real.sqrt (Real.log t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.log_pos ht))
  have h := (((Real.hasDerivAt_sqrt hl0).comp t (Real.hasDerivAt_log ht0)).const_mul (-c)).exp
  convert! h using 1
  dsimp [tailKernel, decay]
  field_simp

lemma tailKernel_continuousOn {c a b : ℝ} (ha : 1 < a) :
    ContinuousOn (tailKernel c) (Set.Icc a b) := by
  intro t ht
  have ht1 := lt_of_lt_of_le ha ht.1
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht1)
  have hs0 : Real.sqrt (Real.log t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.log_pos ht1))
  apply ContinuousAt.continuousWithinAt
  unfold tailKernel decay
  fun_prop (disch := simp [ht0, hs0])

lemma hasDerivAt_tailPrimitive {c t : ℝ} (hc : 0 < c) (ht : 1 < t) :
    HasDerivAt (fun t => -(2 / c) * decay c t) (tailKernel c t) t := by
  convert! (hasDerivAt_decay ht).const_mul (-(2 / c)) using 1
  field_simp

lemma tailIntegral {c a b : ℝ} (hc : 0 < c) (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, tailKernel c t) = (2 / c) * (decay c a - decay c b) := by
  have h : (∫ t in a..b, tailKernel c t) = -(2 / c) * decay c b - (-(2 / c) * decay c a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_tailPrimitive hc (lt_of_lt_of_le ha ht.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((tailKernel_continuousOn ha).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hab] at h
  rw [h]
  ring

lemma tailIntegral_le {c a b : ℝ} (hc : 0 < c) (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, tailKernel c t) ≤ (2 / c) * decay c a := by
  rw [tailIntegral hc ha hab]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (decay_pos c b).le) (by positivity)

lemma kernel_comparison {t : ℝ} (ht : 1 < t) (hl : 1 ≤ Real.log t) :
    errorKernel t * t ≤ 2 / (t * Real.sqrt (Real.log t)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hl0 : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hl
  have hs0 : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hl0
  have hsle : Real.sqrt (Real.log t) ≤ Real.log t := by
    have hs2 := Real.sq_sqrt hl0.le
    have hs := Real.sqrt_nonneg (Real.log t)
    nlinarith
  calc
    errorKernel t * t = (Real.log t + 1) / (t * Real.log t ^ 2) := by
      unfold errorKernel
      field_simp
    _ ≤ (2 * Real.log t) / (t * Real.log t ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / (t * Real.log t) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos ht0 hs0)
      (mul_le_mul_of_nonneg_left hsle ht0.le)

lemma endpoint_error_bound {c C t : ℝ} (hC : 0 ≤ C) (ht : 1 < t) (hl : 1 ≤ Real.log t)
    (hθ : |Chebyshev.theta t - t| ≤ C * errorScale c t) :
    |invLogWeight t * (Chebyshev.theta t - t)| ≤ C * decay c t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hl0 : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hl
  rw [abs_mul, abs_of_nonneg (show 0 ≤ invLogWeight t by unfold invLogWeight; positivity)]
  calc
    _ ≤ invLogWeight t * (C * errorScale c t) :=
      mul_le_mul_of_nonneg_left hθ (by unfold invLogWeight; positivity)
    _ = C * decay c t / Real.log t := by unfold invLogWeight errorScale decay; field_simp
    _ ≤ C * decay c t := div_le_self (mul_nonneg hC (decay_pos c t).le) hl

lemma integral_error_bound {c C a b : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 1 < a) (hla : 1 ≤ Real.log a) (hab : a ≤ b)
    (hθ : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ C * errorScale c t) :
    |∫ t in Set.Ioc a b, deriv invLogWeight t * (Chebyshev.theta t - t)| ≤
      (4 * C / c) * decay c a := by
  have hi : IntegrableOn (fun t => (2 * C) * tailKernel c t) (Set.Ioc a b) :=
    ((tailKernel_continuousOn ha).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hb : ∀ t ∈ Set.Ioc a b,
      ‖deriv invLogWeight t * (Chebyshev.theta t - t)‖ ≤ (2 * C) * tailKernel c t := by
    intro t ht
    have ht1 : 1 < t := lt_trans ha ht.1
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hlt : 1 ≤ Real.log t := le_trans hla (Real.log_le_log (lt_trans zero_lt_one ha) ht.1.le)
    have hk0 : 0 ≤ errorKernel t := by unfold errorKernel; positivity
    rw [deriv_invLogWeight ht1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hk0]
    calc
      _ ≤ errorKernel t * (C * errorScale c t) := mul_le_mul_of_nonneg_left (hθ t ⟨ht.1.le, ht.2⟩) hk0
      _ = (errorKernel t * t) * (C * decay c t) := by unfold errorScale decay; ring
      _ ≤ (2 / (t * Real.sqrt (Real.log t))) * (C * decay c t) :=
        mul_le_mul_of_nonneg_right (kernel_comparison ht1 hlt) (mul_nonneg hC (decay_pos c t).le)
      _ = _ := by unfold tailKernel; ring
  have hint := norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem measurableSet_Ioc hb)
  rw [integral_const_mul] at hint
  calc
    _ ≤ (2 * C) * ∫ t in Set.Ioc a b, tailKernel c t := hint
    _ ≤ (2 * C) * ((2 / c) * decay c a) :=
      mul_le_mul_of_nonneg_left (tailIntegral_le hc ha hab) (by positivity)
    _ = _ := by ring

theorem uniform_prime_interval_error : ∃ c C a₀ : ℝ, 0 < c ∧ 0 < C ∧
    1 < a₀ ∧ 1 ≤ Real.log a₀ ∧
    ∀ a b : ℝ, a₀ ≤ a → a ≤ b →
      |reciprocalPrimes a b - (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C * decay c a := by
  obtain ⟨c, hc, hstrong⟩ := theta_strong
  obtain ⟨K, hK, hbound⟩ := hstrong.exists_pos
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hbound.bound
  let a₀ := max x₀ (Real.exp 1)
  have ha₀ : 1 < a₀ := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
    exact lt_of_lt_of_le he (le_max_right x₀ (Real.exp 1))
  have hlog₀ : 1 ≤ Real.log a₀ := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_max_right x₀ (Real.exp 1))
    simpa only [Real.log_exp] using h
  refine ⟨c, 2 * K + 4 * K / c, a₀, hc, by positivity, ha₀, hlog₀, ?_⟩
  intro a b haa hab
  have ha : 1 < a := lt_of_lt_of_le ha₀ haa
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hla : 1 ≤ Real.log a := le_trans hlog₀ (Real.log_le_log (lt_trans zero_lt_one ha₀) haa)
  have hlb : 1 ≤ Real.log b := le_trans hla (Real.log_le_log (lt_trans zero_lt_one ha) hab)
  have hθ : ∀ t, a₀ ≤ t → |Chebyshev.theta t - t| ≤ K * errorScale c t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_of_lt_of_le (lt_trans zero_lt_one ha₀) ht)
    have h := hx₀ t (le_trans (le_max_left _ _) ht)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (errorScale_nonneg c ht0)] using h
  rw [← integral_invLogWeight ha hab, error_identity ha hab]
  calc
    _ ≤ |invLogWeight b * (Chebyshev.theta b - b)| + |invLogWeight a * (Chebyshev.theta a - a)| +
        |∫ t in Set.Ioc a b, deriv invLogWeight t * (Chebyshev.theta t - t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ K * decay c a + K * decay c a + (4 * K / c) * decay c a := by
      apply add_le_add
      · apply add_le_add
        · exact (endpoint_error_bound hK.le hb hlb (hθ b (le_trans haa hab))).trans
            (mul_le_mul_of_nonneg_left (decay_antitone hc.le (lt_trans zero_lt_one ha) hab) hK.le)
        · exact endpoint_error_bound hK.le ha hla (hθ a haa)
      · exact integral_error_bound hc hK.le ha hla hab (fun t ht => hθ t (le_trans haa ht.1))
    _ = _ := by ring

end ErdosPrimeInputs.PrimeErrorDecay

namespace ErdosPrimeInputs.HarmonicPrimeMeasure

open Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay

lemma reciprocal_le_decay {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℝ in atTop, a⁻¹ ≤ decay c a := by
  filter_upwards [sqrt_le_errorScale hc, eventually_ge_atTop (1 : ℝ)] with a hs ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h := le_trans (Real.one_le_sqrt.mpr ha) hs
  rw [inv_eq_one_div]
  apply (div_le_iff₀ ha0).mpr
  simpa only [errorScale, decay, mul_comm] using h

theorem uniform_all_endpoints : ∃ c C a₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < a₀ ∧
    ∀ a b : ℝ, a₀ ≤ a → a ≤ b → ∀ lc rc : Bool,
      |intervalSum lc rc a b - (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C * decay c a := by
  obtain ⟨c, C, a₀, hc, hC, ha₀, hlog₀, h⟩ := uniform_prime_interval_error
  obtain ⟨A, hA⟩ := eventually_atTop.mp (reciprocal_le_decay hc)
  refine ⟨c, C + 2, max a₀ A, hc, by positivity, lt_of_lt_of_le ha₀ (le_max_left _ _), ?_⟩
  intro a b haa hab lc rc
  have ha : 1 < a := lt_of_lt_of_le ha₀ (le_trans (le_max_left _ _) haa)
  have herr := h a b (le_trans (le_max_left _ _) haa) hab
  have hend := endpoint_difference (lt_trans zero_lt_one ha) hab lc rc
  have hinv := hA a (le_trans (le_max_right _ _) haa)
  calc
    _ ≤ |intervalSum lc rc a b - reciprocalPrimes a b| +
        |reciprocalPrimes a b - (Real.log (Real.log b) - Real.log (Real.log a))| := abs_sub_le _ _ _
    _ ≤ 2 / a + C * decay c a := add_le_add hend herr
    _ ≤ 2 * decay c a + C * decay c a := add_le_add (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
    _ = _ := by ring

noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma le_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p := by
  rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma harmonicMass_eq_intervalSum {w : ℝ} (hw : 1 < w) (lc rc : Bool) (u v : ℝ) :
    harmonicMass w lc rc u v = intervalSum lc rc (w ^ u) (w ^ v) := by
  classical
  unfold harmonicMass intervalSum
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hg : intervalGuard lc rc u v (primeExponent w p) ↔
      intervalGuard lc rc (w ^ u) (w ^ v) (p : ℝ) := by
    cases lc <;> cases rc <;>
      simp only [intervalGuard, primeExponent, Bool.false_eq_true, ite_true, ite_false,
        exponent_le_iff hw hp0, exponent_lt_iff hw hp0, le_exponent_iff hw hp0, lt_exponent_iff hw hp0]
  simp only [hg]

theorem harmonic_prime_measure : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w)) := by
  obtain ⟨c, C, a₀, hc, hC, ha₀, h⟩ := uniform_all_endpoints
  refine ⟨c, C, max 2 (a₀ ^ 2), hc, hC, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro w hw u v hu huv lc rc
  have hw1 : 1 < w := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_trans (le_max_left _ _) hw)
  have hw0 : 0 < w := lt_trans zero_lt_one hw1
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hsqrt : a₀ ≤ Real.sqrt w := by
    have hs2 := Real.sq_sqrt hw0.le
    have hs0 := Real.sqrt_nonneg w
    have haw : a₀ ^ 2 ≤ w := le_trans (le_max_right _ _) hw
    nlinarith
  have hau : a₀ ≤ w ^ u := le_trans hsqrt (by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hw1.le hu)
  have huvpow : w ^ u ≤ w ^ v := Real.rpow_le_rpow_of_exponent_le hw1.le huv
  have hmain : Real.log (Real.log (w ^ v)) - Real.log (Real.log (w ^ u)) =
      Real.log v - Real.log u := by
    rw [Real.log_rpow hw0, Real.log_rpow hw0,
      Real.log_mul (ne_of_gt hv0) (ne_of_gt hlogw), Real.log_mul (ne_of_gt hu0) (ne_of_gt hlogw)]
    ring
  have hp := h (w ^ u) (w ^ v) hau huvpow lc rc
  rw [hmain] at hp
  rw [harmonicMass_eq_intervalSum hw1]
  simpa only [decay, Real.log_rpow hw0] using hp

end ErdosPrimeInputs.HarmonicPrimeMeasure

namespace ErdosPrimeInputs.MertensStrong

open Filter Asymptotics Finset
open scoped Topology
open PrimeAbel PrimeErrorDecay

lemma second_error_difference {a b : ℝ} (hab : a ≤ b) :
    Erdos970.Mertens.E₂p b - Erdos970.Mertens.E₂p a =
      reciprocalPrimes a b - (Real.log (Real.log b) - Real.log (Real.log a)) := by
  have h := Finset.sum_Ioc_consecutive
    (fun p : ℕ => if p.Prime then (p : ℝ)⁻¹ else 0) (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
  unfold Erdos970.Mertens.E₂p reciprocalPrimes
  simp only [Finset.sum_filter, one_div] at *
  linarith

theorem second_error_strong : ∃ c C a₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < a₀ ∧
    ∀ a : ℝ, a₀ ≤ a → |Erdos970.Mertens.E₂p a| ≤ C * decay c a := by
  obtain ⟨c,C,a₀,hc,hC,ha₀,_,h⟩ := uniform_prime_interval_error
  refine ⟨c,C,a₀,hc,hC,ha₀,?_⟩
  intro a ha
  have ht : Tendsto Erdos970.Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Erdos970.Mertens.E₂p.bound'
  have hb : |0 - Erdos970.Mertens.E₂p a| ≤ C * decay c a := by
    apply le_of_tendsto (ht.sub_const (Erdos970.Mertens.E₂p a)).abs
    filter_upwards [eventually_ge_atTop a] with b hab
    rw [second_error_difference hab]
    exact h a b ha hab
  simpa only [zero_sub, abs_neg] using hb

lemma reciprocal_le_decay {c x : ℝ} (hc : c ≤ 1) (hx : 0 < x) (hlog : 1 ≤ Real.log x) :
    1 / x ≤ decay c x := by
  have hs := Real.sqrt_nonneg (Real.log x)
  have hs2 := Real.sq_sqrt (show 0 ≤ Real.log x by linarith)
  have hsmall : Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith
  have hexp : -Real.log x ≤ -c * Real.sqrt (Real.log x) := by nlinarith
  calc
    1 / x = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx, one_div]
    _ ≤ decay c x := Real.exp_le_exp.mpr hexp

lemma third_error_identity (x : ℝ) :
    Erdos970.Mertens.E₃ x =
      (∑ n ∈ Ioc 0 ⌊x⌋₊, Erdos970.Mertens.M_eq_summand n - 0) - (Erdos970.Mertens.M - Erdos970.Mertens.γ) - Erdos970.Mertens.E₂p x := by
  unfold Erdos970.Mertens.E₃ Erdos970.Mertens.E₂p
  have h (n : ℕ) : Erdos970.Mertens.M_eq_summand n =
      (if n.Prime then Real.log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
    unfold Erdos970.Mertens.M_eq_summand
    split_ifs <;> ring
  simp_rw [sub_zero, h]
  rw [sum_filter, sum_filter, sum_add_distrib, Erdos970.Mertens.γ.eq_eulerMascheroni]
  ring

theorem third_error_strong : ∃ c C a₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ a₀ ∧
    ∀ x : ℝ, a₀ ≤ x → |Erdos970.Mertens.E₃ x| ≤ C * decay c x := by
  obtain ⟨c,C,a₀,hc,hC,ha₀,h⟩ := second_error_strong
  let c' := min c 1
  let x₀ := max a₀ (Real.exp 1)
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hx₀ : 2 ≤ x₀ := (le_of_lt Real.exp_one_gt_two).trans (le_max_right _ _)
  refine ⟨c',C+4,x₀,hc',by positivity,hx₀,?_⟩
  intro x hx
  have hx2 : 2 ≤ x := hx₀.trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    have h' := Real.log_le_log (Real.exp_pos 1) ((le_max_right a₀ (Real.exp 1)).trans hx)
    simpa only [Real.log_exp] using h'
  have hd : decay c x ≤ decay c' x := by
    apply Real.exp_le_exp.mpr
    have := min_le_left c (1:ℝ)
    have := Real.sqrt_nonneg (Real.log x)
    dsimp [c']
    nlinarith
  rw [third_error_identity]
  simp only [sub_zero]
  calc
    _ ≤ |(∑ n ∈ Ioc 0 ⌊x⌋₊, Erdos970.Mertens.M_eq_summand n) - (Erdos970.Mertens.M - Erdos970.Mertens.γ)| + |Erdos970.Mertens.E₂p x| := abs_sub _ _
    _ ≤ 4 / x + C * decay c x := add_le_add (Erdos970.Mertens.sum_M_eq_summand_le' hx2) (h x ((le_max_left _ _).trans hx))
    _ ≤ 4 * decay c' x + C * decay c' x := by
      apply add_le_add
      · have hrec := reciprocal_le_decay (min_le_right c 1) hx0 hlog
        calc
          4 / x = 4 * (1/x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by norm_num)
      · exact mul_le_mul_of_nonneg_left hd hC.le
    _ = (C+4) * decay c' x := by ring

noncomputable def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1:ℝ) / p)

theorem prime_product_strong : ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      |primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c,C,a₀,hc,hC,ha₀,h⟩ := third_error_strong
  have ht : Tendsto Erdos970.Mertens.E₃ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Erdos970.Mertens.E₃.bound'
  have hs : ∀ᶠ x : ℝ in atTop, |Erdos970.Mertens.E₃ x| < 1 :=
    ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp hs
  refine ⟨c,2*C,max a₀ x₁,hc,by positivity,ha₀.trans (le_max_left _ _),?_⟩
  intro x hx
  have hxa := (le_max_left a₀ x₁).trans hx
  have hxx := (le_max_right a₀ x₁).trans hx
  have hx2 : 2 ≤ x := ha₀.trans hxa
  have hx1 : 1 < x := by linarith
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
  have he : primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) =
      Real.exp (Erdos970.Mertens.E₃ x) := by
    rw [primeProduct, Erdos970.Mertens.prod_one_minus_div_prime_eq hx1]
    field_simp
  rw [he]
  calc
    _ ≤ 2 * |Erdos970.Mertens.E₃ x| := Real.abs_exp_sub_one_le (hx₁ x hxx).le
    _ ≤ 2 * (C * decay c x) := mul_le_mul_of_nonneg_left (h x hxa) (by norm_num)
    _ = _ := by unfold decay; ring

end ErdosPrimeInputs.MertensStrong

namespace ErdosInversePrimeBin
open Filter Asymptotics
open scoped Topology
open ErdosPrimeInputs.StrongChebyshev ErdosPrimeInputs.PrimeErrorDecay

theorem prime_bin_theta_error : ∃ c C R₀ : ℝ,0 < c ∧ 0 < C ∧ 2 ≤ R₀ ∧
    ∀ R : ℝ,R₀ ≤ R → ∀ xi : ℝ,0 ≤ xi → xi ≤ 1 →
      |Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R-xi*R| ≤ 3*C*R*decay c R := by
  obtain ⟨c,hc,hstrong⟩ := theta_strong
  obtain ⟨C,hC,hbig⟩ := hstrong.exists_pos
  obtain ⟨A,hA⟩ := eventually_atTop.mp hbig.bound
  refine ⟨c,C,max A 2,hc,hC,le_max_right _ _,?_⟩
  intro R hR xi hxi hxi1
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hRA : A ≤ R := (le_max_left _ _).trans hR
  have hbR : R ≤ (1+xi)*R := by nlinarith
  have hb2 : (1+xi)*R ≤ 2*R := by nlinarith
  have htheta (x : ℝ) (hx : A ≤ x) (hx0 : 0 ≤ x) :
      |Chebyshev.theta x-x| ≤ C*(x*decay c x) := by
    have h := hA x hx
    simp only [Real.norm_eq_abs] at h
    rw [abs_of_nonneg (errorScale_nonneg c hx0)] at h
    exact h
  have hr := htheta R hRA hR0.le
  have hb : |Chebyshev.theta ((1+xi)*R)-(1+xi)*R| ≤ 2*C*R*decay c R := by
    calc
      _ ≤ C*(((1+xi)*R)*decay c ((1+xi)*R)) := htheta _ (hRA.trans hbR) (hR0.le.trans hbR)
      _ ≤ C*((2*R)*decay c R) := mul_le_mul_of_nonneg_left
        (mul_le_mul hb2 (decay_antitone hc.le hR0 hbR) (decay_pos _ _).le (by positivity)) hC.le
      _ = _ := by ring
  have he : Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R-xi*R =
      (Chebyshev.theta ((1+xi)*R)-(1+xi)*R)-(Chebyshev.theta R-R) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by nlinarith only [hb,hr])

theorem decay_tendsto_zero {c : ℝ} (hc : 0 < c) : Tendsto (decay c) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  convert h using 1
  funext x
  simp only [Function.comp_apply,decay,neg_mul]

theorem uniform_bin_theta_error {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R ∧ ∀ xi : ℝ,eta ≤ xi → xi ≤ 1 →
      |Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R-xi*R| ≤ xi*R/2 := by
  obtain ⟨c,C,R₀,hc,hC,hR₀,hbound⟩ := prime_bin_theta_error
  have hdec : Tendsto (fun R : ℝ => 3*C*decay c R) atTop (𝓝 0) := by
    simpa only [mul_zero] using (decay_tendsto_zero hc).const_mul (3*C)
  filter_upwards [eventually_ge_atTop R₀,
    hdec.eventually (eventually_le_nhds (show 0 < eta/2 by positivity))] with R hR hd
  have hR2 := hR₀.trans hR
  refine ⟨hR2,?_⟩
  intro xi hxi hxi1
  have hxi0 : 0 ≤ xi := heta.le.trans hxi
  have he := hbound R hR xi hxi0 hxi1
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ R by linarith)
  have hwidth := mul_le_mul_of_nonneg_right hxi (show 0 ≤ R by linarith)
  exact he.trans (by nlinarith only [hm,hwidth])

end ErdosInversePrimeBin

namespace ErdosPrimeInputs.PrimePrefixMass

open Finset
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay HarmonicPrimeMeasure

noncomputable def primesBetween (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

def decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
  s.powerset.image (fun t => t.sort (· ≥ ·))

noncomputable def prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod

lemma mem_decreasingPrefixes {s : Finset ℕ} {l : List ℕ} :
    l ∈ decreasingPrefixes s ↔ l.Pairwise (· > ·) ∧ ∀ p ∈ l, p ∈ s := by
  constructor
  · intro hl
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨t.sortedGT_sort.pairwise, ?_⟩
    intro p hp
    apply (Finset.mem_powerset.mp ht)
    simpa using hp
  · rintro ⟨hp, hs⟩
    have hn : l.Nodup := hp.imp (fun h => ne_of_gt h)
    have hge : l.Pairwise (· ≥ ·) := hp.imp (fun h => le_of_lt h)
    apply Finset.mem_image.mpr
    refine ⟨l.toFinset, Finset.mem_powerset.mpr ?_, (List.toFinset_sort (· ≥ ·) hn).mpr hge⟩
    intro p hp
    exact hs p (List.mem_toFinset.mp hp)

lemma prefixWeight_sort (s : Finset ℕ) :
    prefixWeight (s.sort (· ≥ ·)) = ∏ p ∈ s, (p : ℝ)⁻¹ := by
  have h := List.prod_toFinset (fun p : ℕ => (p : ℝ)⁻¹) (s.sort_nodup (· ≥ ·))
  simpa only [Finset.sort_toFinset, prefixWeight] using h.symm

lemma sum_prefixWeights (s : Finset ℕ) :
    (∑ l ∈ decreasingPrefixes s, prefixWeight l) = ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  rw [decreasingPrefixes, Finset.sum_image]
  · simp_rw [prefixWeight_sort]
    exact (Finset.prod_one_add s).symm
  · intro t ht u hu h
    have h' := congrArg List.toFinset h
    simpa only [Finset.sort_toFinset] using h'

lemma prefix_mass_le_exp (s : Finset ℕ) :
    (∑ l ∈ decreasingPrefixes s, prefixWeight l) ≤ Real.exp (∑ p ∈ s, (p : ℝ)⁻¹) := by
  rw [sum_prefixWeights, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    positivity
  · intro p hp
    simpa only [add_comm] using Real.add_one_le_exp (p : ℝ)⁻¹

lemma sum_primesBetween {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primesBetween a b, (p : ℝ)⁻¹) = reciprocalPrimes a b := by
  rw [primesBetween, Finset.sum_filter]
  exact (reciprocal_eq_core ha hab).symm

lemma interval_open_closed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    intervalSum false true a b = reciprocalPrimes a b := by
  classical
  rw [intervalSum, reciprocal_eq_core ha hab]
  apply Finset.sum_congr rfl
  intro p hp
  have hpb : (p : ℝ) ≤ b := (Nat.le_floor_iff (le_trans ha hab)).mp (Nat.mem_primesLE.mp hp).1
  simp [intervalGuard, hpb]

theorem total_prime_prefix_mass : ∃ M w₀ : ℝ, 0 < M ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ ell B : ℝ, 1 ≤ ell → ell ≤ B →
      (∑ l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)), prefixWeight l) ≤ M * B / ell := by
  obtain ⟨c, C, w₀, hc, hC, hw₀, h⟩ := harmonic_prime_measure
  refine ⟨Real.exp C, w₀, Real.exp_pos C, hw₀, ?_⟩
  intro w hw ell B hell hB
  have hw1 := lt_of_lt_of_le hw₀ hw
  have hwpos : 0 < w := lt_trans zero_lt_one hw1
  have hellpos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hBpos : 0 < B := lt_of_lt_of_le hellpos hB
  have hab : w ^ ell ≤ w ^ B := Real.rpow_le_rpow_of_exponent_le hw1.le hB
  have ha : 0 ≤ w ^ ell := (Real.rpow_pos_of_pos hwpos ell).le
  have hh := h w hw ell B (by linarith) hB false true
  rw [harmonicMass_eq_intervalSum hw1, interval_open_closed ha hab] at hh
  have hexp : Real.exp (-c * Real.sqrt (ell * Real.log w)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have hs : reciprocalPrimes (w ^ ell) (w ^ B) ≤ Real.log B - Real.log ell + C := by
    have hu := (abs_le.mp hh).2
    have he := mul_le_mul_of_nonneg_left hexp hC.le
    linarith
  calc
    _ ≤ Real.exp (∑ p ∈ primesBetween (w ^ ell) (w ^ B), (p : ℝ)⁻¹) := prefix_mass_le_exp _
    _ ≤ Real.exp (Real.log B - Real.log ell + C) := by
      apply Real.exp_le_exp.mpr
      simpa only [sum_primesBetween ha hab] using hs
    _ = Real.exp C * B / ell := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hBpos, Real.exp_log hellpos]
      ring

end ErdosPrimeInputs.PrimePrefixMass

namespace ErdosPrimeInputs.PrimePrefixTail

open Finset
open PrimePrefixMass

noncomputable def longPrefixMass (s : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ l ∈ (decreasingPrefixes s).filter (fun l => m ≤ l.length), prefixWeight l

lemma prefixWeight_nonneg (l : List ℕ) : 0 ≤ prefixWeight l := by
  unfold prefixWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  positivity

lemma tilted_weight (l : List ℕ) :
    ((l.map (fun p : ℕ => 2 * (p : ℝ)⁻¹)).prod) = (2 : ℝ) ^ l.length * prefixWeight l := by
  induction l with
  | nil => simp [prefixWeight]
  | cons p l ih => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, prefixWeight] at ih ⊢; rw [ih]; ring

lemma sum_sorted_products (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ decreasingPrefixes s, (l.map f).prod) = ∏ p ∈ s, (1 + f p) := by
  rw [decreasingPrefixes, Finset.sum_image]
  · have hp (t : Finset ℕ) : ((t.sort (· ≥ ·)).map f).prod = ∏ p ∈ t, f p := by
      simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (t.sort_nodup (· ≥ ·))).symm
    simp_rw [hp]
    exact (Finset.prod_one_add s).symm
  · intro t ht u hu h
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

lemma sum_tilted_weights (s : Finset ℕ) :
    (∑ l ∈ decreasingPrefixes s, (2 : ℝ) ^ l.length * prefixWeight l) =
      ∏ p ∈ s, (1 + 2 * (p : ℝ)⁻¹) := by
  simp_rw [← tilted_weight]
  exact sum_sorted_products s _

theorem longPrefixMass_le (s : Finset ℕ) (m : ℕ) :
    longPrefixMass s m ≤ Real.exp (2 * ∑ p ∈ s, (p : ℝ)⁻¹) / (2 : ℝ) ^ m := by
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) m)).mpr
  rw [mul_comm, longPrefixMass, Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ (decreasingPrefixes s).filter (fun l => m ≤ l.length),
        (2 : ℝ) ^ l.length * prefixWeight l := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hl).2) (prefixWeight_nonneg l)
    _ ≤ ∑ l ∈ decreasingPrefixes s, (2 : ℝ) ^ l.length * prefixWeight l := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro l hl hnot
      exact mul_nonneg (pow_nonneg (by norm_num) _) (prefixWeight_nonneg l)
    _ = ∏ p ∈ s, (1 + 2 * (p : ℝ)⁻¹) := sum_tilted_weights s
    _ ≤ ∏ p ∈ s, Real.exp (2 * (p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (2 * (p : ℝ)⁻¹)
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

end ErdosPrimeInputs.PrimePrefixTail

namespace ErdosPrimeInputs.LongPrimePaths

open Filter Asymptotics
open scoped Topology
open PrimeAbel PrimeEndpoints PrimeErrorDecay HarmonicPrimeMeasure PrimePrefixMass PrimePrefixTail

lemma fixed_tilt_tail (C A : ℝ) : ∀ᶠ B : ℝ in atTop, ∀ m : ℕ,
    (Real.log B) ^ 2 / 2 ≤ m →
      Real.exp (2 * (Real.log B + C)) / (2 : ℝ) ^ m ≤ B ^ (-A) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2 * (A + 2 + 2 * |C|) / Real.log 2)))] with B hB hL
  intro m hm
  have hb0 : 0 < B := lt_trans zero_lt_one hB
  have hl1 : 1 ≤ Real.log B := le_trans (le_max_left _ _) hL
  have hl0 : 0 ≤ Real.log B := le_trans zero_le_one hl1
  have ht : 2 * (A + 2 + 2 * |C|) ≤ Real.log B * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (le_trans (le_max_right _ _) hL)
  have ht' := mul_le_mul_of_nonneg_right ht hl0
  have hm' := mul_le_mul_of_nonneg_right hm hlog2.le
  have hC' := mul_le_mul_of_nonneg_left hl1 (abs_nonneg C)
  have he : 2 * (Real.log B + C) - (m : ℝ) * Real.log 2 ≤ Real.log B * (-A) := by
    nlinarith [le_abs_self C]
  have hpow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow, ← Real.exp_sub, Real.rpow_def_of_pos hb0]
  exact Real.exp_le_exp.mpr he

theorem long_prime_paths_superpolynomial : ∃ w₀ : ℝ, 1 < w₀ ∧
    ∀ A : ℝ, ∀ᶠ B : ℝ in atTop, ∀ w : ℝ, w₀ ≤ w → ∀ ell : ℝ,
      1 ≤ ell → ell ≤ B → ∀ m : ℕ, (Real.log B) ^ 2 / 2 ≤ m →
      longPrefixMass (primesBetween (w ^ ell) (w ^ B)) m ≤ B ^ (-A) := by
  obtain ⟨c, C, w₀, hc, hC, hw₀, h⟩ := harmonic_prime_measure
  refine ⟨w₀, hw₀, ?_⟩
  intro A
  filter_upwards [fixed_tilt_tail C A] with B htail
  intro w hw ell hell hB m hm
  have hw1 := lt_of_lt_of_le hw₀ hw
  have hwpos : 0 < w := lt_trans zero_lt_one hw1
  have hab : w ^ ell ≤ w ^ B := Real.rpow_le_rpow_of_exponent_le hw1.le hB
  have ha : 0 ≤ w ^ ell := (Real.rpow_pos_of_pos hwpos ell).le
  have hh := h w hw ell B (by linarith) hB false true
  rw [harmonicMass_eq_intervalSum hw1, interval_open_closed ha hab] at hh
  have hexp : Real.exp (-c * Real.sqrt (ell * Real.log w)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have hsum : (∑ p ∈ primesBetween (w ^ ell) (w ^ B), (p : ℝ)⁻¹) ≤ Real.log B + C := by
    rw [sum_primesBetween ha hab]
    have hu := (abs_le.mp hh).2
    have he := mul_le_mul_of_nonneg_left hexp hC.le
    have hl := Real.log_nonneg hell
    linarith
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ primesBetween (w ^ ell) (w ^ B), (p : ℝ)⁻¹) / (2 : ℝ) ^ m := longPrefixMass_le _ _
    _ ≤ Real.exp (2 * (Real.log B + C)) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))) (by positivity)
    _ ≤ _ := htail m hm

end ErdosPrimeInputs.LongPrimePaths

namespace ErdosPrimeInputs.HighPrimeGeometry

open Finset
open HarmonicPrimeMeasure PrimePrefixMass

noncomputable def remainingGap (r₀ w : ℝ) (l : List ℕ) : ℝ :=
  r₀ - (l.map (primeExponent w)).sum

def cutoff (x : ℕ → ℝ) : ℝ → List ℕ → ℝ
  | B, [] => B
  | _, p :: ps => cutoff x (x p) ps

noncomputable def primeCutoff (w B : ℝ) (l : List ℕ) : ℝ := cutoff (primeExponent w) B l

lemma cutoff_append (x : ℕ → ℝ) (B : ℝ) (pre suf : List ℕ) :
    cutoff x B (pre ++ suf) = cutoff x (cutoff x B pre) suf := by
  induction pre generalizing B with
  | nil => rfl
  | cons p pre ih => exact ih (x p)

lemma cutoff_eq_lastD (x : ℕ → ℝ) (B : ℝ) (l : List ℕ) :
    cutoff x B l = (l.map x).getLastD B := by
  induction l generalizing B with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l => simpa [cutoff, List.getLastD] using ih (x p)

lemma remainingGap_append (r₀ w : ℝ) (pre suf : List ℕ) :
    remainingGap r₀ w (pre ++ suf) = remainingGap (remainingGap r₀ w pre) w suf := by
  simp only [remainingGap, List.map_append, List.sum_append]
  ring

lemma exponent_monotone {w : ℝ} (hw : 1 < w) : Monotone (primeExponent w) := by
  intro p q hpq
  have hlogw : 0 ≤ Real.log w := (Real.log_pos hw).le
  by_cases hp : p = 0
  · subst p
    simp only [primeExponent, Nat.cast_zero, Real.log_zero, zero_div]
    exact div_nonneg (Real.log_natCast_nonneg q) hlogw
  · have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    exact div_le_div_of_nonneg_right (Real.log_le_log hp0 (by exact_mod_cast hpq)) hlogw

lemma cutoff_lower (x : ℕ → ℝ) {ell B : ℝ} (hB : ell ≤ B) (l : List ℕ)
    (hl : ∀ p ∈ l, ell ≤ x p) : ell ≤ cutoff x B l := by
  induction l generalizing B with
  | nil => exact hB
  | cons p l ih =>
    exact ih (hl p (by simp)) (fun q hq => hl q (by simp [hq]))

lemma suffix_le_cutoff (x : ℕ → ℝ) (hx : Monotone x) (B : ℝ) (pre suf : List ℕ)
    (hdec : (pre ++ suf).Pairwise (· > ·))
    (hB : ∀ p ∈ pre ++ suf, x p ≤ B) :
    ∀ p ∈ suf, x p ≤ cutoff x B pre := by
  induction pre generalizing B with
  | nil => exact hB
  | cons q pre ih =>
    have hp := List.pairwise_cons.mp hdec
    apply ih (x q) hp.2
    intro p hmem
    exact hx (le_of_lt (hp.1 p hmem))

lemma sum_exponents_le (x : ℕ → ℝ) (l : List ℕ) (b : ℝ)
    (hl : ∀ p ∈ l, x p ≤ b) : (l.map x).sum ≤ (l.length : ℝ) * b := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma prime_exponent_bounds {w ell B : ℝ} (hw : 1 < w) {p : ℕ}
    (hp : p ∈ primesBetween (w ^ ell) (w ^ B)) :
    ell < primeExponent w p ∧ primeExponent w p ≤ B := by
  obtain ⟨hp, hlow⟩ := Finset.mem_filter.mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hhigh : (p : ℝ) ≤ w ^ B :=
    (Nat.le_floor_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) B).le).mp (Nat.mem_primesLE.mp hp).1
  exact ⟨(lt_exponent_iff hw hp0).mpr hlow, (exponent_le_iff hw hp0).mpr hhigh⟩

noncomputable def hasHighState (r₀ w B S : ℝ) (l : List ℕ) : Prop :=
  ∃ pre suf : List ℕ, l = pre ++ suf ∧
    S < remainingGap r₀ w pre / primeCutoff w B pre

theorem high_short_gap {r₀ w B ell S : ℝ} (hw : 1 < w) (hell : 0 < ell)
    (hellB : ell ≤ B) (hS : 0 ≤ S) {l : List ℕ}
    (hl : l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)))
    (hhigh : hasHighState r₀ w B S l) (hshort : (l.length : ℝ) < S / 2) :
    S * ell / 2 < remainingGap r₀ w l := by
  obtain ⟨pre, suf, rfl, hh⟩ := hhigh
  obtain ⟨hdec, hmem⟩ := mem_decreasingPrefixes.mp hl
  have hB : ∀ p ∈ pre ++ suf, primeExponent w p ≤ B := fun p hp =>
    (prime_exponent_bounds hw (hmem p hp)).2
  have hlow : ∀ p ∈ pre, ell ≤ primeExponent w p := fun p hp =>
    (prime_exponent_bounds hw (hmem p (List.mem_append_left _ hp))).1.le
  have hb : ell ≤ primeCutoff w B pre := cutoff_lower (primeExponent w) hellB pre hlow
  have hb0 : 0 < primeCutoff w B pre := lt_of_lt_of_le hell hb
  have hcut := suffix_le_cutoff (primeExponent w) (exponent_monotone hw) B pre suf hdec hB
  have hsum := sum_exponents_le (primeExponent w) suf (primeCutoff w B pre) hcut
  have hlen : (suf.length : ℝ) ≤ (List.length (pre ++ suf) : ℝ) := by
    simp only [List.length_append, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) pre.length]
  have hmul := mul_le_mul_of_nonneg_right hlen hb0.le
  have hshortmul := mul_lt_mul_of_pos_right hshort hb0
  have hbase := mul_le_mul_of_nonneg_left hb hS
  have hh := (lt_div_iff₀ hb0).mp hh
  rw [remainingGap_append]
  unfold remainingGap
  change S * primeCutoff w B pre < r₀ - (pre.map (primeExponent w)).sum at hh
  nlinarith

theorem high_small_gap_long {r₀ w B ell S K : ℝ} (hw : 1 < w) (hell : 0 < ell)
    (hellB : ell ≤ B) (hS : 0 ≤ S) (hK : K ≤ S * ell / 2) {l : List ℕ}
    (hl : l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)))
    (hhigh : hasHighState r₀ w B S l) (hgap : remainingGap r₀ w l ≤ K) :
    S / 2 ≤ (l.length : ℝ) := by
  by_contra h
  have hs := high_short_gap hw hell hellB hS hl hhigh (lt_of_not_ge h)
  linarith

end ErdosPrimeInputs.HighPrimeGeometry

namespace ErdosPrimeInputs.HighPrimeMass

open Finset
open PrimePrefixMass PrimePrefixTail HighPrimeGeometry

noncomputable def lowGapHighMass (r₀ w B ell S K : ℝ) : ℝ := by
  classical
  exact ∑ l ∈ (decreasingPrefixes (primesBetween (w ^ ell) (w ^ B))).filter
    (fun l => remainingGap r₀ w l ≤ K ∧ hasHighState r₀ w B S l), prefixWeight l

noncomputable def rewardedHighMass (r₀ w B ell S c : ℝ) : ℝ := by
  classical
  exact ∑ l ∈ (decreasingPrefixes (primesBetween (w ^ ell) (w ^ B))).filter
    (fun l => hasHighState r₀ w B S l ∧ 0 ≤ remainingGap r₀ w l),
      prefixWeight l * Real.exp (-c * remainingGap r₀ w l)

theorem lowGapHighMass_le_long {r₀ w B ell S K : ℝ} (hw : 1 < w) (hell : 0 < ell)
    (hellB : ell ≤ B) (hS : 0 ≤ S) (hK : K ≤ S * ell / 2) :
    lowGapHighMass r₀ w B ell S K ≤
      longPrefixMass (primesBetween (w ^ ell) (w ^ B)) ⌈S / 2⌉₊ := by
  classical
  unfold lowGapHighMass longPrefixMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    obtain ⟨hl, hgap, hhigh⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl, Nat.ceil_le.mpr
      (high_small_gap_long hw hell hellB hS hK hl hhigh hgap)⟩
  · intro l hl hnot
    exact prefixWeight_nonneg l

theorem rewardedHighMass_le {r₀ w B ell S c : ℝ} (hw : 1 < w) (hell : 0 < ell)
    (hellB : ell ≤ B) (hS : 0 ≤ S) (hc : 0 < c) :
    rewardedHighMass r₀ w B ell S c ≤
      longPrefixMass (primesBetween (w ^ ell) (w ^ B)) ⌈S / 2⌉₊ +
      (∑ l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)), prefixWeight l) *
        Real.exp (-c * (S * ell / 2)) := by
  classical
  simp only [rewardedHighMass, longPrefixMass, Finset.sum_filter]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  have hwgt := prefixWeight_nonneg l
  have he := (Real.exp_pos (-c * (S * ell / 2))).le
  by_cases hcond : hasHighState r₀ w B S l ∧ 0 ≤ remainingGap r₀ w l
  · rw [ite_eq_left hcond]
    by_cases hlong : ⌈S / 2⌉₊ ≤ l.length
    · rw [ite_eq_left hlong]
      have hexp : Real.exp (-c * remainingGap r₀ w l) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hcond.2)
      have hmul := mul_le_mul_of_nonneg_left hexp hwgt
      have hn := mul_nonneg hwgt he
      linarith
    · rw [ite_eq_right hlong, zero_add]
      have hshort : (l.length : ℝ) < S / 2 := Nat.lt_ceil.mp (lt_of_not_ge hlong)
      have hgap := high_short_gap hw hell hellB hS hl hcond.1 hshort
      apply mul_le_mul_of_nonneg_left _ hwgt
      apply Real.exp_le_exp.mpr
      nlinarith
  · rw [ite_eq_right hcond]
    apply add_nonneg
    · split_ifs <;> positivity
    · exact mul_nonneg hwgt he

end ErdosPrimeInputs.HighPrimeMass

namespace ErdosPrimeInputs.HighPrimeRemoval

open Filter Asymptotics
open scoped Topology
open PrimePrefixMass PrimePrefixTail LongPrimePaths HighPrimeGeometry HighPrimeMass

lemma lowGapHighMass_nonneg (r₀ w B ell S K : ℝ) : 0 ≤ lowGapHighMass r₀ w B ell S K := by
  classical
  unfold lowGapHighMass
  exact Finset.sum_nonneg (fun l _ => prefixWeight_nonneg l)

lemma rewardedHighMass_nonneg (r₀ w B ell S c : ℝ) : 0 ≤ rewardedHighMass r₀ w B ell S c := by
  classical
  unfold rewardedHighMass
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (prefixWeight_nonneg l) (Real.exp_pos _).le)

lemma large_gap_saving {c : ℝ} (hc : 0 < c) (A : ℝ) : ∀ᶠ B : ℝ in atTop,
    B * Real.exp (-c * ((Real.log B) ^ 2 / 2)) ≤ B ^ (-A) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2 * (A + 1) / c)))] with B hB hL
  have hb0 : 0 < B := lt_trans zero_lt_one hB
  have hl0 : 0 ≤ Real.log B := le_trans zero_le_one (le_trans (le_max_left _ _) hL)
  have ht : 2 * (A + 1) ≤ Real.log B * c :=
    (div_le_iff₀ hc).mp (le_trans (le_max_right _ _) hL)
  have hm := mul_le_mul_of_nonneg_right ht hl0
  have he : Real.log B + (-c * ((Real.log B) ^ 2 / 2)) ≤ Real.log B * (-A) := by nlinarith
  calc
    _ = Real.exp (Real.log B + (-c * ((Real.log B) ^ 2 / 2))) := by
      rw [Real.exp_add, Real.exp_log hb0]
    _ ≤ Real.exp (Real.log B * (-A)) := Real.exp_le_exp.mpr he
    _ = _ := (Real.rpow_def_of_pos hb0 (-A)).symm

theorem low_gap_high_removal : ∃ w₀ : ℝ, 1 < w₀ ∧
    ∀ K : ℝ, 0 < K → ∀ A : ℝ, ∀ᶠ B : ℝ in atTop,
      ∀ w : ℝ, w₀ ≤ w → ∀ ell : ℝ, 1 ≤ ell → ell ≤ B → ∀ r₀ : ℝ,
        lowGapHighMass r₀ w B ell ((Real.log B) ^ 2) K ≤ B ^ (-A) := by
  obtain ⟨w₀, hw₀, htail⟩ := long_prime_paths_superpolynomial
  refine ⟨w₀, hw₀, ?_⟩
  intro K hK A
  filter_upwards [htail A,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * K + 1))] with B hB hlog
  intro w hw ell hell hellB r₀
  have hw1 : 1 < w := lt_of_lt_of_le hw₀ hw
  have hell0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hsmall : K ≤ (Real.log B) ^ 2 / 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hell (sq_nonneg (Real.log B))
  have hsmall' : K ≤ (Real.log B) ^ 2 * ell / 2 := by nlinarith
  exact (lowGapHighMass_le_long hw1 hell0 hellB (sq_nonneg _) hsmall').trans
    (hB w hw ell hell hellB _ (Nat.le_ceil _))

theorem rewarded_high_removal : ∃ M w₀ : ℝ, 0 < M ∧ 1 < w₀ ∧
    ∀ c : ℝ, 0 < c → ∀ A : ℝ, ∀ᶠ B : ℝ in atTop,
      ∀ w : ℝ, w₀ ≤ w → ∀ ell : ℝ, 1 ≤ ell → ell ≤ B → ∀ r₀ : ℝ,
        rewardedHighMass r₀ w B ell ((Real.log B) ^ 2) c ≤ M * B ^ (-A) := by
  obtain ⟨M, wMass, hM, hwMass, hmass⟩ := total_prime_prefix_mass
  obtain ⟨wTail, hwTail, htail⟩ := long_prime_paths_superpolynomial
  refine ⟨1 + M, max wMass wTail, by positivity, lt_of_lt_of_le hwMass (le_max_left _ _), ?_⟩
  intro c hc A
  filter_upwards [htail A, large_gap_saving hc A] with B htailB hrewardB
  intro w hw ell hell hellB r₀
  have hwM : wMass ≤ w := le_trans (le_max_left _ _) hw
  have hwT : wTail ≤ w := le_trans (le_max_right _ _) hw
  have hw1 : 1 < w := lt_of_lt_of_le hwMass hwM
  have hell0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hB0 : 0 < B := lt_of_lt_of_le hell0 hellB
  have hmassB : (∑ l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)), prefixWeight l) ≤ M * B :=
    (hmass w hwM ell B hell hellB).trans (div_le_self (mul_nonneg hM.le hB0.le) hell)
  have hE : Real.exp (-c * ((Real.log B) ^ 2 * ell / 2)) ≤
      Real.exp (-c * ((Real.log B) ^ 2 / 2)) := by
    have hp := mul_le_mul_of_nonneg_left hell (sq_nonneg (Real.log B))
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ longPrefixMass (primesBetween (w ^ ell) (w ^ B)) ⌈(Real.log B) ^ 2 / 2⌉₊ +
        (∑ l ∈ decreasingPrefixes (primesBetween (w ^ ell) (w ^ B)), prefixWeight l) *
          Real.exp (-c * ((Real.log B) ^ 2 * ell / 2)) :=
      rewardedHighMass_le hw1 hell0 hellB (sq_nonneg _) hc
    _ ≤ B ^ (-A) + (M * B) * Real.exp (-c * ((Real.log B) ^ 2 / 2)) := by
      apply add_le_add
      · exact htailB w hwT ell hell hellB _ (Nat.le_ceil _)
      · exact mul_le_mul hmassB hE (Real.exp_pos _).le (mul_nonneg hM.le hB0.le)
    _ ≤ B ^ (-A) + M * B ^ (-A) := by
      apply add_le_add le_rfl
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrewardB hM.le
    _ = (1 + M) * B ^ (-A) := by ring

end ErdosPrimeInputs.HighPrimeRemoval

end J970

end OAI
end U31_0

section U31_1
namespace OAI

namespace J970

section

open Set
namespace ErdosRegularStrip
open ErdosImplicitCurvature ErdosLocalFiberGraphs ErdosGlobalFiberBranches ErdosConvexGraph

theorem regular_strip_lattice_bound (Q : Bivariate) (a b S : ℝ) (hS : 0 ≤ S)
    (hboundary : ∀ t ∈ Ioo a b, peval Q t 0 ≠ 0 ∧ peval Q t S ≠ 0)
    (hregular : ∀ t ∈ Ioo a b, ∀ y ∈ Icc 0 S, peval Q t y = 0 →
      peval (partialX Q) t y ≠ 0 ∧ peval (partialY Q) t y ≠ 0 ∧
        peval (inflectionPolynomial Q) t y ≠ 0) :
    ((polynomialStripPoints Q a b S).card : ℝ) ≤
      12*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) := by
  classical
  have hR : Ioo a b ⊆ regularParameters Q 0 S := by
    intro t ht
    exact ⟨(hboundary t ht).1,(hboundary t ht).2,
      fun y hy => (hregular t ht y hy.1 hy.2).2.1⟩
  obtain ⟨n,hn,f,hf,_,hvals,hcover⟩ :=
    global_branches_on_regular_domain Q 0 S (Ioo a b) isOpen_Ioo isPreconnected_Ioo hR
  have hcurve : ∀ i, ∀ t ∈ Ioo a b, peval Q t (f i t) = 0 :=
    fun i t ht => (hvals i t ht).2.1
  have hparts (i : Fin n) : ((graphLatticePoints (Ioo a b) (f i) S).card : ℝ) ≤
      12*(1+S^((2 : ℝ)/3)) := by
    apply regular_implicit_arc_lattice_bound Q (f i) a b S hS (hf i) (hcurve i)
    · intro t ht
      exact (hregular t ht (f i t) (Ioo_subset_Icc_self (hvals i t ht).1)
        (hcurve i t ht)).1
    · exact fun t ht => (hvals i t ht).2.2
    · intro t ht
      exact (hregular t ht (f i t) (Ioo_subset_Icc_self (hvals i t ht).1)
        (hcurve i t ht)).2.2
  have hcount : (polynomialStripPoints Q a b S).card ≤
      ∑ i : Fin n, (graphLatticePoints (Ioo a b) (f i) S).card := by
    rw [strip_eq_graph_union Q a b S f hcurve hcover]
    exact Finset.card_biUnion_le
  calc
    ((polynomialStripPoints Q a b S).card : ℝ) ≤
        ∑ i : Fin n, ((graphLatticePoints (Ioo a b) (f i) S).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _i : Fin n, 12*(1+S^((2 : ℝ)/3)) := Finset.sum_le_sum (fun i _ => hparts i)
    _ = (n : ℝ)*(12*(1+S^((2 : ℝ)/3))) := by simp
    _ ≤ (Q.totalDegree : ℝ)*(12*(1+S^((2 : ℝ)/3))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 12*(Q.totalDegree : ℝ)*(1+S^((2 : ℝ)/3)) := by ring

end ErdosRegularStrip

end

end J970

end OAI
end U31_1

section U31_2
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sieve_euler_factor_eq {p : ℕ} (hp : p.Prime) :
    sieveEulerFactor p = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold sieveEulerFactor
  field_simp

lemma sieve_euler_factor_le_two {p : ℕ} (hp : p.Prime) : sieveEulerFactor p ≤ 2 := by
  rw [sieve_euler_factor_eq hp]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr
  linarith

lemma sieve_euler_square_le {p : ℕ} (hp : p.Prime) :
    sieveEulerFactor p ^ 2 ≤ 1 + 6 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [sieve_euler_factor_eq hp, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp1)).mpr
  apply (mul_le_mul_iff_right₀ hp0).mp
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hpR) (show (0 : ℝ) ≤ 4 * p - 3 by linarith)]

lemma sieve_euler_square_sqrt {p : ℕ} (hp : p.Prime) (hp36 : 36 ≤ p) :
    sieveEulerFactor p ^ 2 ≤ 1 + 1 / Real.sqrt (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs0 := Real.sqrt_pos.mpr hp0
  have hs2 := Real.sq_sqrt hp0.le
  have hs6 : (6 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have : (36 : ℝ) ≤ p := by exact_mod_cast hp36
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have he : 6 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by
    apply (div_le_div_iff₀ hp0 hs0).mpr
    nlinarith
  exact (sieve_euler_square_le hp).trans (by linarith)

lemma sieve_singular_square_product (N : ℕ) :
    sieveSingularFactor N ^ 2 ≤
      (4 : ℝ) ^ 36 * (∏ p ∈ N.primeFactors, (1 + 1 / Real.sqrt (p : ℝ))) := by
  let P := N.primeFactors
  let S := P.filter (fun p => p < 36)
  have hsmall : S.card ≤ 36 := by
    have hs : S ⊆ range 36 := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have hfac (p : ℕ) (hp : p ∈ P) :
      sieveEulerFactor p ^ 2 ≤ (if p < 36 then 4 else 1) * (1 + 1 / Real.sqrt (p : ℝ)) := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    by_cases h36 : p < 36
    · rw [ite_eq_left h36]
      have he := pow_le_pow_left₀ (sieve_euler_factor_pos hprime).le (sieve_euler_factor_le_two hprime) 2
      have : 0 ≤ 1 / Real.sqrt (p : ℝ) := by positivity
      nlinarith
    · rw [ite_eq_right h36, one_mul]
      exact sieve_euler_square_sqrt hprime (by omega)
  have hp := prod_le_prod₀ (fun p _ => sq_nonneg (sieveEulerFactor p)) hfac
  have hconst : (∏ p ∈ P, (if p < 36 then (4 : ℝ) else 1)) ≤ (4 : ℝ) ^ 36 := by
    have he : (∏ p ∈ P, (if p < 36 then (4 : ℝ) else 1)) = (4 : ℝ) ^ S.card := by
      rw [← prod_filter]
      simp only [S, prod_const]
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) hsmall
  rw [prod_mul_distrib, prod_pow] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hconst
    (prod_nonneg (fun p _ => by positivity)))

end TwoPointCorrelations

end OAI
end U31_2

section U31_3
namespace OAI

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

end OAI
end U31_3

section U31_4
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimePowerLogConstant : ℝ :=
  2 * Real.log 4 + 32 / Real.log 2

lemma halasz_log_sq_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ^ 2 ≤ 8 * x := by
  have hs1 : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have hh := log_sq_le_two_mul (Real.sqrt x) hs1
  rw [Real.log_sqrt (by linarith : 0 ≤ x)] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]

lemma halasz_prime_power_log_term (N n : ℕ) (hN : 1 ≤ N)
    (hn : n ∈ Icc 1 N) :
    halaszPrimePowerLog n ≤ (2 * Real.log N / Real.log 2) * ArithmeticFunction.vonMangoldt n := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hnpp : IsPrimePow n
  · have hn1 : n ≠ 1 := (ne_of_gt hnpp.one_lt)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
    have hΛ : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hnpp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
    have hln : Real.log (n : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
    rw [halaszPrimePowerLog, ite_eq_left hnpp]
    have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2 * Real.log N / Real.log 2 by positivity)
    have he : (2 * Real.log N / Real.log 2) * Real.log 2 = 2 * Real.log N := by field_simp
    rw [he] at hh
    linarith
  · rw [halaszPrimePowerLog, ite_eq_right hnpp]
    exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg

lemma halasz_prime_power_log_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤ halaszPrimePowerLogConstant * N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hset : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hsplit : (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤
      2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta,
      Nat.floor_natCast, hset, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, halaszPrimePowerLog, hp.prime.isPrimePow]
    · simpa only [hp, not_false_eq_true, ite_false, ite_true, zero_add] using
        halasz_prime_power_log_term N n hN hn
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have htail := Chebyshev.psi_sub_theta_le hNr
  have hsq := halasz_log_sq_sqrt N hNr
  calc
    _ ≤ 2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := hsplit
    _ ≤ 2 * (Real.log 4 * N) + (2 * Real.log N / Real.log 2) *
        (2 * Real.sqrt N * Real.log N) := by gcongr
    _ = 2 * (Real.log 4 * N) + (4 / Real.log 2) * (Real.sqrt N * Real.log N ^ 2) := by ring
    _ ≤ 2 * (Real.log 4 * N) + (4 / Real.log 2) * (8 * N) := by gcongr
    _ = _ := by unfold halaszPrimePowerLogConstant; ring

end TwoPointCorrelations

end OAI
end U31_4

section U31_5
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

lemma modFivePsi_nonneg (one : Bool) (x : ℝ) : 0 ≤ modFivePsi one x := by
  apply sum_nonneg
  intro n hn
  unfold modFiveMangoldtWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl

lemma modFivePsi_le_psi (one : Bool) {x y : ℝ} (hxy : x ≤ y) :
    modFivePsi one x ≤ Chebyshev.psi y := by
  rw [modFivePsi, Chebyshev.psi_eq_sum_Icc]
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      unfold modFiveMangoldtWeight
      split_ifs
      · rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.floor_le_floor hxy))
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma modFiveDensity_bounds (one : Bool) : 0 ≤ modFiveDensity one ∧ modFiveDensity one ≤ 1 := by
  cases one <;> norm_num [modFiveDensity]

lemma modFivePsi_bounded_cutoffs (one : Bool) {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) :
    |modFivePsi one x - modFiveDensity one * x| ≤ Chebyshev.psi Y + Y := by
  have hd := modFiveDensity_bounds one
  have hm : 0 ≤ modFiveDensity one * x := mul_nonneg hd.1 hx
  calc
    _ ≤ |modFivePsi one x| + |modFiveDensity one * x| := abs_sub _ _
    _ = modFivePsi one x + modFiveDensity one * x := by
      rw [abs_of_nonneg (modFivePsi_nonneg one x), abs_of_nonneg hm]
    _ ≤ _ := add_le_add (modFivePsi_le_psi one hxy)
      ((mul_le_mul_of_nonneg_right hd.2 hx).trans_eq (one_mul x) |>.trans hxy)

theorem modFiveThetaInput_of_eventual_psi (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ᶠ x : ℝ in atTop, ∀ one : Bool,
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ModFiveThetaInput := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  let Y := max 2 X
  let M := Chebyshev.psi Y + Y
  let K := M * Real.exp (c * Real.sqrt (Real.log Y))
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hM : 0 ≤ M := add_nonneg (Chebyshev.psi_nonneg _) (by dsimp [Y]; positivity)
  have hK : 0 ≤ K := mul_nonneg hM (Real.exp_pos _).le
  apply modFiveThetaInput_of_psi c (max C K) hc (hC.trans (le_max_left _ _))
  intro one x hx
  by_cases hlarge : Y ≤ x
  · exact (hX x ((le_max_right _ _).trans hlarge) one).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C K)
        (by linarith)) (Real.exp_pos _).le)
  · have hxy : x ≤ Y := (lt_of_not_ge hlarge).le
    have hnorm := modFivePsi_bounded_cutoffs one (by linarith) hxy
    have hroot : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log Y) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy)
    have hexp : Real.exp (-c * Real.sqrt (Real.log Y)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le))
    have hprod : 1 ≤ Real.exp (c * Real.sqrt (Real.log Y)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      calc
        1 = Real.exp (c * Real.sqrt (Real.log Y)) *
            Real.exp (-c * Real.sqrt (Real.log Y)) := by rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have hm : M ≤ K * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hh := mul_le_mul_of_nonneg_left hprod hM
      simpa only [mul_one, K, mul_assoc] using hh
    apply hnorm.trans (hm.trans ?_)
    calc
      K * Real.exp (-c * Real.sqrt (Real.log x)) ≤
          (K * x) * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (by linarith : 1 ≤ x) hK)
          (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C K) (by linarith)) (Real.exp_pos _).le

end TwoPointCorrelations

end OAI
end U31_5

section U31_6
namespace OAI

namespace TwoPointCorrelations

open Finset Complex HurwitzZeta
open scoped BigOperators Classical

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma sum_zmod_five (f : ZMod 5 → ℂ) :
    (∑ a : ZMod 5, f a) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), sum_singleton]
  ring_nf

lemma modFive_character_four (χ : DirichletCharacter ℂ 5) :
    χ (4 : ZMod 5) = χ (2 : ZMod 5) ^ 2 := by
  rw [← map_pow]
  congr 1

lemma modFive_character_three (χ : DirichletCharacter ℂ 5) :
    χ (3 : ZMod 5) = χ (2 : ZMod 5) ^ 3 := by
  rw [← map_pow]
  congr 1

lemma modFive_character_fourth_pow (χ : DirichletCharacter ℂ 5) :
    χ (2 : ZMod 5) ^ 4 = 1 := by
  rw [← map_pow, show (2 : ZMod 5) ^ 4 = 1 by decide, map_one]

lemma modFive_character_sum_values (χ : DirichletCharacter ℂ 5) :
    (∑ a : ZMod 5, χ a) =
      1 + χ (2 : ZMod 5) + χ (2 : ZMod 5) ^ 3 + χ (2 : ZMod 5) ^ 2 := by
  rw [sum_zmod_five, MulChar.map_zero χ, map_one,
    modFive_character_three, modFive_character_four]
  ring_nf

lemma modFive_nonprincipal_at_two (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (2 : ZMod 5) ≠ 1 := by
  intro heq
  have hzero := χ.sum_eq_zero_of_ne_one hχ
  rw [modFive_character_sum_values, heq] at hzero
  norm_num at hzero

theorem modFive_nonprincipal_parameter (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = Complex.I ∨
      χ (2 : ZMod 5) = -Complex.I := by
  let z := χ (2 : ZMod 5)
  have hz4 : z ^ 4 = 1 := modFive_character_fourth_pow χ
  have hz2 : (z ^ 2) ^ 2 = (1 : ℂ) ^ 2 := by simpa only [← pow_mul, one_pow] using hz4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with h | h
  · have hsq : z ^ 2 = (1 : ℂ) ^ 2 := by simpa only [one_pow] using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact False.elim (modFive_nonprincipal_at_two χ hχ h)
    · exact Or.inl h
  · have hsq : z ^ 2 = Complex.I ^ 2 := by simpa only [Complex.I_sq] using h
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)

noncomputable def modFiveHurwitzCombination (z s : ℂ) : ℂ :=
  (5 : ℂ) ^ (-s) *
    (hurwitzZeta (ZMod.toAddCircle (1 : ZMod 5)) s +
      z * hurwitzZeta (ZMod.toAddCircle (2 : ZMod 5)) s +
      z ^ 3 * hurwitzZeta (ZMod.toAddCircle (3 : ZMod 5)) s +
      z ^ 2 * hurwitzZeta (ZMod.toAddCircle (4 : ZMod 5)) s)

theorem modFive_LFunction_eq (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    DirichletCharacter.LFunction χ s =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) s := by
  unfold DirichletCharacter.LFunction ZMod.LFunction modFiveHurwitzCombination
  rw [sum_zmod_five]
  rw [MulChar.map_zero χ, map_one, modFive_character_three, modFive_character_four]
  ring_nf

noncomputable def modFiveMangoldtTwist (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  χ (n : ZMod 5) * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma modFiveTwistedPsi_eq (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    modFiveTwistedPsi χ x = ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
  unfold modFiveTwistedPsi modFiveMangoldtTwist
  exact sum_congr rfl fun n _ => mul_comm _ _

theorem modFive_twisted_LSeries_eq (χ : DirichletCharacter ℂ 5) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (modFiveMangoldtTwist χ) s =
      -deriv (modFiveHurwitzCombination (χ (2 : ZMod 5))) s /
        modFiveHurwitzCombination (χ (2 : ZMod 5)) s := by
  have heq : DirichletCharacter.LFunction χ =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) := funext (modFive_LFunction_eq χ)
  rw [← heq, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

theorem modFive_nonprincipal_differentiable (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) :
    Differentiable ℂ (modFiveHurwitzCombination (χ (2 : ZMod 5))) := by
  have heq : DirichletCharacter.LFunction χ =
      modFiveHurwitzCombination (χ (2 : ZMod 5)) := funext (modFive_LFunction_eq χ)
  rw [← heq]
  exact DirichletCharacter.differentiable_LFunction hχ

theorem modFive_nonprincipal_nonzero (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    modFiveHurwitzCombination (χ (2 : ZMod 5)) s ≠ 0 := by
  rw [← modFive_LFunction_eq]
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs

end TwoPointCorrelations

end OAI
end U31_6

section U31_7
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

theorem halasz_equal_moment_bound {k a b : ℕ} (ha : 0<a) (hb : 0<b)
    (F G : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (he : (∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k) =
      ∫ x, ‖G x‖^(a+b) ∂halaszVinogradovHaar k) :
    (∫ x, ‖F x‖^a * ‖G x‖^b ∂halaszVinogradovHaar k) ≤
      ∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k := by
  let θ : ℝ := a/(a+b)
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hb0 : (0:ℝ)<b := by exact_mod_cast hb
  have hab0 : (0:ℝ)<a+b := by positivity
  have hθ0 : 0<θ := div_pos ha0 hab0
  have hθ1 : θ<1 := (div_lt_one hab0).mpr (by linarith)
  have hpowF (x : Fin k → AddCircle (1:ℝ)) : (‖F x‖^(a+b))^θ=‖F x‖^a := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*θ=a := by
      dsimp [θ]
      push_cast
      field_simp
    rw [hbal,Real.rpow_natCast]
  have hpowG (x : Fin k → AddCircle (1:ℝ)) : (‖G x‖^(a+b))^(1-θ)=‖G x‖^b := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*(1-θ)=b := by
      dsimp [θ]
      push_cast
      field_simp
      ring
    rw [hbal,Real.rpow_natCast]
  have h := halasz_torus_geometric_mean (fun x => ‖F x‖^(a+b))
    (fun x => ‖G x‖^(a+b)) (hF.norm.pow _) (hG.norm.pow _)
    (fun _ => by positivity) (fun _ => by positivity) hθ0 hθ1
  simp_rw [hpowF,hpowG] at h
  rw [← he] at h
  have hJ : 0≤∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k :=
    integral_nonneg (fun _ => by positivity)
  exact h.trans (by simpa only [add_sub_cancel,Real.rpow_one] using
    Real.le_rpow_add hJ θ (1-θ))

end TwoPointCorrelations

end OAI
end U31_7

section U31_8
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

theorem halasz_holder_integer_power {d k : ℕ} (hk : 2≤k)
    (A B : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hA : Continuous A) (hB : Continuous B)
    (hA0 : ∀ x, 0≤A x) (hB0 : ∀ x, 0≤B x) :
    (∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ)) ∂halaszVinogradovHaar d)^k ≤
      (∫ x, A x ∂halaszVinogradovHaar d)^(k-1) *
        (∫ x, B x ∂halaszVinogradovHaar d) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have hk1 : (1:ℝ)<k := by exact_mod_cast (by omega : 1<k)
  have hθ0 : 0<1-1/(k:ℝ) := by
    have : 1/(k:ℝ)<1 := (div_lt_one hk0).mpr hk1
    linarith
  have hθ1 : 1-1/(k:ℝ)<1 := by
    have := one_div_pos.mpr hk0
    linarith
  have h := halasz_torus_geometric_mean A B hA hB hA0 hB0 hθ0 hθ1
  simp only [sub_sub_cancel] at h
  have hI : 0≤∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ))
      ∂halaszVinogradovHaar d := integral_nonneg (fun x =>
    mul_nonneg (Real.rpow_nonneg (hA0 x) _) (Real.rpow_nonneg (hB0 x) _))
  have hAI : 0≤∫ x, A x ∂halaszVinogradovHaar d := integral_nonneg hA0
  have hBI : 0≤∫ x, B x ∂halaszVinogradovHaar d := integral_nonneg hB0
  have hexp : (1-1/(k:ℝ))*(k:ℝ)=((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤k)]
    push_cast
    field_simp
  have hpow := pow_le_pow_left₀ hI h k
  rw [mul_pow,← Real.rpow_mul_natCast hAI,← Real.rpow_mul_natCast hBI,
    hexp,one_div_mul_cancel hk0.ne',Real.rpow_natCast,Real.rpow_one] at hpow
  exact hpow

lemma halasz_collision_power_absorb {k : ℕ} (hk : 1≤k)
    {A B C : ℝ} (hA : 0<A)
    (h : A^k ≤ C^k*A^(k-1)*B) : A≤C^k*B := by
  have hp : 0<A^(k-1) := pow_pos hA _
  apply le_of_mul_le_mul_right _ hp
  calc
    A*A^(k-1) = A^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ C^k*A^(k-1)*B := h
    _ = (C^k*B)*A^(k-1) := by ring

end TwoPointCorrelations

end OAI
end U31_8

section U31_9
namespace OAI

namespace TwoPointCorrelations

open Finset Polynomial
open scoped Classical

def halaszNatPowerFrequency {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℕ :=
  fun j => ∑ i, ((x i).val+1)^(j.val+1)

def halaszLongShortFrequency {s k N Q : ℕ} (p q : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => halaszNatPowerFrequency k x.1 j +
    (p*q)^(j.val+1)*halaszNatPowerFrequency k x.2 j

def halaszLongResidues {s k N Q : ℕ} (p r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ZMod (p^(r+1)) :=
  fun i => ((x.1 i).val+1:ℕ)

lemma halasz_long_short_congruence {s k N Q : ℕ} (p q r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) (j : Fin k) :
    (∑ i, ((X^(j.val+1) : (ZMod (p^(r+1)))[X]).eval
      (halaszLongResidues p r x i))).val % p^(min (j.val+1) (r+1)) =
        halaszLongShortFrequency p q x j % p^(min (j.val+1) (r+1)) := by
  have hcast : (∑ i, ((X^(j.val+1) : (ZMod (p^(r+1)))[X]).eval
      (halaszLongResidues p r x i))) =
      (halaszNatPowerFrequency k x.1 j : ZMod (p^(r+1))) := by
    simp only [eval_pow,eval_X,halaszLongResidues,halaszNatPowerFrequency,
      Nat.cast_sum,Nat.cast_pow]
  rw [hcast,ZMod.val_natCast,Nat.mod_mod_of_dvd _
    (pow_dvd_pow p (Nat.min_le_right _ _))]
  have hd : p^(min (j.val+1) (r+1)) ∣
      (p*q)^(j.val+1)*halaszNatPowerFrequency k x.2 j := by
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow p (Nat.min_le_left _ _)).trans
      (by rw [mul_pow]; exact dvd_mul_right _ _)
  simp only [halaszLongShortFrequency,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd, add_zero,Nat.mod_mod]

theorem halasz_long_short_congruence_energy {s k N Q p r : ℕ} [Fact p.Prime]
    (hkp : k<p) (hrk : r+1≤k) (q : ℕ)
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszLongShortFrequency p q) ≤
      (k^k*p^((r+1)*r/2)) * halaszFiberEnergy F
        (fun x => (halaszLongShortFrequency p q x,halaszLongResidues p r x)) := by
  apply halasz_mixed_congruence_energy_triangular hkp hrk
    (fun j => X^(j.val+1))
  · intro j
    exact natDegree_X_pow_le _
  · intro j
    simp
  · intro x hx
    simpa only [halaszLongResidues,map_natCast] using hF x hx
  · exact fun x _ j => halasz_long_short_congruence p q r x j

end TwoPointCorrelations

end OAI
end U31_9

section U31_10
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtFactoredUpTo (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n ∈ Nat.factoredNumbers P)

lemma mrtFactoredUpTo_pos (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N) : 0 < d :=
  (mem_Icc.mp (mem_filter.mp hd).1).1

lemma mrtFactoredUpTo_divisor_closed (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N)
    {e : ℕ} (he : 0 < e) (hed : e ∣ d) : e ∈ mrtFactoredUpTo P N := by
  obtain ⟨hdN, hdP⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨he, (Nat.le_of_dvd (mem_Icc.mp hdN).1 hed).trans (mem_Icc.mp hdN).2⟩,
    Nat.mem_factoredNumbers_of_dvd hdP hed⟩

lemma mrt_reciprocal_prime_power_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => (1 : ℝ) / (p ^ k : ℕ)) (1 - (1 : ℝ) / p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  simpa only [Nat.cast_pow, one_div, inv_pow] using
    hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹) hi

lemma mrt_reciprocal_prime_power_norm {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖(1 : ℝ) / (p ^ k : ℕ)‖) := by
  have he (k : ℕ) : ‖(1 : ℝ) / (p ^ k : ℕ)‖ = 1 / (p ^ k : ℕ) :=
    Real.norm_of_nonneg (by positivity)
  simpa only [he] using (mrt_reciprocal_prime_power_series hp).summable

lemma mrt_factored_reciprocal_series (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    HasSum (fun n : Nat.factoredNumbers P => (1 : ℝ) / (n.val : ℕ))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) := by
  have h1 : (1 : ℝ) / (1 : ℕ) = 1 := by norm_num
  have hm {m n : ℕ} (_h : m.Coprime n) :
      (1 : ℝ) / (m * n : ℕ) = (1 / (m : ℝ)) * (1 / (n : ℝ)) := by
    simp only [Nat.cast_mul, one_div, mul_inv_rev]
    ring
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (1 : ℝ) / n) h1 (fun {_ _} h => hm h)
    (fun {_} h => mrt_reciprocal_prime_power_norm h) P
  have hf : P.filter Nat.Prime = P := filter_true_of_mem hP
  rw [hf] at he
  have hprod : (∏ p ∈ P, ∑' k : ℕ, (1 : ℝ) / (p ^ k : ℕ)) =
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_congr rfl (fun p hp => (mrt_reciprocal_prime_power_series (hP p hp)).tsum_eq)
  exact hprod ▸ he

theorem mrt_factored_reciprocal_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ d ∈ mrtFactoredUpTo P N, 1 / (d : ℝ)) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
  have hi : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) :=
    (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P)
      (f := fun n : ℕ => (1 : ℝ) / n)).mp (mrt_factored_reciprocal_series P hP)
  rw [← hi.tsum_eq]
  calc
    _ = ∑ d ∈ mrtFactoredUpTo P N,
        (Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n) d := by
      apply sum_congr rfl
      intro d hd
      exact (Set.indicator_of_mem (mem_filter.mp hd).2 (fun n : ℕ => (1 : ℝ) / n)).symm
    _ ≤ _ := hi.summable.sum_le_tsum _ (fun d _ =>
      Set.indicator_nonneg (fun n _ => by positivity) d)

theorem mrt_factored_divisor_second_moment (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N,
      (((mrtFactoredUpTo P N).filter (fun d => d ∣ n)).card : ℝ) ^ 2) ≤
      (N : ℝ) * (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  apply (mrt_divisor_count_second_moment (mrtFactoredUpTo P N)
    (fun _ hd => mrtFactoredUpTo_pos P N hd)
    (fun _ hd _ he hed => mrtFactoredUpTo_divisor_closed P N hd he hed) N).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
    (mrt_factored_reciprocal_sum P hP N) 3

lemma mrt_prime_reciprocal_euler_bound {p : ℕ} (hp : p.Prime) :
    (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hnon : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hhalf : (1 : ℝ) / p ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp2
  have hz : ‖(((1 : ℝ) / p : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon] using hhalf
  have he := mrt_local_euler_bound hz
  have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
  have hn : ‖(1 - (((1 : ℝ) / p : ℝ) : ℂ))⁻¹‖ = (1 - (1 : ℝ) / p)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (1 - (1 : ℝ) / p)⁻¹)]
  simpa only [hn, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnon] using he

theorem mrt_factored_divisor_exponential_moment (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N,
      (((mrtFactoredUpTo P N).filter (fun d => d ∣ n)).card : ℝ) ^ 2) ≤
      (N : ℝ) * Real.exp (3 * ∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
  apply (mrt_factored_divisor_second_moment P hP N).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  have hprod : (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ≤
      Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact mrt_prime_reciprocal_euler_bound (hP p hp)
  have hn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2))) ^ 3 :=
      pow_le_pow_left₀ hn hprod 3
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

end TwoPointCorrelations

end OAI
end U31_10

section U31_11
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtWeightedRamareCoefficient (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := F n * ((∑ p ∈ P, mrtRamareWeight P n p : ℝ) : ℂ)

noncomputable def mrtCoarsePolynomial (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial (Ioc 0 (4 * N))
    (fun n => F n * (mrtCoarseRamareWeight P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t

noncomputable def mrtCoarseBoundaryPolynomial (P : Finset ℕ) (L : ℕ → ℝ)
    (N : ℕ) (δ : ℝ) (F : ℕ → ℂ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial (mrtBoundarySet N δ)
    (fun n => F n * (mrtCoarseBoundaryCoefficient P L N n : ℂ) / (n : ℂ))
    (fun n => -Real.log (n : ℝ)) t

lemma mrt_dyadic_polynomial_extend (b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial b N t =
      mrtExponentialPolynomial (Ioc 0 (4 * N))
        (fun n => (if N < n ∧ n ≤ 2 * N then b n else 0) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  calc
    _ = ∑ n ∈ Ioc N (2 * N),
        ((if N < n ∧ n ≤ 2 * N then b n else 0) / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n hn
      rw [ite_eq_left (mem_Ioc.mp hn)]
    _ = _ := by
      apply sum_subset
      · intro n hn
        have hn' := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n _ hn
        simp only [mem_Ioc] at hn
        rw [ite_eq_right hn, zero_div, zero_mul]

theorem mrt_coarse_boundary_identity (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    mrtDyadicPolynomial (mrtWeightedRamareCoefficient P F) N t -
        mrtCoarsePolynomial P L N F t =
      mrtCoarseBoundaryPolynomial P L N δ F t := by
  rw [mrt_dyadic_polynomial_extend]
  unfold mrtCoarsePolynomial mrtCoarseBoundaryPolynomial mrtExponentialPolynomial
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ioc 0 (4 * N),
        (F n * (mrtCoarseBoundaryCoefficient P L N n : ℂ) / (n : ℂ)) *
          Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
      apply sum_congr rfl
      intro n _
      unfold mrtWeightedRamareCoefficient mrtCoarseBoundaryCoefficient
      by_cases hn : N < n ∧ n ≤ 2 * N
      · simp only [ite_eq_left hn, Complex.ofReal_sub]
        ring
      · simp only [ite_eq_right hn, Complex.ofReal_sub, Complex.ofReal_zero]
        ring
    _ = _ := by
      symm
      apply sum_subset
      · intro n hn
        obtain ⟨hn1, hn2⟩ := mrt_boundary_range hN hδ2 hn
        exact mem_Ioc.mpr ⟨by omega, hn2⟩
      · intro n _ hn
        dsimp only
        rw [mrt_coarse_boundary_support P L N n hδ hL hn,
          Complex.ofReal_zero, mul_zero, zero_div, zero_mul]

lemma mrt_coarse_boundary_coefficient_norm (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) (N : ℕ)
    (F : ℕ → ℂ) (hF : OneBounded F) {n : ℕ} (hn : 0 < n) :
    ‖F n * (mrtCoarseBoundaryCoefficient P L N n : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (hF n hn) (mrt_coarse_boundary_abs P hP L N n)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem mrt_coarse_boundary_mean (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtCoarseBoundaryPolynomial P L N δ F t‖ ^ 2) ≤
      96 * Real.exp 1 * (T / (N : ℝ) + 1) * (δ - 1) := by
  apply mrt_boundary_mean_square
    (fun n => F n * (mrtCoarseBoundaryCoefficient P L N n : ℂ)) hN hδ hδ2 _ hT
  intro n hn
  exact mrt_coarse_boundary_coefficient_norm P hP L N F hF
    (hN.trans (mrt_boundary_range hN hδ2 hn).1)

lemma mrt_weighted_ramare_sum (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then
      F n / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0) =
      mrtWeightedRamareCoefficient P F n := by
  unfold mrtWeightedRamareCoefficient
  rw [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  unfold mrtRamareWeight
  by_cases hp : p ∣ n
  · simp only [hp, ite_true, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  · simp only [hp, ite_false, Complex.ofReal_zero, mul_zero]

noncomputable def mrtSupportedCoefficient (P : Finset ℕ) (F : ℕ → ℂ)
    (n : ℕ) : ℂ := if finitePrimeDivisorCount P n = 0 then 0 else F n

lemma mrt_supported_ramare_split (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    mrtSupportedCoefficient P F n =
      mrtRamareCorrection P F n + mrtWeightedRamareCoefficient P F n := by
  unfold mrtSupportedCoefficient mrtRamareCorrection
  rw [mrt_weighted_ramare_sum]
  ring

lemma mrt_dyadic_polynomial_add (a b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial (fun n => a n + b n) N t =
      mrtDyadicPolynomial a N t + mrtDyadicPolynomial b N t := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  simp only [add_div, add_mul, sum_add_distrib]

theorem mrt_coarse_error_identity (P : Finset ℕ) (L : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (t : ℝ) :
    mrtDyadicPolynomial (mrtSupportedCoefficient P F) N t -
        mrtCoarsePolynomial P L N F t =
      mrtDyadicPolynomial (mrtRamareCorrection P F) N t +
        mrtCoarseBoundaryPolynomial P L N δ F t := by
  have hs : mrtSupportedCoefficient P F =
      fun n => mrtRamareCorrection P F n + mrtWeightedRamareCoefficient P F n :=
    funext (mrt_supported_ramare_split P F)
  rw [hs, mrt_dyadic_polynomial_add]
  rw [← mrt_coarse_boundary_identity P L hN hδ hδ2 hL F t]
  ring

theorem mrt_coarse_error_mean_square (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, L p ≤ p ∧ (p : ℝ) ≤ δ * L p)
    (F : ℕ → ℂ) (hF : OneBounded F) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtSupportedCoefficient P F) N t -
      mrtCoarsePolynomial P L N F t‖ ^ 2) ≤
      192 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) := by
  let A := mrtDyadicPolynomial (mrtRamareCorrection P F) N
  let B := mrtCoarseBoundaryPolynomial P L N δ F
  have hA : Continuous A := mrtExponentialPolynomial_continuous _ _ _
  have hB : Continuous B := mrtExponentialPolynomial_continuous _ _ _
  have ha : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume (-T) T :=
    (hA.norm.pow 2).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => ‖B t‖ ^ 2) volume (-T) T :=
    (hB.norm.pow 2).intervalIntegrable _ _
  have hab : IntervalIntegrable (fun t => ‖A t + B t‖ ^ 2) volume (-T) T :=
    ((hA.add hB).norm.pow 2).intervalIntegrable _ _
  have hmajor : (∫ t in -T..T, ‖A t + B t‖ ^ 2) ≤
      2 * (∫ t in -T..T, ‖A t‖ ^ 2) + 2 * (∫ t in -T..T, ‖B t‖ ^ 2) := by
    calc
      _ ≤ ∫ t in -T..T, (2 * ‖A t‖ ^ 2 + 2 * ‖B t‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hab
          ((ha.const_mul 2).add (hb.const_mul 2))
        intro t _
        have hh := norm_add_le (A t) (B t)
        nlinarith [sq_nonneg (‖A t‖ - ‖B t‖), norm_nonneg (A t + B t),
          norm_nonneg (A t), norm_nonneg (B t)]
      _ = _ := by
        rw [intervalIntegral.integral_add (ha.const_mul 2) (hb.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [mrt_coarse_error_identity P L hN hδ hδ2 hL F]
  change (∫ t in -T..T, ‖A t + B t‖ ^ 2) ≤ _
  apply hmajor.trans
  have hma := mrt_ramare_correction_mean_square P hP F hF hN hT
  have hmb := mrt_coarse_boundary_mean P hP L hN hδ hδ2 F hF hT
  change (∫ t in -T..T, ‖A t‖ ^ 2) ≤ _ at hma
  change (∫ t in -T..T, ‖B t‖ ^ 2) ≤ _ at hmb
  have hc : 0 ≤ Real.exp 1 * (T / (N : ℝ) + 1) := by positivity
  have hs : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
      (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
  nlinarith

end TwoPointCorrelations

end OAI
end U31_11

section U31_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszMertensConstant : ℝ := Real.log 4 + 4

lemma halaszMertensConstant_nonneg : 0 ≤ halaszMertensConstant := by
  unfold halaszMertensConstant
  positivity

lemma halasz_prime_prefix_mass {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      halaszMertensConstant := by
  rw [sievePrimesUpTo_eq_Ioc]
  exact Erdos970.Mertens.sum_log_prime_div_eq_log hx

lemma halasz_prime_band_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (mrt_sievePrimesUpTo_mono hPQ)

lemma halasz_prime_band_mertens {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * halaszMertensConstant := by
  rw [halasz_prime_band_mass hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [halasz_prime_prefix_mass hP, halasz_prime_prefix_mass (hP.trans hPQ)])

lemma halasz_prime_prefix_mass_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_prefix_mass hx)).2]

lemma halasz_prime_band_mass_le {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_band_mertens hP hPQ)).2]

lemma halasz_upper_half_prime_mass {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ mrtPrimeBand (x / 2) x, Real.log (p : ℝ) / p) ≤
      Real.log 2 + 2 * halaszMertensConstant := by
  have hx0 : 0 < x := by linarith
  have hm := halasz_prime_band_mass_le (P := x / 2) (Q := x)
    (by linarith) (by linarith)
  rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at hm
  linarith

end TwoPointCorrelations

end OAI
end U31_12
