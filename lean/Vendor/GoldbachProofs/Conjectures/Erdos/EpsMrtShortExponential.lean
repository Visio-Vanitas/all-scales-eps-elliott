import Conjectures.Erdos.EpsMrtShortExponential.P056
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of `Conjectures.Erdos.EpsMrtShortExponential` (`L-erdos-eps-mrt-short-exponential`).
Ported to v4.36.0 and bridged from `OAI.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem`
(Apache-2.0, https://github.com/openai/math) together with its Apache-2.0 upstream dependencies
from StrongPNT (https://github.com/math-inc/strongpnt) and PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
-/

namespace BridgeCheck

open OAI.TwoPointCorrelations

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h3

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 2 < 10 := by
    nlinarith [Real.exp_pos (1 : ℝ)]
  calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ < Real.log 10 := Real.log_lt_log (Real.exp_pos _) h3

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  calc
    Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h1
    _ = 1 := Real.log_exp 1

private lemma log_le_half_self {x : ℝ} (hx : 10 ≤ x) : Real.log x ≤ x / 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    ring_nf
  linarith [log_two_lt_one]

private lemma one_le_mul_loglog_div_log {H : ℝ} (hH : 10 ≤ H) :
    1 ≤ H * (Real.log (Real.log H) / Real.log H) := by
  have hlogH_gt2 : (2 : ℝ) < Real.log H :=
    lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hH)
  have hlogH_pos : 0 < Real.log H := by linarith
  have hloglog_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log H) :=
    le_of_lt (lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hlogH_gt2.le))
  have hlogH_le : Real.log H ≤ H / 2 := log_le_half_self hH
  have hH0 : 0 < H := by linarith
  rw [mul_div_assoc', one_le_div hlogH_pos]
  nlinarith

private lemma log_le_two_log_floor {x : ℝ} (hx : 10 ≤ x) :
    Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hfl10 : (10 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflR : (10 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl10
  have hfl0 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiv : x / (⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    rw [div_le_iff₀ hfl0]
    nlinarith
  have hlog_eq : Real.log x = Real.log (⌊x⌋₊ : ℝ) + Real.log (x / (⌊x⌋₊ : ℝ)) := by
    rw [← Real.log_mul hfl0.ne' (div_ne_zero hx0.ne' hfl0.ne')]
    congr 1
    field_simp
  have hlog_div : Real.log (x / (⌊x⌋₊ : ℝ)) ≤ Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_le_log (div_pos hx0 hfl0) hdiv
  linarith

private lemma mrtShortError_le_twice {X H : ℝ} (hH : 10 ≤ H) (hHX : H ≤ X) :
    mrtShortError ⌊X⌋₊ ⌊H⌋₊ ≤
      2 * (Real.log (Real.log H) / Real.log H + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
  unfold mrtShortError
  have hX : 10 ≤ X := le_trans hH hHX
  have hHn10 : (10 : ℕ) ≤ ⌊H⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXn10 : (10 : ℕ) ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hHnR : (10 : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hHn10
  have hXnR : (10 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hXn10
  have hHn_le : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le (by linarith)
  have hXn_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hlogHn_gt2 : (2 : ℝ) < Real.log (⌊H⌋₊ : ℝ) :=
    lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hHnR)
  have hlogXn_gt2 : (2 : ℝ) < Real.log (⌊X⌋₊ : ℝ) :=
    lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hXnR)
  have hlogH_pos : 0 < Real.log H :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hH))
  have hlogX_pos : 0 < Real.log X :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hX))
  have hterm1 : Real.log (Real.log (⌊H⌋₊ : ℝ)) / Real.log (⌊H⌋₊ : ℝ) ≤
      2 * (Real.log (Real.log H) / Real.log H) := by
    have hnum : Real.log (Real.log (⌊H⌋₊ : ℝ)) ≤ Real.log (Real.log H) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hHn_le)
    have hnum0 : 0 ≤ Real.log (Real.log H) :=
      Real.log_nonneg (by linarith [Real.log_le_log (by linarith : (0 : ℝ) < (⌊H⌋₊ : ℝ)) hHn_le])
    have hden : Real.log H / 2 ≤ Real.log (⌊H⌋₊ : ℝ) := by linarith [log_le_two_log_floor hH]
    calc
      Real.log (Real.log (⌊H⌋₊ : ℝ)) / Real.log (⌊H⌋₊ : ℝ)
          ≤ Real.log (Real.log H) / Real.log (⌊H⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ Real.log (Real.log H) / (Real.log H / 2) :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hden
      _ = 2 * (Real.log (Real.log H) / Real.log H) := by ring
  have hterm2 : (Real.log (⌊X⌋₊ : ℝ)) ^ (-1 / (700 : ℝ)) ≤
      2 * (1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
    have hden : Real.log X / 2 ≤ Real.log (⌊X⌋₊ : ℝ) := by linarith [log_le_two_log_floor hX]
    have hrpow_pos : 0 < (Real.log (⌊X⌋₊ : ℝ)) ^ (1 / 700 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hrpow_half_pos : 0 < (Real.log X / 2) ^ (1 / 700 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow2 : (2 : ℝ) ^ (1 / 700 : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / 700 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hpow_le : (Real.log X) ^ (1 / 700 : ℝ) / 2 ≤ (Real.log (⌊X⌋₊ : ℝ)) ^ (1 / 700 : ℝ) := by
      calc
        (Real.log X) ^ (1 / 700 : ℝ) / 2
            ≤ (Real.log X) ^ (1 / 700 : ℝ) / (2 : ℝ) ^ (1 / 700 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hlogX_pos.le _)
            (Real.rpow_pos_of_pos (by norm_num) _) hpow2
        _ = (Real.log X / 2) ^ (1 / 700 : ℝ) :=
          (Real.div_rpow hlogX_pos.le (by norm_num) _).symm
        _ ≤ (Real.log (⌊X⌋₊ : ℝ)) ^ (1 / 700 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hden (by norm_num)
    have hneg : (Real.log (⌊X⌋₊ : ℝ)) ^ (-1 / (700 : ℝ)) =
        1 / (Real.log (⌊X⌋₊ : ℝ)) ^ (1 / 700 : ℝ) := by
      rw [show (-1 / (700 : ℝ)) = -(1 / 700 : ℝ) by ring,
        Real.rpow_neg (by linarith), one_div]
      ring
    rw [hneg]
    calc
      1 / (Real.log (⌊X⌋₊ : ℝ)) ^ (1 / 700 : ℝ)
          ≤ 1 / ((Real.log X) ^ (1 / 700 : ℝ) / 2) :=
        one_div_le_one_div_of_le (div_pos (Real.rpow_pos_of_pos hlogX_pos _) (by norm_num)) hpow_le
      _ = 2 * (1 / (Real.log X) ^ (1 / 700 : ℝ)) := by ring
  linarith

private lemma measurable_Icc_norm_sum (w : ℕ → ℂ) (a b : ℝ → ℕ)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x : ℝ => ‖Finset.sum (Finset.Icc (a x) (b x)) w‖) := by
  classical
  intro s _
  have hEq : (fun x : ℝ => ‖Finset.sum (Finset.Icc (a x) (b x)) w‖) ⁻¹' s =
      ⋃ i : ℕ, ⋃ j : ℕ, if ‖Finset.sum (Finset.Icc i j) w‖ ∈ s
        then a ⁻¹' {i} ∩ b ⁻¹' {j} else ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨a x, b x, ?_⟩
      simp [hx]
    · rintro ⟨i, j, hij⟩
      by_cases hmem : ‖Finset.sum (Finset.Icc i j) w‖ ∈ s
      · simp only [hmem, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hij
        rw [hij.1, hij.2]
        exact hmem
      · simp [hmem] at hij
  rw [hEq]
  refine MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => ?_))
  by_cases hmem : ‖Finset.sum (Finset.Icc i j) w‖ ∈ s
  · simp only [hmem, ↓reduceIte]
    exact (ha (MeasurableSet.singleton i)).inter (hb (MeasurableSet.singleton j))
  · simp [hmem]

private lemma measurable_real_short_norm (f : ℕ → ℂ) (H α : ℝ) :
    Measurable (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
      (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖) :=
  measurable_Icc_norm_sum
    (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))
    (fun x : ℝ => max 1 ⌈x⌉₊)
    (fun x : ℝ => ⌊x + H⌋₊)
    (Monotone.measurable (fun _ _ h => max_le_max_left 1 (Nat.ceil_mono h)))
    (Monotone.measurable (fun _ _ h => Nat.floor_mono (add_le_add_left h H)))

private lemma measurable_nat_short_norm (f : ℕ → ℂ) (Hn : ℕ) (α : ℝ) :
    Measurable (fun x : ℝ => ‖shortExponentialSum f Hn α x‖) :=
  measurable_Icc_norm_sum
    (fun n : ℕ => f n * additiveCharacter α n)
    (fun x : ℝ => ⌊x⌋₊ + 1)
    (fun x : ℝ => ⌊x + (Hn : ℝ)⌋₊)
    (Monotone.measurable (fun _ _ h => Nat.add_le_add_right (Nat.floor_mono h) 1))
    (Monotone.measurable (fun _ _ h => Nat.floor_mono (add_le_add_left h (Hn : ℝ))))

private lemma real_short_norm_le (f : ℕ → ℂ) (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
      (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖ ≤
      H + 1 := by
  have h1 : ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
      (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖ ≤
      ((Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊).card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
          ‖f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := le_trans (le_max_left 1 ⌈x⌉₊) (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hf n (by omega)
      _ = ((Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊).card : ℝ) := by simp
  refine h1.trans ?_
  rw [Nat.card_Icc]
  by_cases hle : max 1 ⌈x⌉₊ ≤ ⌊x + H⌋₊ + 1
  · have hcast : ((⌊x + H⌋₊ + 1 - max 1 ⌈x⌉₊ : ℕ) : ℝ) =
        (⌊x + H⌋₊ : ℝ) + 1 - ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hfl : (⌊x + H⌋₊ : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    have hcl : x ≤ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by
      have h1' : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have h2' : (⌈x⌉₊ : ℝ) ≤ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 ⌈x⌉₊
      linarith
    linarith
  · have hzero : ⌊x + H⌋₊ + 1 - max 1 ⌈x⌉₊ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero, Nat.cast_zero]
    linarith

private lemma nat_short_norm_le (f : ℕ → ℂ) (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (Hn : ℕ) (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖shortExponentialSum f Hn α x‖ ≤ (Hn : ℝ) + 1 := by
  unfold shortExponentialSum
  have h1 : ‖∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Hn : ℝ)⌋₊, f n * additiveCharacter α n‖ ≤
      ((Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Hn : ℝ)⌋₊).card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Hn : ℝ)⌋₊, ‖f n * additiveCharacter α n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Hn : ℝ)⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [norm_mul, additiveCharacter, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hf n (by omega)
      _ = ((Finset.Icc (⌊x⌋₊ + 1) ⌊x + (Hn : ℝ)⌋₊).card : ℝ) := by simp
  refine h1.trans ?_
  rw [Nat.card_Icc]
  have hfl : ⌊x + (Hn : ℝ)⌋₊ = ⌊x⌋₊ + Hn := Nat.floor_add_natCast hx Hn
  rw [hfl]
  have hsub : ⌊x⌋₊ + Hn + 1 - (⌊x⌋₊ + 1) = Hn := by omega
  rw [hsub]
  linarith

private lemma real_short_norm_diff_ae (f : ℕ → ℂ) (hf : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (α : ℝ) {x : ℝ} (hx0 : 0 < x)
    (hxnot : x ∉ Set.range ((↑) : ℕ → ℝ)) :
    ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
      (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖shortExponentialSum f ⌊H⌋₊ α x‖ + 1 := by
  have hlo : max 1 ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
    have hfl_lt : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0.le) (fun heq => hxnot ⟨⌊x⌋₊, heq⟩)
    have hx_lt : x < (⌊x⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one x
    have hceil : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (le_of_lt hx_lt)
      · by_contra hlt
        have hle : ⌈x⌉₊ ≤ ⌊x⌋₊ := by omega
        have hxle : x ≤ (⌊x⌋₊ : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hle)
        linarith
    rw [hceil]
    omega
  have hhi_lo : ⌊x + (⌊H⌋₊ : ℝ)⌋₊ ≤ ⌊x + H⌋₊ :=
    Nat.floor_mono (add_le_add_right (Nat.floor_le hH) x)
  have hhi_hi : ⌊x + H⌋₊ ≤ ⌊x + (⌊H⌋₊ : ℝ)⌋₊ + 1 := by
    have hHlt : H < (⌊H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H
    have hle : ⌊x + H⌋₊ ≤ ⌊x + ((⌊H⌋₊ + 1 : ℕ) : ℝ)⌋₊ := by
      apply Nat.floor_mono
      push_cast
      linarith
    rw [Nat.floor_add_natCast hx0.le (⌊H⌋₊ + 1)] at hle
    rw [Nat.floor_add_natCast hx0.le ⌊H⌋₊]
    omega
  have hterm_eq : ∀ n : ℕ,
      f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I) =
      f n * additiveCharacter α n := by
    intro n
    simp [additiveCharacter]
  simp_rw [hterm_eq, hlo]
  unfold shortExponentialSum
  rcases eq_or_lt_of_le hhi_lo with heq | hlt
  · rw [← heq]
    linarith
  · have heq1 : ⌊x + H⌋₊ = ⌊x + (⌊H⌋₊ : ℝ)⌋₊ + 1 := by omega
    rw [heq1]
    have ha_le : ⌊x⌋₊ + 1 ≤ ⌊x + (⌊H⌋₊ : ℝ)⌋₊ + 1 := by
      rw [Nat.floor_add_natCast hx0.le ⌊H⌋₊]
      omega
    rw [Finset.sum_Icc_succ_top ha_le]
    have hlast : ‖f (⌊x + (⌊H⌋₊ : ℝ)⌋₊ + 1) * additiveCharacter α (⌊x + (⌊H⌋₊ : ℝ)⌋₊ + 1)‖ ≤ 1 := by
      rw [norm_mul, additiveCharacter, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hf _ (Nat.succ_pos _)
    exact (norm_add_le _ _).trans (add_le_add_right hlast _)

set_option maxHeartbeats 1600000 in
theorem bridge_from_mrt (hMRT : MRTShortExponentialInput) :
  ∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ α : ℝ,
      let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
      let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
          v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
            (1 - (f p * star (χ (p : ZMod q) *
              Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
      (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
          (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
        (0 : ℝ) X MeasureTheory.volume) ≤
        B * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨2 * C + 3, by linarith, ?_⟩
  intro X H hH hHX f _hf1 hf_bnd hf_mult α
  dsimp only
  set Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
  set S : Set ℝ := {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
    ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
      v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
        (1 - (f p * star (χ (p : ZMod q) *
          Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
  set M : ℝ := sInf S
  have hX10 : 10 ≤ X := le_trans hH hHX
  have hH0 : 0 ≤ H := by linarith
  have hX0 : 0 ≤ X := by linarith
  set Xn : ℕ := ⌊X⌋₊
  set Hn : ℕ := ⌊H⌋₊
  have hHn10 : 10 ≤ Hn := Nat.le_floor (by norm_num; linarith)
  have hHnXn : Hn ≤ Xn := Nat.floor_mono hHX
  have hXn_le : (Xn : ℝ) ≤ X := Nat.floor_le hX0
  have hHn_le : (Hn : ℝ) ≤ H := Nat.floor_le hH0
  have hX_lt : X < (Xn : ℝ) + 1 := Nat.lt_floor_add_one X
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro v ⟨q, _hq, _hqQ, χ, t, _ht, rfl⟩
    apply Finset.sum_nonneg
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    apply div_nonneg
    · have hnorm : ‖f p * star (χ (p : ZMod q) *
          Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (mul_le_mul (hf_bnd p hp_prime.pos) (χ.norm_le_one _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm)
    · positivity
  have hQ_le : mrtModulusCutoff Xn Hn ≤ Q := by
    unfold mrtModulusCutoff
    have hHnR : (10 : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hHn10
    have hXnR : (10 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast (le_trans hHn10 hHnXn)
    have hlogXn0 : 0 ≤ Real.log (Xn : ℝ) := Real.log_nonneg (by linarith)
    have hlogHn0 : 0 ≤ Real.log (Hn : ℝ) := Real.log_nonneg (by linarith)
    exact min_le_min
      (Real.rpow_le_rpow hlogXn0 (Real.log_le_log (by linarith) hXn_le) (by norm_num))
      (pow_le_pow_left₀ hlogHn0 (Real.log_le_log (by linarith) hHn_le) 5)
  have hM_lb : MRTDistanceLowerBound f Xn Hn M := by
    intro q hq hqcut χ t ht
    apply csInf_le hS_bdd
    refine ⟨q, hq, hqcut.trans hQ_le, χ, t, ht.trans hXn_le, ?_⟩
    rfl
  have hmrt := hbound Xn Hn hHn10 hHnXn f hf_mult hf_bnd M hM_lb α
  let g : ℝ → ℝ := fun x => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
    (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖
  let h : ℝ → ℝ := fun x => ‖shortExponentialSum f Hn α x‖
  have hg_int_0X : IntervalIntegrable g MeasureTheory.volume (0 : ℝ) X := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX0]
    have hvol : MeasureTheory.volume (Set.Ioc (0 : ℝ) X) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    refine (MeasureTheory.integrableOn_const (C := H + 1) (hs := hvol)).mono'
      (measurable_real_short_norm f H α).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact real_short_norm_le f hf_bnd hH0 α hx.1.le
  have hg_int_0Xn : IntervalIntegrable g MeasureTheory.volume (0 : ℝ) (Xn : ℝ) :=
    hg_int_0X.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg Xn, hXn_le⟩)))
  have hg_int_XnX : IntervalIntegrable g MeasureTheory.volume (Xn : ℝ) X :=
    hg_int_0X.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg Xn, hXn_le⟩)))
  have hh_int_0Xn : IntervalIntegrable h MeasureTheory.volume (0 : ℝ) (Xn : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg Xn)]
    have hvol : MeasureTheory.volume (Set.Ioc (0 : ℝ) (Xn : ℝ)) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    refine (MeasureTheory.integrableOn_const (C := (Hn : ℝ) + 1) (hs := hvol)).mono'
      (measurable_nat_short_norm f Hn α).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact nat_short_norm_le f hf_bnd Hn α hx.1.le
  have hsplit : (∫ x in (0 : ℝ)..X, g x) =
      (∫ x in (0 : ℝ)..(Xn : ℝ), g x) + (∫ x in (Xn : ℝ)..X, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals hg_int_0Xn hg_int_XnX).symm
  have hmain_le : (∫ x in (0 : ℝ)..(Xn : ℝ), g x) ≤
      shortExponentialIntegral f Xn Hn α + (Xn : ℝ) := by
    have hconst : (∫ _x in (0 : ℝ)..(Xn : ℝ), (1 : ℝ)) = (Xn : ℝ) := by simp
    have hsum_eq : shortExponentialIntegral f Xn Hn α + (Xn : ℝ) =
        ∫ x in (0 : ℝ)..(Xn : ℝ), (h x + 1) := by
      rw [intervalIntegral.integral_add hh_int_0Xn intervalIntegrable_const, hconst]
      rfl
    rw [hsum_eq, intervalIntegral.integral_of_le (Nat.cast_nonneg Xn),
      intervalIntegral.integral_of_le (Nat.cast_nonneg Xn)]
    apply MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg Xn)).mp hg_int_0Xn)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg Xn)).mp
        (hh_int_0Xn.add intervalIntegrable_const))
    have hnot_nat : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (Xn : ℝ)),
        x ∉ Set.range ((↑) : ℕ → ℝ) := by
      have hnull : MeasureTheory.volume (Set.range ((↑) : ℕ → ℝ)) = 0 :=
        (Set.countable_range _).measure_zero MeasureTheory.volume
      exact MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by
        convert hnull using 2; ext a; simp))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hnot_nat] with x hx hnn
    exact real_short_norm_diff_ae f hf_bnd hH0 α hx.1 hnn
  have htail_le : (∫ x in (Xn : ℝ)..X, g x) ≤ H + 1 := by
    have hle_const : (∫ x in (Xn : ℝ)..X, g x) ≤ ∫ _x in (Xn : ℝ)..X, (H + 1) := by
      apply intervalIntegral.integral_mono_on hXn_le hg_int_XnX intervalIntegrable_const
      intro x hx
      exact real_short_norm_le f hf_bnd hH0 α (le_trans (Nat.cast_nonneg Xn) hx.1)
    have hc : (∫ _x in (Xn : ℝ)..X, (H + 1)) = (X - (Xn : ℝ)) * (H + 1) := by
      simp [smul_eq_mul]; ring
    rw [hc] at hle_const
    nlinarith
  have herr_le : (Xn : ℝ) + (H + 1) ≤ 3 * H * X * (Real.log (Real.log H) / Real.log H) := by
    have h3 : (Xn : ℝ) + (H + 1) ≤ 3 * X := by linarith
    have h1 := one_le_mul_loglog_div_log hH
    have h3x : 3 * X ≤ 3 * X * (H * (Real.log (Real.log H) / Real.log H)) := by nlinarith
    linarith
  have hmrt_scaled : shortExponentialIntegral f Xn Hn α ≤
      2 * C * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
        1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
    have hE := mrtShortError_le_twice hH hHX
    have hHnXn_le : (Hn : ℝ) * (Xn : ℝ) ≤ H * X :=
      mul_le_mul hHn_le hXn_le (Nat.cast_nonneg Xn) hH0
    have hpos_rhs : 0 ≤ Real.exp (-M / 20) + mrtShortError Xn Hn := by
      unfold mrtShortError
      have hlogHn_gt2 : (2 : ℝ) < Real.log (Hn : ℝ) :=
        lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) (by exact_mod_cast hHn10))
      have hlogXn_gt2 : (2 : ℝ) < Real.log (Xn : ℝ) :=
        lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) (by exact_mod_cast le_trans hHn10 hHnXn))
      have h1 : 0 ≤ Real.log (Real.log (Hn : ℝ)) / Real.log (Hn : ℝ) :=
        div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      have h2 : 0 ≤ (Real.log (Xn : ℝ)) ^ (-1 / (700 : ℝ)) :=
        Real.rpow_nonneg (by linarith) _
      linarith [Real.exp_pos (-M / 20)]
    have hstep1 : C * (Hn : ℝ) * (Xn : ℝ) * (Real.exp (-M / 20) + mrtShortError Xn Hn) ≤
        C * H * X * (Real.exp (-M / 20) + mrtShortError Xn Hn) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHnXn_le hC.le) hpos_rhs
      linarith
    have hstep2 : Real.exp (-M / 20) + mrtShortError Xn Hn ≤
        2 * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
      linarith [Real.exp_pos (-M / 20)]
    have hstep3 : C * H * X * (Real.exp (-M / 20) + mrtShortError Xn Hn) ≤
        C * H * X * (2 * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ))) :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    linarith
  have hlogX_pos : 0 < Real.log X :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_ten_gt_two (Real.log_le_log (by norm_num) hX10))
  have hinv_pos : 0 ≤ 1 / (Real.log X) ^ (1 / 700 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hlogX_pos.le _)
  have hcomb : (∫ x in (0 : ℝ)..X, g x) ≤
      (2 * C + 3) * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
        1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
    have hHX0 : 0 ≤ 3 * H * X := by positivity
    have h3extra : 3 * H * X * (Real.log (Real.log H) / Real.log H) ≤
        3 * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
          1 / (Real.log X) ^ (1 / 700 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-M / 20)]) hHX0
    linarith
  exact hcomb

end BridgeCheck

theorem Conjectures.Erdos.EpsMrtShortExponential : (∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  ∀ α : ℝ,
    let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
    let M : ℝ := sInf {v : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
      ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ X ∧
        v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
          (1 - (f p * star (χ (p : ZMod q) *
            Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
    (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
        (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
      (0 : ℝ) X MeasureTheory.volume) ≤
      B * H * X * (Real.exp (-M / 20) + Real.log (Real.log H) / Real.log H +
        1 / (Real.log X) ^ (1 / 700 : ℝ))) :=
  BridgeCheck.bridge_from_mrt OAI.TwoPointCorrelations.mrtShortExponentialInput
