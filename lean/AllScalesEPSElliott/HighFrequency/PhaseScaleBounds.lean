import AllScalesEPSElliott.HighFrequency.PrimeMassScales
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Real Filter
noncomputable section

theorem exp_rpow_at_scale (u a : ℝ) :
    exp ((log (epsScale u)) ^ a) = epsScale (a*u) := by
  simp [epsScale, ← exp_mul, mul_comm]

/-- Place both cancellation bands below X/2 while excluding divisors of
all admissible character moduli below the small-height band. -/
theorem phase_scale_cutoffs :
    ∀ᶠ u : ℝ in atTop,
      epsScale ((7/8)*u) ≤ epsScale u / 2 ∧
      u < epsScale ((1/8)*u) ∧
      (log (2 * (epsScale u)^2)) ^ (1/125 : ℝ) < epsScale ((1/8)*u) ∧
      exp (-(1/4)*u) ≤ u ^ (-(1/2) : ℝ) := by
  have h₁ := (tendsto_exp_mul_div_rpow_atTop 1 (1/8) (by norm_num)).eventually_ge_atTop 3
  have h₂ := (tendsto_exp_mul_div_rpow_atTop (1/2) (1/4) (by norm_num)).eventually_ge_atTop 1
  filter_upwards [h₁, h₂, eventually_ge_atTop (16 : ℝ)] with u h₁ h₂ hu
  have hpos : 0 < u := by linarith
  have h18 : 3*u ≤ exp ((1/8)*u) := by
    simpa [rpow_one, le_div_iff₀ hpos] using h₁
  have hmid : 1 ≤ exp ((7/8)*u) := one_le_exp (by positivity)
  have he : 2 * exp ((7/8)*u) ≤ exp u := by
    calc
      _ ≤ exp ((1/8)*u) * exp ((7/8)*u) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ = exp u := by rw [← exp_add]; congr 1; ring
  have hlog : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu1 := Real.add_one_le_exp u
  have hlogX : log (2 * (epsScale u)^2) = log 2 + 2 * exp u := by
    rw [epsScale, log_mul (by norm_num) (by positivity), log_pow, log_exp]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), epsScale, ← Real.exp_log (by norm_num : (0:ℝ)<2),
      ← exp_add, epsScale, exp_le_exp]
    linarith
  · exact lt_trans (by linarith : u < exp ((1/8)*u))
      (by unfold epsScale; linarith [add_one_le_exp (exp ((1/8)*u))])
  · have hbase : 1 ≤ log 2 + 2*exp u := by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    rw [hlogX]
    apply lt_of_le_of_lt (Real.rpow_le_self_of_one_le hbase (by norm_num))
    have h3 : 3 ≤ exp (2:ℝ) := by linarith [add_one_le_exp (2:ℝ)]
    calc
      _ ≤ exp u * exp 2 := by nlinarith only [hlog, hu1, hu, mul_le_mul_of_nonneg_left h3 (exp_nonneg u)]
      _ = exp (u+2) := (exp_add ..).symm
      _ < _ := exp_lt_exp.mpr (by linarith)
  · rw [neg_mul, exp_neg, rpow_neg hpos.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mp h₂

end
end AllScalesEPSElliott
