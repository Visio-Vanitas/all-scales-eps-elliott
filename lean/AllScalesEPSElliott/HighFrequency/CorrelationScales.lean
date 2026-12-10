import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Filter Real
noncomputable section

def bandCount (L W : ℝ) : ℕ := ⌊log L / (1200*W)⌋₊

/-- The floor in the band count loses a factor e in exponential decay. -/
theorem eta_at_correlation_scale {κ W u : ℝ} :
    exp (-(bandCount (exp (κ*√u)) W : ℝ)) ≤ exp 1 * exp (-(κ/(1200*W))*√u) := by
  have h := Nat.lt_floor_add_one (log (exp (κ*√u))/(1200*W))
  rw [log_exp] at h
  rw [← exp_add, exp_le_exp]
  unfold bandCount
  rw [log_exp]
  have hid : -(κ/(1200*W))*√u = -(κ*√u/(1200*W)) := by ring
  linarith

/-- Explicit modulus budget in the nonempty-subset centering sum. -/
theorem centering_modulus_scale {L W l : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hl : l ≤ L^(1/100 : ℝ)) :
    l * (2:ℝ)^bandCount L W * exp (bandCount L W) * L^(-(1/20):ℝ) ≤
      exp (-(bandCount L W : ℝ)) := by
  let J := bandCount L W
  have hlog := log_nonneg hL
  have hwpos : 0 < 1200*W := by linarith
  have hJ : (J:ℝ) * (1200*W) ≤ log L :=
    (le_div_iff₀ hwpos).mp (Nat.floor_le (div_nonneg hlog hwpos.le))
  have hJsmall : 12000*(J:ℝ) ≤ log L := by
    nlinarith only [hJ, mul_le_mul_of_nonneg_left hW (show 0 ≤ 1200*(J:ℝ) by positivity)]
  have hb : (2:ℝ)^J ≤ exp J := by
    rw [show (J:ℝ) = (J:ℝ)*1 by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  change l * 2^J * exp J * _ ≤ _
  calc
    _ ≤ L^(1/100:ℝ) * exp J * exp J * L^(-(1/20):ℝ) := by
      gcongr
    _ ≤ _ := by
      rw [rpow_def_of_pos hLpos, rpow_def_of_pos hLpos, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      change _ ≤ -(J:ℝ)
      linarith only [hJsmall, Nat.cast_nonneg (α:=ℝ) J]

theorem spectral_scale {C W : ℝ} (hC : 0 ≤ C)
    (hCW : C / √W ≤ exp (-6)) (J : ℕ) :
    exp (4*J) / exp (-(J:ℝ)) * (C / √W)^J ≤ exp (-(J:ℝ)) := by
  have h := pow_le_pow_left₀ (div_nonneg hC (sqrt_nonneg W)) hCW J
  calc
    _ ≤ exp (4*J) / exp (-(J:ℝ)) * (exp (-6))^J := by gcongr
    _ = _ := by rw [← exp_sub, ← exp_nat_mul, ← exp_add]; congr 1; ring

/-- The growing modulus and prime cutoff fit all large correlation scales.
The MRT squared-distance term uses the smaller endpoint sqrt X/2. -/
theorem correlation_scale_ranges {κ : ℝ} (hκ : 0 < κ) (hshort : κ ≤ 1/1280) :
    ∀ᶠ u : ℝ in atTop, ∀ l : ℝ, l ≤ exp (4*u^(1/4:ℝ)) →
      l ≤ (exp (κ*√u))^(1/100:ℝ) ∧ u ≤ exp (κ*√u) ∧
      exp (-√u/640) ≤ (exp (κ*√u))^(-2:ℝ) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (400/κ)
  have huE := (tendsto_exp_mul_div_rpow_atTop 2 κ hκ).comp tendsto_sqrt_atTop
  filter_upwards [hlim, huE.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)]
    with u hu hex hpos l hl
  have hp : 0 < u^(1/4:ℝ) := rpow_pos_of_pos hpos _
  have hs : (u^(1/4:ℝ))^2 = √u := by
    rw [← rpow_mul_natCast hpos.le, sqrt_eq_rpow]
    norm_num
  have h400 : 400 ≤ κ*u^(1/4:ℝ) := by
    change 400/κ ≤ u^(1/4:ℝ) at hu
    rw [div_le_iff₀ hκ] at hu
    linarith
  have hx : u ≤ exp (κ*√u) := by
    change 1 ≤ exp (κ*√u) / (√u)^(2:ℝ) at hex
    rw [rpow_two, sq_sqrt hpos.le, one_le_div hpos] at hex
    exact hex
  refine ⟨hl.trans ?_, hx, ?_⟩
  · rw [← exp_mul, exp_le_exp, ← hs]
    nlinarith only [mul_le_mul_of_nonneg_right h400 hp.le]
  · rw [← exp_mul, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hshort (sqrt_nonneg u)]

end
end AllScalesEPSElliott
