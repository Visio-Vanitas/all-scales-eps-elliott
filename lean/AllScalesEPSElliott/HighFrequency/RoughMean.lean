import AllScalesEPSElliott.HighFrequency.RoughCenteringGrowingL
import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency

open Finset MeasureTheory
open scoped BigOperators

noncomputable section
local notation "𝕋" => AddCircle (1 : ℝ)

def shortWindow (f : ℕ → ℂ) (α : ℝ) (D v : ℕ) : ℂ :=
  ∑ n ∈ Icc (v+1) (v+D), f n * additiveChar α n

private theorem cell_value (f : ℕ → ℂ) (α : ℝ) (D v : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (v:ℝ) (v+1)) : shortSum f α D x = shortWindow f α D v := by
  have hceil : ⌈x⌉₊ = v+1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero v)).mpr
    ⟨by simpa using hx.1, by simpa only [Nat.cast_add_one] using hx.2.le⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg v).trans hx.1.le
  have hfloor : ⌊x+(D:ℝ)⌋₊ = v+D := (Nat.floor_eq_iff (by positivity)).mpr
    ⟨by push_cast; linarith only [hx.1], by push_cast; linarith only [hx.2]⟩
  simp [shortSum,shortWindow,hceil,hfloor]

/-- The discrete short means used for block testing are exactly the continuous
mean in MRT at integer start and length. Endpoints of cells have measure zero. -/
theorem short_mean_eq_integral (f : ℕ → ℂ) (α : ℝ) (D Y : ℕ) :
    ∑ v ∈ range Y, ‖shortWindow f α D v‖ = ∫ x in (0:ℝ)..Y, ‖shortSum f α D x‖ := by
  have eqn (v : ℕ) : Set.EqOn (fun x => ‖shortSum f α D x‖) (fun _ => ‖shortWindow f α D v‖)
      (Set.uIoo (v:ℝ) ((v+1:ℕ):ℝ)) := by
    rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ v)]
    intro x hx
    exact congrArg norm (cell_value f α D v (by simpa using hx))
  have hi (v : ℕ) : IntervalIntegrable (fun x => ‖shortSum f α D x‖) volume (v:ℝ) ((v+1:ℕ):ℝ) :=
    (intervalIntegrable_congr_uIoo (eqn v)).mpr intervalIntegrable_const
  have hc (v : ℕ) : (∫ x in (v:ℝ)..((v+1:ℕ):ℝ), ‖shortSum f α D x‖) = ‖shortWindow f α D v‖ := by
    rw [intervalIntegral.integral_congr_uIoo (eqn v)]
    simp [intervalIntegral.integral_const]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun v : ℕ => (v:ℝ))
    (n := Y) (fun v _ => hi v)
  simpa only [hc,Nat.cast_zero] using hs

private theorem additiveChar_add_nat (t : ℝ) (m n : ℕ) :
    additiveChar t (m+n:ℕ) = additiveChar t m * additiveChar t n := by
  simp only [additiveChar, ← Complex.exp_add, Nat.cast_add, Int.cast_add, Int.cast_natCast]
  congr 1; push_cast; ring

private theorem char_norm (t : ℝ) (n : ℕ) : ‖additiveChar t n‖ = 1 := by
  simp [additiveChar, Complex.norm_exp]

private theorem sum_shift_Icc (F : ℕ → ℂ) (v D : ℕ) :
    ∑ n ∈ Icc (v+1) (v+D), F n = ∑ m ∈ Icc 1 D, F (v+m) := by
  rw [← Ico_succ_right_eq_Icc, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range,
    sum_Ico_eq_sum_range]
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, show v+(D+1)-(v+1)=D by omega]

private theorem norm_modulated_window {l : ℕ} [NeZero l] (f : ℕ → ℂ)
    (D v : ℕ) (θ : ℝ) (a : ZMod l) :
    ‖∑ m ∈ Icc 1 D, (f (v+m) * fourier (m:ℤ) (θ:𝕋)) *
      ZMod.stdAddChar (a*((v+m:ℕ):ZMod l))‖ = ‖shortWindow f (θ + a.val/l) D v‖ := by
  have he (n : ℕ) : ZMod.stdAddChar (a*(n:ZMod l)) =
      additiveChar (a.val/l) n := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [additiveChar]
    push_cast
    congr 1; ring
  have hfour (m : ℕ) : fourier (m:ℤ) (θ:𝕋) = additiveChar θ m := by
    rw [fourier_coe_apply, additiveChar]
    push_cast
    congr 1; ring
  have hsplit (m : ℕ) : additiveChar (θ+a.val/l) (v+m:ℕ) =
      additiveChar θ v * (additiveChar θ m * additiveChar (a.val/l) (v+m:ℕ)) := by
    rw [← mul_assoc, ← additiveChar_add_nat]
    unfold additiveChar
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [shortWindow, sum_shift_Icc]
  simp_rw [he, hfour, hsplit]
  have factor : (∑ m ∈ Icc 1 D, f (v+m) * (additiveChar θ v *
      (additiveChar θ m * additiveChar (a.val/l) (v+m:ℕ)))) =
      additiveChar θ v * ∑ m ∈ Icc 1 D,
        (f (v+m)*additiveChar θ m)*additiveChar (a.val/l) (v+m:ℕ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [factor, norm_mul, char_norm, one_mul]

/-- Absolute short polynomial mean on a residue class, controlled by the original
unrestricted real-frequency MRT mean with the same bound at every positive modulus. -/
theorem residue_short_polynomial_mean {l : ℕ} [NeZero l] (b : ZMod l)
    (f : ℕ → ℂ) (D Y : ℕ) (C : ℝ)
    (h : ∀ α : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f α D x‖) ≤ C) (θ : 𝕋) :
    ∑ v ∈ range Y, ‖trigSum (Icc 1 D) (fun n => (n:ℤ))
      (fun m => if ((v+m:ℕ):ZMod l) = b then f (v+m) else 0) θ‖ ≤ C := by
  induction θ using QuotientAddGroup.induction_on with
  | _ θ =>
    have hres := short_sum_with_residue (range Y) (Icc 1 D) (fun v m => ((v+m:ℕ):ZMod l))
      b (fun v m => f (v+m) * fourier (m:ℤ) (θ:𝕋)) C (fun a => by
        simp_rw [norm_modulated_window, short_mean_eq_integral]
        exact h _)
    simpa only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ite_mul, zero_mul] using hres

end

end AllScalesEPSElliott.HighFrequency
