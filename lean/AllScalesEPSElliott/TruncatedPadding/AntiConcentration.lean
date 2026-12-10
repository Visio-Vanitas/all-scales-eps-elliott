import AllScalesEPSElliott.TruncatedPadding.MassRetention
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Topology

noncomputable section

def paddingKernel (B L t : ℝ) : ℝ := ∫ y in B..L, (1 - cos (t*y)) / y

private theorem kernel_integrable {a b : ℝ} (t : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => (1 - cos (t*y)) / y) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact (continuousOn_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).div
    continuousOn_id (fun y hy => (ha.trans_le hy.1).ne')

private theorem kernel_nonneg {B L : ℝ} (t : ℝ) (hB : 0 < B) (hBL : B ≤ L) :
    0 ≤ paddingKernel B L t :=
  intervalIntegral.integral_nonneg hBL (fun _ hy =>
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hB.le.trans hy.1))

/-- Once t a ≥ 1, integration by parts costs a uniform constant at the lower endpoint.
The primitive used for comparison is log y + (1 - sin (t y)) / (t y). -/
private theorem kernel_large_arg {a L t : ℝ} (ha : 0 < a) (haL : a ≤ L)
    (ht : 0 < t) (hta : 1 ≤ t * a) : log L - log a - 2 ≤ paddingKernel a L t := by
  let F (y : ℝ) := log y + (1 - sin (t*y)) / (t*y)
  let H (y : ℝ) := (1 - cos (t*y))/y - (1 - sin (t*y))/(t*y^2)
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt F (H y) y := by
    have hty : t*y ≠ 0 := (mul_pos ht hy).ne'
    have hlin : HasDerivAt (fun x : ℝ => t*x) t y := by
      simpa using (hasDerivAt_id y).const_mul t
    have hsin := (Real.hasDerivAt_sin (t*y)).comp y hlin
    convert (Real.hasDerivAt_log hy.ne').add (((hasDerivAt_const y (1 : ℝ)).sub hsin).div hlin hty) using 1
    all_goals try rfl
    dsimp [H]
    field_simp
    ring
  have hi : IntervalIntegrable H volume a L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le haL]
    apply ContinuousOn.sub
    · exact (continuousOn_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).div
        continuousOn_id (fun y hy => (ha.trans_le hy.1).ne')
    · exact (continuousOn_const.sub (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
        (continuousOn_const.mul (continuousOn_id.pow 2)) (fun y hy =>
          (mul_pos ht (sq_pos_of_pos (ha.trans_le hy.1))).ne')
  have hmono : (∫ y in a..L, H y) ≤ paddingKernel a L t := by
    apply intervalIntegral.integral_mono_on haL hi (kernel_integrable t ha haL)
    intro y hy
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (Real.sin_le_one _))
      (mul_nonneg ht.le (sq_nonneg _)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := L)
    (fun y hy => hd y (ha.trans_le (Set.uIcc_of_le haL ▸ hy).1)) hi
  rw [he] at hmono
  have hleft : (1 - sin (t*a)) / (t*a) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos ht ha)).mpr
    linarith only [hta, Real.neg_one_le_sin (t*a)]
  have hright : 0 ≤ (1 - sin (t*L)) / (t*L) :=
    div_nonneg (sub_nonneg.mpr (Real.sin_le_one _)) (mul_nonneg ht.le (ha.le.trans haL))
  dsimp [F] at hmono
  linarith only [hleft, hright, hmono]

/-- Near zero, the full coefficient of log (1+Lt) survives the lower truncation. -/
theorem paddingKernel_small {B L t : ℝ} (hB : 0 < B) (hBL : B ≤ L)
    (ht : 0 ≤ t) (htB : t*B ≤ 1) :
    log (1 + L*t) - 3 ≤ paddingKernel B L t := by
  have hL := hB.trans_le hBL
  by_cases hx : L*t ≤ 1
  · have := Real.log_le_sub_one_of_pos (show 0 < 1+L*t by positivity)
    linarith only [this, hx, kernel_nonneg t hB hBL]
  have ht' : 0 < t := lt_of_le_of_ne ht (by rintro rfl; simp at hx)
  have hB1 : B ≤ 1 / t := (le_div_iff₀ ht').mpr (by linarith only [htB])
  have h1L : 1 / t ≤ L := (div_le_iff₀ ht').mpr (le_of_not_ge hx)
  have hlarge := kernel_large_arg (one_div_pos.mpr ht') h1L ht'
    (by rw [mul_one_div_cancel ht'.ne'])
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (kernel_integrable t hB hB1) (kernel_integrable t (one_div_pos.mpr ht') h1L)
  change paddingKernel B (1 / t) t + paddingKernel (1 / t) L t = paddingKernel B L t at hsum
  have hlog := Real.log_le_log (show 0 < 1+L*t by positivity)
    (show 1 + L*t ≤ 2*(L*t) by linarith only [lt_of_not_ge hx])
  rw [Real.log_mul (by norm_num) (mul_pos hL ht').ne', Real.log_mul hL.ne' ht'.ne'] at hlog
  rw [show log (1 / t) = -log t by simp] at hlarge
  linarith only [hlog, hlarge, hsum, kernel_nonneg t hB hB1,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem small_envelope_integral {L b : ℝ} (hL : 0 < L) (hb : 0 ≤ b) :
    (∫ t in 0..b, (1+L*t) ^ (-(6/5) : ℝ)) ≤ 5 / L := by
  let F (t : ℝ) := -(5/L) * (1+L*t)^(-(1/5) : ℝ)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F ((1+L*t)^(-(6/5) : ℝ)) t := by
    have hbase : HasDerivAt (fun x : ℝ => 1 + L*x) L t := by
      simpa using ((hasDerivAt_id t).const_mul L).const_add (1 : ℝ)
    have hpos : 0 < 1 + L*t := by positivity
    convert (hbase.rpow_const (p := -(1/5)) (Or.inl hpos.ne')).const_mul (-(5/L)) using 1
    norm_num
    field_simp
  have hi : IntervalIntegrable (fun t : ℝ => (1+L*t)^(-(6/5) : ℝ)) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    apply (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
    intro t ht
    exact Or.inl ((by positivity [ht.1] : 0 < 1+L*t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (Set.uIcc_of_le hb ▸ ht).1) hi]
  dsimp [F]
  simp only [mul_zero, add_zero, Real.one_rpow]
  have hnon : 0 ≤ (5 / L) * (1 + L * b) ^ (-(1 / 5) : ℝ) := by positivity
  linarith only [hnon]

/-- Exact two-piece majorization on [-2,2]. The cutoff b = B⁻¹ may vary. -/
theorem paddingIntegral_two_piece {B L A : ℝ} {φ : ℝ → ℝ}
    (hB : 1 ≤ B) (hBL : B ≤ L) (hA : 0 ≤ A) (hφ : Continuous φ)
    (heven : ∀ t, φ (-t) = φ t)
    (hφK : ∀ t ∈ Set.Icc (0:ℝ) 2, φ t ≤ A * exp (-(6/5) * paddingKernel B L t)) :
    (∫ t in (-2:ℝ)..2, φ t) ≤ 2 * (A * exp (18/5)) *
      (5/L + 2*(B/L)^(6/5:ℝ)) := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hL := hB0.trans_le hBL
  let b := 1 / B
  have hb0 : 0 ≤ b := (one_div_pos.mpr hB0).le
  have hb2 : b ≤ 2 := by dsimp [b]; rw [div_le_iff₀ hB0]; linarith only [hB]
  let K := A * exp (18/5)
  have hK : 0 ≤ K := mul_nonneg hA (exp_pos _).le
  have hsmall (t : ℝ) (ht : t ∈ Set.Icc 0 b) :
      φ t ≤ K * (1+L*t)^(-(6/5) : ℝ) := by
    have hk := paddingKernel_small hB0 hBL ht.1 ((le_div_iff₀ hB0).mp ht.2)
    have hx : 0 < 1+L*t := by positivity [ht.1]
    refine (hφK t ⟨ht.1, ht.2.trans hb2⟩).trans ?_
    rw [Real.rpow_def_of_pos hx]
    dsimp [K]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk])) hA
  have hbig (t : ℝ) (ht : t ∈ Set.Icc b 2) :
      φ t ≤ K * (B/L)^(6/5:ℝ) := by
    have ht0 : 0 < t := (one_div_pos.mpr hB0).trans_le ht.1
    have hk := kernel_large_arg hB0 hBL ht0 ((div_le_iff₀ hB0).mp ht.1)
    refine (hφK t ⟨ht0.le, ht.2⟩).trans ?_
    rw [Real.rpow_def_of_pos (div_pos hB0 hL), Real.log_div hB0.ne' hL.ne']
    dsimp [K]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk])) hA
  have his (a : ℝ) (ha : 0 ≤ a) : IntervalIntegrable
      (fun t => K * (1+L*t)^(-(6/5):ℝ)) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha]
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
      (fun t ht => Or.inl ((by positivity [ht.1] : 0 < 1+L*t).ne')))
  have hs := intervalIntegral.integral_mono_on hb0 (hφ.intervalIntegrable ..) (his b hb0) hsmall
  have hh := intervalIntegral.integral_mono_on (μ := volume) hb2 (hφ.intervalIntegrable ..) intervalIntegrable_const hbig
  rw [intervalIntegral.integral_const_mul] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (small_envelope_integral hL hb0) hK)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hb0] : 2 - b ≤ 2)
    (mul_nonneg hK (Real.rpow_nonneg (div_nonneg hB0.le hL.le) _)))
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ.intervalIntegrable 0 b) (hφ.intervalIntegrable b 2)
  have hsym : (∫ t in (-2:ℝ)..0, φ t) = ∫ t in (0:ℝ)..2, φ t := by
    simpa only [heven, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 2) (f := φ)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable (-2) 0) (hφ.intervalIntegrable 0 2), hsym, ← hsum]
  change _ ≤ 2 * K * _
  linarith only [hs', hh']

/-- The second piece has the same inverse-L savings for every fixed lower-cutoff exponent. -/
theorem paddingCutoff_power {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) :
    ((C * log L) / L) ^ (6/5 : ℝ) ≤ (6*C)^(6/5 : ℝ) / L := by
  have hL0 := zero_lt_one.trans_le hL
  have hl := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ)<1/6)
  have hm : C * log L / L ≤ (6*C) * L^(-(5/6) : ℝ) := by
    rw [div_le_iff₀ hL0]
    calc
      _ ≤ C * (L^(1/6:ℝ) / (1/6)) := mul_le_mul_of_nonneg_left hl hC
      _ = 6 * C * L^(-(5/6):ℝ) * L := by
        have hp : L^(-(5/6):ℝ)*L = L^(1/6:ℝ) := by
          calc
            _ = L^(-(5/6):ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hL0]; norm_num
        rw [mul_assoc, hp]
        ring
  refine (Real.rpow_le_rpow (div_nonneg (mul_nonneg hC (Real.log_nonneg hL)) hL0.le)
    hm (by norm_num : (0:ℝ)≤6/5)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
  rw [show (-(5/6):ℝ)*(6/5) = -1 by norm_num, Real.rpow_neg hL0.le, Real.rpow_one]
  simp only [div_eq_mul_inv]

/-- Fourier envelope integral with an explicit constant and no logarithmic loss. -/
theorem paddingIntegral_inverse {C L A : ℝ} {φ : ℝ → ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hB : 1 ≤ C * log L) (hBL : C * log L ≤ L)
    (hA : 0 ≤ A) (hφ : Continuous φ) (heven : ∀ t, φ (-t) = φ t)
    (hφK : ∀ t ∈ Set.Icc (0:ℝ) 2, φ t ≤ A * exp (-(6/5) * paddingKernel (C*log L) L t)) :
    (∫ t in (-2:ℝ)..2, φ t) ≤
      (2 * (A * exp (18/5)) * (5 + 2*(6*C)^(6/5:ℝ))) / L := by
  refine (paddingIntegral_two_piece hB hBL hA hφ heven hφK).trans ?_
  calc
    _ ≤ 2 * (A * exp (18/5)) * (5/L + 2*((6*C)^(6/5:ℝ) / L)) := by
      gcongr 3
      exact paddingCutoff_power hC hL
    _ = _ := by ring

/-- Each coordinate of log(q₁/q₂) has masses 4/(5(p+4)) at ±log p. -/
def paddingCharacteristic (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ Q, (1 - (8 / (5 * ((p:ℝ)+4))) * (1 - cos (t*log p)))

theorem paddingCharacteristic_nonneg (Q : Finset ℕ) (t : ℝ) : 0 ≤ paddingCharacteristic Q t := by
  apply Finset.prod_nonneg
  intro p _
  have h : 0 ≤ 1 - cos (t * log p) := sub_nonneg.mpr (Real.cos_le_one _)
  have hd : 0 < 5 * ((p:ℝ)+4) := by positivity
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith only [Real.neg_one_le_cos (t*log p), Nat.cast_nonneg (α := ℝ) p]

theorem paddingCharacteristic_exp (Q : Finset ℕ) (t : ℝ) :
    paddingCharacteristic Q t ≤ exp (-(8/5) * ∑ p ∈ Q, (1-cos (t*log p))/((p:ℝ)+4)) := by
  have hfac (p : ℕ) : 0 ≤ 1 - (8 / (5 * ((p:ℝ)+4))) * (1 - cos (t*log p)) := by
    simpa [paddingCharacteristic] using paddingCharacteristic_nonneg {p} t
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p _ => hfac p)
  intro p _
  have hp : (p:ℝ)+4 ≠ 0 := by positivity
  convert Real.add_one_le_exp (-(8/5) * ((1-cos (t*log p))/((p:ℝ)+4))) using 1
  field_simp
  ring

end

end AllScalesEPSElliott
