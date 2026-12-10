import AllScalesEPSElliott.Applications.ShiftedPiltzDyadic
import AllScalesEPSElliott.Assembly.DyadicToPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales Erdős–Pomerance–Sárközy / Hildebrand asymptotic for the shifted `k`-fold Piltz
divisor equation `d_k(n) = d_k(n + h)` on an arithmetic progression `n ≡ b [ZMOD l]`:
for EVERY integer `k ≥ 2`, fixed shift `h ≥ 1`, modulus `l ≥ 1`, and residue `b : ℤ`,
  `(l / X) * #{1 ≤ n ≤ X : n ≡ b (mod l), d_k(n) = d_k(n + h)} = c_{d_k}(h; l, b) / (2 √(π log log X)) + O_{k,h,l}((log log X)^{-5/8})`
with `0 < c_{d_k}(h; l, b) < 1`, using ONLY the existing 4 Stage 1/Stage 2 literature interfaces.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- **All-Scales Shifted & AP EPS–Hildebrand Asymptotic for the `k`-Fold Piltz Divisor Function.**
For EVERY integer `k ≥ 2`, fixed shift `h ≥ 1`, modulus `l ≥ 1`, and residue `b : ℤ`:
`(l / X) * #{1 ≤ n ≤ X : n ≡ b (mod l), d_k(n) = d_k(n + h)} = c_{d_k}(h; l, b) / (2 √(π log log X)) + O_{k,h,l}((log log X)^{-5/8})`
with `0 < c_{d_k}(h; l, b) < 1`. -/
theorem all_scales_shifted_ap_piltz_divisor (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (k h l : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hl : 1 ≤ l) (b : ℤ) :
    0 < cPiltzShiftAP k h l b ∧ cPiltzShiftAP k h l b < 1 ∧ ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      let U := log (log X)
      |(l / X) * (countEqPiltzAPShift k h l b X : ℝ) -
        cPiltzShiftAP k h l b / (2 * sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) := by
  have hpos := cPiltzShiftAP_pos_and_lt_one hk hh hl b
  refine ⟨hpos.1, hpos.2, ?_⟩
  obtain ⟨Cdyad, hCdyad, Hdyad⟩ := shifted_piltz_dyadic hθ hV hMRT h007 hk hh hl b
  let P_pred : Unit → ℕ → Prop := fun _ n => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)
  let D_main : Unit → ℝ → ℝ := fun _ U => (cPiltzShiftAP k h l b / l) * latticeGaussianMass U 0
  have hDbdd : ∀ᶠ U : ℝ in atTop, ∀ i : Unit, |D_main i U| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU _
    dsimp only [D_main, latticeGaussianMass]
    have hc1 : cPiltzShiftAP k h l b / l ≤ 1 := (div_le_one (by positivity)).mpr (hpos.2.le.trans (by exact_mod_cast hl))
    have hc0 : 0 ≤ cPiltzShiftAP k h l b / l := div_nonneg hpos.1.le (Nat.cast_nonneg l)
    have hE : exp (-((0 : ℝ) ^ 2) / (4 * U)) = 1 := by simp
    have hd : 1 ≤ 2 * sqrt (π * U) := by have := Real.one_le_sqrt.mpr (by nlinarith only [pi_gt_three, hU] : 1 ≤ π * U); linarith
    rw [abs_of_nonneg (by positivity), hE]
    calc (cPiltzShiftAP k h l b / l) * (1 / (2 * sqrt (π * U))) ≤ 1 * 1 :=
          mul_le_mul hc1 ((div_le_one (by positivity)).mpr hd) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hDvar : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → ∀ i : Unit,
      |D_main i (log (log N)) - D_main i (log (log X))| ≤ (12 * log 4) / (log (log X)) ^ (5 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (max 2 (2 * log 4))] with X hX hU N hNlo hNhi _
    let U := log (log X); let V := log (log N)
    have hU2 : 2 ≤ U := (le_max_left ..).trans hU
    have hU24 : 2 * log 4 ≤ U := (le_max_right ..).trans hU
    have hX0 : 0 < X := by linarith
    have hroot : 4 ≤ sqrt X := by
      have : (4 : ℝ) = sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [this]; exact sqrt_le_sqrt hX
    have hxle : sqrt X / 2 ≤ X / 2 := by nlinarith [sq_sqrt hX0.le, sq_nonneg (sqrt X - 1), hX]
    have hN1 : 1 < (N : ℝ) := by linarith only [hNlo, hroot]
    have hUlow : U - log 4 ≤ V := (dyadic_loglog_variation hX ⟨le_rfl, hxle⟩).1.trans
      (log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hNlo))
    have hVle : V ≤ U := log_le_log (log_pos hN1) (log_le_log (zero_lt_one.trans hN1) hNhi)
    have hVhalf : U / 2 ≤ V := by linarith only [hUlow, hU24]
    have hgv := gaussian_variance_error (U := U) (V := V) (by linarith only [hU2]) hVhalf 0
    rw [abs_of_nonpos (sub_nonpos.mpr hVle)] at hgv
    have hgv2 : |latticeGaussianMass V 0 - latticeGaussianMass U 0| ≤ 12 * log 4 / (sqrt U) ^ 3 :=
      hgv.trans (by gcongr; linarith only [hUlow])
    have hsig : U ^ (5 / 8 : ℝ) ≤ (sqrt U) ^ 3 := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast (by linarith only [hU2] : 0 ≤ U)]
      exact rpow_le_rpow_of_exponent_le (by linarith only [hU2]) (by norm_num)
    have hc1 : cPiltzShiftAP k h l b / l ≤ 1 := (div_le_one (by positivity)).mpr (hpos.2.le.trans (by exact_mod_cast hl))
    have hc0 : 0 ≤ cPiltzShiftAP k h l b / l := div_nonneg hpos.1.le (Nat.cast_nonneg l)
    dsimp only [D_main]; rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans
      (hgv2.trans (div_le_div_of_nonneg_left (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)])
        (rpow_pos_of_pos (by linarith only [hU2]) _) hsig))
  obtain ⟨K₀, hK₀, hpref⟩ := pred_prefix_of_dyadic_generic (ι := Unit) (P := P_pred) (D := D_main)
    (AllowOuter := fun _ _ => True) (AllowInner := fun _ _ => True)
    (α := 5 / 8) (L := 12 * log 4) (C := Cdyad) (by norm_num)
    (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)]) hCdyad
    (.of_forall fun _ _ _ _ _ _ => trivial) hDbdd hDvar
    (Hdyad.mono fun N hN _ _ => by
      simpa only [P_pred, D_main] using hN)
  refine ⟨(l : ℝ) * K₀, by positivity, ?_⟩
  filter_upwards [hpref, eventually_ge_atTop (16 : ℝ)] with X hX hX16
  intro U
  have hXpos : 0 < X := by linarith
  have h1 := hX () trivial
  have hcnt : (@Finset.filter ℕ (P_pred ()) (fun a => Classical.propDecidable (P_pred () a))
      (Finset.Icc 1 ⌊X⌋₊)).card = countEqPiltzAPShift k h l b X := by
    unfold countEqPiltzAPShift; congr 1; ext n; simp [P_pred]
  rw [hcnt] at h1
  have hmul : |(l : ℝ) * ((countEqPiltzAPShift k h l b X : ℝ) / X - D_main () U)| ≤
      (l : ℝ) * (K₀ / U ^ (5 / 8 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) l)
  have hlne : (l : ℝ) ≠ 0 := by positivity
  have hlhs : (l : ℝ) * ((countEqPiltzAPShift k h l b X : ℝ) / X - D_main () U) =
      (l / X) * (countEqPiltzAPShift k h l b X : ℝ) - cPiltzShiftAP k h l b / (2 * sqrt (π * U)) := by
    dsimp only [D_main, latticeGaussianMass]; simp only [sq, zero_mul, neg_zero, zero_div, exp_zero]
    field_simp [hlne, hXpos.ne']
  rw [hlhs] at hmul; exact hmul.trans_eq (by ring)

end
end AllScalesEPSElliott
