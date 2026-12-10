import AllScalesEPSElliott.LowFrequency.TauArithmeticTransfer
import AllScalesEPSElliott.LowFrequency.TauArithmeticModelMomentRetained

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap

noncomputable section

def tauOddRetained (w : ℕ) (T H : ℝ) := (tauRetainedPairs w T H).filter tauOddMatch

theorem dyadicSmoothPair_mem_tauOddRetained {n w : ℕ} (hn : 0 < n) (T H : ℝ) :
    dyadicSmoothPair w n ∈ tauOddRetained w T H ↔ dyadicSmoothPair w n ∈ tauClasses T H := by
  obtain ha := dyadicSmoothPair_admissible (z:=w) hn
  have hco : (dyadicSmoothPair w n).1.Coprime (dyadicSmoothPair w n).2 := ha.2.2.1
  simp only [tauOddRetained, tauRetainedPairs, tauClasses, mem_filter, ha, true_and]
  tauto

theorem tau_class_budget_scales :
    ∀ᶠ U : ℝ in atTop, let w := ⌊U⌋₊; let Q := U^(5/8:ℝ)
      0 < w ∧ 0 ≤ latticeGaussianMass U 0 ∧ latticeGaussianMass U 0 ≤ 1 ∧
      U^(1/4:ℝ)/U ≤ 1/Q ∧ (log U)^2/U ≤ 1/Q ∧ 2/(w:ℝ) ≤ 4/Q := by
  have hb := (isLittleO_log_rpow_atTop (r:=1/8) (by norm_num)).bound one_pos
  filter_upwards [eventually_ge_atTop (3:ℝ),hb] with U hU hb w Q
  have hu : 1 ≤ U := by linarith only [hU]
  have hu' := zero_lt_one.trans_le hu
  have hw2 : 2 ≤ w := Nat.le_floor (show (2:ℝ) ≤ U by linarith only [hU])
  have hw : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hg := sqrt_le_sqrt (show (1:ℝ) ≤ π*U by
    exact one_le_mul_of_one_le_of_one_le (by linarith only [pi_gt_three]) hu)
  rw [sqrt_one] at hg
  have hv (r : ℝ) (hr : r ≤ 1) : U^r ≤ U := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu hr
  have hQ : 0 < Q := rpow_pos_of_pos hu' _
  have hR : U^(1/4:ℝ)/U ≤ 1/Q := by
    rw [div_le_div_iff₀ hu' hQ,one_mul]
    change U^(1/4:ℝ)*U^(5/8:ℝ) ≤ U
    rw [← rpow_add hu']; exact hv _ (by norm_num)
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hu),abs_of_pos (rpow_pos_of_pos hu' _),one_mul] at hb
  refine ⟨by omega,by unfold latticeGaussianMass; positivity,?_,hR,?_,?_⟩
  · simp only [latticeGaussianMass,neg_zero,zero_pow (by decide : 2 ≠ 0),zero_div,exp_zero,
      div_le_one (by positivity : 0<2*sqrt (π*U))]
    linarith only [hg]
  · apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (log_nonneg hu) hb 2) hu'.le).trans
    rwa [← rpow_mul_natCast hu'.le,show (1/8:ℝ)*(2:ℕ)=1/4 by norm_num]
  · have hwU := Nat.lt_floor_add_one U
    change U < (w:ℝ)+1 at hwU
    have hw2' : (2:ℝ) ≤ w := by exact_mod_cast hw2
    rw [div_le_div_iff₀ hw hQ]
    nlinarith only [hwU,hw2',hv (5/8) (by norm_num)]

/-- Low-frequency smoothed count with the limiting odd-part constant and the
prescribed U⁻⁵ᐟ⁸ error. -/
theorem tau_dyadic_smoothed_count (hθ : ModFiveThetaInput) (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) (h0 : η 0=1) (hoff : ∀ t : ℝ, 2 < |t| → η t=0) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      let R := U^(1/4:ℝ)
      let w := ⌊U⌋₊
      let S := tauOddRetained w (exp R) U
      ‖(∑ n ∈ Ico N (2*N), tauClassTest w S
          (fun j k => smoothingKernel η R ((k:ℝ)-tauClassShift j)) n (tauRoughDifference w n)) -
        (N:ℂ)*((cTau*latticeGaussianMass U 0:ℝ):ℂ)‖ ≤ C*N/U^(5/8:ℝ) := by
  obtain ⟨A,hA,htr⟩ := tau_dyadic_smoothed_transfer hF hT hM η
  obtain ⟨D,hD,htail⟩ := tau_retained_model_moment_at_scale hθ hM
  obtain ⟨B,hB,hm⟩ := tau_smoothed_independent_classes hM η h0 hoff
  refine ⟨A+B+D+5,by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [htr,hnat.eventually hm,hut.eventually htail,hut.eventually tau_class_budget_scales,
    hut.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hN hmod htail hb hU h2
  intro U R w S
  let Q := U^(5/8:ℝ)
  let T := exp R
  let J := tauRetainedPairs w T U
  let g := latticeGaussianMass U 0
  have hx : sqrt (N:ℝ)/2 ≤ N := by
    have H := sq_sqrt (Nat.cast_nonneg N)
    have h2' : (2:ℝ) ≤ N := by exact_mod_cast h2
    nlinarith only [h2',H,sq_nonneg (sqrt (N:ℝ)-1)]
  change 1 ≤ U at hU
  have hU0 := zero_lt_one.trans_le hU
  have hw := Nat.floor_le hU0.le
  obtain ⟨hw0,hg,hg1,hR,hl,hw'⟩ := hb
  change 0 ≤ g at hg
  change g ≤ 1 at hg1
  change R/U ≤ 1/Q at hR
  change (log U)^2/U ≤ 1/Q at hl
  change 2/(w:ℝ) ≤ 4/Q at hw'
  change (1 - ∑ j ∈ J,smoothPairModelMass w j) ≤ D/Q at htail
  have hJ (j) (hj : j ∈ J) := tauRetainedPairs_class hj
  have h1 := hN w hw S (fun j hj => (hJ j (mem_filter.mp hj).1).1)
  have h3 := hmod N hx le_rfl hw0 hw T U J (fun j hj => (hJ j hj).1) (fun j hj => (hJ j hj).2)
  let band := modelPrimeBand w (lowPrimeCutoff N U)
  let M := primeModelSum .total (fun p : band => (p:ℕ))
  let F (j : ℕ × ℕ) := (smoothPairModelMass w j:ℂ)*smoothedPointMass M η R (tauClassShift j)
  change ‖(∑ j ∈ J,if tauOddMatch j then F j else 0)-((cTau*g:ℝ):ℂ)‖ ≤
    B*R/U+g*(log U)^2/U+g*((1-∑ j ∈ J,smoothPairModelMass w j)+2/(w:ℝ)) at h3
  rw [← sum_filter] at h3
  have hmt : 0 ≤ 1-∑ j ∈ J,smoothPairModelMass w j :=
    sub_nonneg.mpr (smoothPairModelMass_sum_le_one _ (fun j hj => (hJ j hj).1))
  have hmain : ‖(∑ j ∈ S,F j)-((cTau*g:ℝ):ℂ)‖ ≤ (B+D+5)/Q := by
    refine h3.trans ?_
    have he := mul_le_of_le_one_left (add_nonneg hmt (by positivity : 0 ≤ 2/(w:ℝ))) hg1
    have he' := mul_le_of_le_one_left (div_nonneg (sq_nonneg (log U)) hU0.le) hg1
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hR hB.le, he'.trans hl,
      he.trans (add_le_add htail hw'),show (B+D+5)/Q=B*(1/Q)+1/Q+(D/Q+4/Q) by ring]
  change ‖_ - (N:ℂ)*∑ j ∈ S,F j‖ ≤ A*N/Q at h1
  have hn : ‖(N:ℂ)*(∑ j ∈ S,F j) - (N:ℂ)*((cTau*g:ℝ):ℂ)‖ ≤ N*((B+D+5)/Q) := by
    rw [← mul_sub,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg N)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1 hn).trans_eq (by dsimp [Q]; ring))

end
end AllScalesEPSElliott
