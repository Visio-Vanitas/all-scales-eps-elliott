import AllScalesEPSElliott.LowFrequency.TauArithmeticUnsmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real
open scoped Classical SchwartzMap

noncomputable section

def tauDyadicEqCount (N : ℕ) := ((Ico N (2*N)).filter (fun n => tau n = tau (n+1))).card

private theorem deletion_at_scale (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      let R := U^(1/4:ℝ)
      |(tauDyadicEqCount N:ℝ) - (tauClassStarts N ⌊U⌋₊ (exp R) U).card| ≤ K*N/U^(5/8:ℝ) := by
  obtain ⟨B,hB,c,hc,D,hD,H⟩ := tau_smooth_class_reduction hM hR
  refine ⟨8+3*B+4*D,by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hut.eventually (tendsto_nat_floor_atTop.eventually H),hut.eventually (tau_tail_scales hc),
    hut.eventually tau_class_budget_scales,hut.eventually_ge_atTop 3,eventually_ge_atTop (2:ℕ)]
    with N h hx hs hU hN
  intro U R
  let w := ⌊U⌋₊
  let Q := U^(5/8:ℝ)
  change (3:ℝ) ≤ U at hU
  have hu1 : 1 ≤ U := by linarith only [hU]
  have hu := zero_lt_one.trans_le hu1
  have hw2 : 2 ≤ w := Nat.le_floor (show (2:ℝ) ≤ U by linarith only [hU])
  have hn : 0 < N := by omega
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast hN
  have hlN := log_pos hN1
  have hUlog := log_le_self hlN.le
  change U ≤ log N at hUlog
  have hR : R ≤ U := rpow_le_self_of_one_le hu1 (by norm_num)
  have hTR : exp R ≤ N := (exp_le_exp.mpr (hR.trans hUlog)).trans_eq (exp_log (zero_lt_one.trans hN1))
  obtain ⟨hwT,htail,hdiv⟩ := hx
  have hUQ : 1/U ≤ 1/Q := one_div_le_one_div_of_le (rpow_pos_of_pos hu _)
    (rpow_le_self_of_one_le hu1 (by norm_num))
  have hfrac := hs.2.2.2.2.2
  change 2/(w:ℝ) ≤ 4/Q at hfrac
  have HN := h N (exp R) U hn hw2 hwT (by linarith only [hTR,hN1]) hu
  change exp (-c*log (exp R)/log w) ≤ 1/U at htail
  change log w/U ≤ 1/Q at hdiv
  have h1 := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2*(N:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (htail.trans hUQ) (show 0 ≤ B*(2*(N:ℝ)+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4*D*N by positivity)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1.le hB.le)
    (show 0 ≤ 1/Q by dsimp [Q]; positivity)
  apply HN.trans
  change 4*N/w+B*(2*N+1)*exp (-c*log (exp R)/log w)+4*D*N*log w/U ≤ _ / Q
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

/-- Dyadic tau equality asymptotic with all arithmetic, independent model, and
Fourier transfers discharged. The remaining hypothesis is solely the progression
estimate for arbitrary multiplicative functions at the required frequencies. -/
theorem tau_dyadic_of_progression_estimate (hθ : ModFiveThetaInput) (hF : FundamentalSieveLemmaInput)
    (hR : SmoothNumberTailInput) (hM : MertensInput)
    (hhigh : ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      tauProgressionEstimate N ⌊U⌋₊ (U^(1/4:ℝ)) (B*N*exp (-c*sqrt U))) :
    ∃ K > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      |(tauDyadicEqCount N:ℝ)/N - cTau*latticeGaussianMass U 0| ≤ K/U^(5/8:ℝ) := by
  obtain ⟨η,heven,hone,hoff,_⟩ := exists_eps_cutoff
  obtain ⟨K,hK,hd⟩ := deletion_at_scale hM hR
  obtain ⟨C,hC,hlow⟩ := tau_dyadic_smoothed_count hθ hF hR hM η (hone 0 (by norm_num)) hoff
  obtain ⟨c,hc,B,hB,hAP⟩ := hhigh
  let M := 1+SchwartzMap.seminorm ℝ 0 0 η
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨K+C+M*B,by positivity,?_⟩
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hd,hlow,hAP,hut.eventually (tau_high_frequency_budget hc),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hut).eventually_gt_atTop 4,
    eventually_gt_atTop (0:ℕ)] with N hdel hlow hAP hbudget hRlarge hn
  intro U
  let R := U^(1/4:ℝ)
  let Q := U^(5/8:ℝ)
  let w := ⌊U⌋₊
  let E := B*N*exp (-c*sqrt U)
  let g := cTau*latticeGaussianMass U 0
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hcase := tau_classes_unsmoothing (H:=U) η heven hone hoff hn hRlarge (show 0 ≤ E by dsimp [E]; positivity) hAP
  have hco := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hcase hlow)
  change ‖((tauClassStarts N w (exp R) U).card:ℂ) - (N:ℂ)*(g:ℂ)‖ ≤
    M*((exp R)^2*U^2*E)+C*N/Q at hco
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hco
  change |(tauDyadicEqCount N:ℝ) - (tauClassStarts N w (exp R) U).card| ≤ K*N/Q at hdel
  have habs := (abs_sub_le _ _ _).trans (add_le_add hdel hco)
  have hp := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ M*(B*(N:ℝ)) by positivity)
  change M*(B*(N:ℝ))*((exp R)^2*U^2*exp (-c*sqrt U)) ≤ M*(B*(N:ℝ))*(1/Q) at hp
  change |(tauDyadicEqCount N:ℝ)/N-g| ≤ (K+C+M*B)/Q
  rw [show (tauDyadicEqCount N:ℝ)/N-g = ((tauDyadicEqCount N:ℝ)-N*g)/N by field_simp]
  rw [abs_div,abs_of_pos hN0,(div_le_iff₀ hN0)]
  dsimp [E] at habs
  simp only [div_eq_mul_inv] at habs hp ⊢
  linarith only [habs,hp]

end
end AllScalesEPSElliott
