import AllScalesEPSElliott.LowFrequency.TauArithmeticSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Filter Real
open scoped Classical SchwartzMap

noncomputable section

/-- Uniform error in the transfer of the weighted smooth-class sum to the independent
model, simultaneously over all subfamilies of admissible classes. -/
theorem tau_dyadic_smoothed_transfer (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      let R := U^(1/4:ℝ)
      ∀ (w : ℕ), (w:ℝ) ≤ U → ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleSmoothPair w j) →
      let band := modelPrimeBand w (lowPrimeCutoff N U)
      let M := primeModelSum .total (fun p : band => (p:ℕ))
      ‖(∑ n ∈ Ico N (2*N), tauClassTest w S
        (fun j k => smoothingKernel η R ((k:ℝ)-tauClassShift j)) n (tauRoughDifference w n)) -
        (N:ℂ)*∑ j ∈ S, (smoothPairModelMass w j:ℂ)*smoothedPointMass M η R (tauClassShift j)‖ ≤
        C*N/U^(5/8:ℝ) := by
  obtain ⟨K,hK,c,hc,H⟩ := tau_class_smoothing_reduction hF hT η
  obtain ⟨B,hB,HB⟩ := independent_band_local_limit hM
  refine ⟨K*(1+4*(B+1)),by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hut
  have hex := ((tendsto_exp_mul_div_rpow_atTop 10 c hc).comp hvt).eventually_ge_atTop 1
  filter_upwards [hnat.eventually HB,hut.eventually smoothPair_stage_scales,
    hut.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ), hex,
    hut.eventually ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).eventually_ge_atTop 1)]
    with N hband hsc hu hN hExp heU
  intro U R w hw S hS
  let v := U^(1/16:ℝ)
  let Z := lowPrimeCutoff N U
  let z := ⌊Z⌋₊
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 1 < (N:ℝ) := by linarith
  change 1 ≤ U at hu
  have hU : 0 < U := by linarith
  have hv0 : 0 < v := Real.rpow_pos_of_pos hU _
  obtain ⟨hv8,hvN,hz,hZ,_⟩ := hsc N hN' (by simp)
  change 8 ≤ v at hv8
  change 2 ≤ z at hz
  change Z = (N:ℝ)^(1/v^2 : ℝ) at hZ
  have hv1 : 1 ≤ v := by linarith
  have hvpow (n : ℕ) : v^n=U^((1/16:ℝ)*n) :=
    (Real.rpow_mul_natCast hU.le _ _).symm
  have hU16 : U=v^16 := by simpa using (hvpow 16).symm
  have hR4 : R=v^4 := by dsimp [R]; rw [hvpow]; norm_num
  have hroot : sqrt U = v^8 := by rw [sqrt_eq_rpow,hvpow]; norm_num
  have hden : U^(5/8:ℝ)=v^10 := by convert (hvpow 10).symm using 2; norm_num
  have hExp' : exp (-c*v) ≤ 1/v^10 := by
    change 1 ≤ exp (c*v)/v^(10:ℝ) at hExp
    rw [Real.rpow_ofNat,le_div_iff₀ (pow_pos hv0 _),one_mul] at hExp
    rw [neg_mul,exp_neg,one_div]; exact inv_anti₀ (pow_pos hv0 _) hExp
  have hR : 1 ≤ R := hR4 ▸ one_le_pow₀ hv1
  have hZpos : 0 < Z := rpow_pos_of_pos (by linarith : 0 < (N:ℝ)) _
  have hzle : (z:ℝ) ≤ Z := Nat.floor_le hZpos.le
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hlogN : log N ≤ 2*v^2*log z := by
    have hzz : Z ≤ (z:ℝ)^2 := by
      have h' := Nat.lt_floor_add_one Z
      change Z < (z:ℝ)+1 at h'
      have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
      nlinarith only [h',hz',sq_nonneg ((z:ℝ)-2)]
    have hl := log_le_log hZpos hzz
    rw [log_pow, hZ, log_rpow (by linarith : 0 < (N:ℝ))] at hl
    norm_num only [Nat.cast_ofNat] at hl
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (sq_pos_of_pos hv0)] at hl
    linarith only [hl]
  have hratio : log (2*N)/(log z*R) ≤ 4/v^2 := by
    have h2 := log_le_log (by norm_num : (0:ℝ)<2) hN2
    rw [log_mul (by norm_num) (by linarith : (N:ℝ)≠0),hR4,
      div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 _)) (sq_pos_of_pos hv0)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg v),
      mul_le_mul_of_nonneg_right hlogN (sq_nonneg v)]
  have hε1 : 4/v^2 ≤ 1 := (div_le_one (sq_pos_of_pos hv0)).mpr (by nlinarith only [hv8,sq_nonneg (v-2)])
  have hx : sqrt (N:ℝ)/2 ≤ N := by
    have H := sq_sqrt (by linarith : 0 ≤ (N:ℝ))
    nlinarith only [hN2,H,sq_nonneg (sqrt (N:ℝ)-1)]
  have hwz : w ≤ z := by
    apply Nat.le_floor
    apply hw.trans
    have hLOG : log (N:ℝ) = exp U := (exp_log (log_pos hN')).symm
    change 1 ≤ exp (1*U)/U^(2:ℝ) at heU
    rw [one_mul, rpow_ofNat, le_div_iff₀ (sq_pos_of_pos hU), one_mul] at heU
    have hv2 : v^2 ≤ U := by
      rw [hvpow]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu (by norm_num : (1/16:ℝ)*(2:ℕ) ≤ 1)
    rw [hZ, ← log_le_log_iff hU (rpow_pos_of_pos (zero_lt_one.trans hN') _),
      log_rpow (zero_lt_one.trans hN'),one_div_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hv0),hLOG]
    exact (mul_le_mul (log_le_self hU.le) hv2 (sq_nonneg _) hU.le).trans
      (by simpa only [pow_two] using heU)
  let band := z.primesLE \ w.primesLE
  have hbandEq : modelPrimeBand w Z = band := by simp [modelPrimeBand,primesTo,band,z]
  let M := primeModelSum .total (fun p : band => (p:ℕ))
  have hP (k : ℤ) : M.real {k} ≤ (B+1)/v^8 := by
    have HH := hband N hx le_rfl w hw .total k
    change |(primeModelSum .total (fun p : modelPrimeBand w Z ↦ (p:ℕ))).real {k}-_| ≤ B/U at HH
    rw [hbandEq] at HH
    have hE : exp (-((k:ℝ)^2)/(4*U)) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hπ : 1 ≤ 2*sqrt π := by nlinarith [sq_sqrt pi_nonneg, sqrt_nonneg π, pi_gt_three]
    have hg : exp (-((k:ℝ)^2)/(4*U))/(2*sqrt (π*U)) ≤ 1/v^8 := by
      rw [sqrt_mul pi_nonneg,hroot, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hE (pow_nonneg hv0.le 8),
        mul_le_mul_of_nonneg_right hπ (pow_nonneg hv0.le 8)]
    have hB' : B/U ≤ B/v^8 := by
      rw [hU16]; exact div_le_div_of_nonneg_left hB.le (pow_pos hv0 _) (pow_le_pow_right₀ hv1 (by decide))
    change |M.real {k} - _| ≤ B/U at HH
    linarith only [(abs_le.mp HH).2,hg,hB',show (B+1)/v^8=B/v^8+1/v^8 by ring]
  have hr := H hN' hv8 hvN hz (hzle.trans_eq hZ) hwz hR (by positivity) hε1 hratio
    (show 0 ≤ (B+1)/v^8 by positivity) S hS hP
  intro band' M'
  change ‖_-(N:ℂ)*∑ j ∈ S,(smoothPairModelMass w j:ℂ)*smoothedPointMass
    (primeModelSum .total (fun p : modelPrimeBand w Z => (p:ℕ))) η R (tauClassShift j)‖ ≤ _
  rw [hbandEq,hden]
  refine hr.trans ?_
  calc
    _ ≤ K*N*(1/v^10+4/v^2*((B+1)/v^8)) := by gcongr
    _ = _ := by field_simp [hv0.ne']

end
end AllScalesEPSElliott
