import AllScalesEPSElliott.LowFrequency.ArithmeticBandTransfer
import AllScalesEPSElliott.LowFrequency.SmoothedModel
import AllScalesEPSElliott.LowFrequency.SmoothPairSieveScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Real MeasureTheory Filter
open scoped FourierTransform SchwartzMap

def modeDifference (mode : PrimeCountMode) (n : ℕ) : ℤ :=
  (modeCount mode (n+1) : ℤ) - modeCount mode n

private theorem omitted_difference {z n : ℕ} (hz : 1 < z) (hn : 0 < n) (mode : PrimeCountMode) :
    |((modeDifference mode n:ℤ):ℝ)-primeBandDifference mode z.primesLE n| ≤ log (n+1)/log z := by
  obtain ⟨h₀,h₁⟩ := modeCount_truncation hn hz mode
  obtain ⟨h₂,h₃⟩ := modeCount_truncation (Nat.succ_pos n) hz mode
  have ht := log_le_log (show (0:ℝ)<n by exact_mod_cast hn) (show (n:ℝ)≤n+1 by linarith)
  have hz' : 0 < log z := log_pos (by exact_mod_cast hz)
  have h₄ := h₁.trans (div_le_div_of_nonneg_right ht hz'.le)
  rw [abs_le]
  dsimp only [modeDifference,primeBandDifference]
  push_cast at h₃ ⊢
  constructor <;> linarith only [h₃,h₄,(Nat.cast_le (α:=ℝ)).mpr h₀,(Nat.cast_le (α:=ℝ)).mpr h₂]

theorem latticeEnvelope_range {R : ℝ} (hR : 1 ≤ R) (j : ℤ) :
    0 ≤ latticeEnvelope R j ∧ latticeEnvelope R j ≤ 1 := by
  constructor
  · unfold latticeEnvelope; positivity
  · rw [latticeEnvelope, div_le_one (by positivity)]
    have H := mul_self_le_mul_self (show 0 ≤ R by linarith) (le_add_of_nonneg_right (abs_nonneg (j:ℝ)))
    nlinarith only [H,mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR)]

theorem integral_latticeEnvelope_le (M : Measure ℤ) [IsFiniteMeasure M] {P R : ℝ} (hR : 1 ≤ R)
    (hP : 0 ≤ P) (hcap : ∀ k, M.real {k} ≤ P) (m : ℤ) :
    (∫ k, latticeEnvelope R (k-m) ∂M) ≤ 4*P := by
  have he := latticeEnvelope_bound hR
  have hint := Integrable.of_bound (μ:=M) (f:=fun k:ℤ ↦ latticeEnvelope R (k-m))
    (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun k ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (latticeEnvelope_range hR _).1] using (latticeEnvelope_range hR (k-m)).2)
  rw [integral_countable hint]
  have H := (Equiv.addLeft m).tsum_eq (fun n : ℤ ↦ M.real {n} • latticeEnvelope R (n-m))
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, smul_eq_mul] at H ⊢
  rw [← H]
  have hpoint (n : ℤ) := mul_le_mul_of_nonneg_right (hcap (m+n)) (latticeEnvelope_range hR n).1
  have hss := (he.1.mul_left P).of_nonneg_of_le (fun n ↦ mul_nonneg measureReal_nonneg (latticeEnvelope_range hR n).1) hpoint
  apply (hss.tsum_le_tsum hpoint (he.1.mul_left P)).trans
  rw [tsum_mul_left, mul_comm 4]; exact mul_le_mul_of_nonneg_left he.2 hP

theorem integral_smoothingKernel_eq (M : Measure ℤ) [IsFiniteMeasure M] (η : 𝓢(ℝ,ℂ))
    {R : ℝ} (hR : 1 ≤ R) (m : ℤ) :
    (∫ k : ℤ, smoothingKernel η R ((k:ℝ)-m) ∂M) = smoothedPointMass M η R m := by
  have hint := Integrable.of_bound (μ:=M) (f:=fun k:ℤ ↦ smoothingKernel η R ((k:ℝ)-m))
    (measurable_of_countable _).aestronglyMeasurable ((SchwartzMap.seminorm ℝ 0 0) (𝓕 η))
    (.of_forall fun k ↦ by
      rw [smoothingKernel,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      apply (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (by linarith)).mpr hR)).trans
      exact SchwartzMap.norm_le_seminorm ℝ _ _)
  rw [integral_countable hint,smoothedPointMass]
  have H := (Equiv.addLeft m).tsum_eq (fun k : ℤ ↦ M.real {k} • smoothingKernel η R ((k:ℝ)-m))
  simpa [Complex.real_smul,smul_eq_mul] using H.symm

/-- The full arithmetic smoothing kernel on a dyadic interval agrees with
the truncated prime model up to the sieve discrepancy and the averaged
large-prime perturbation, uniformly in the target integer. -/
theorem dyadic_smoothing_reduction (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (η : 𝓢(ℝ,ℂ)) : ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {N z : ℕ} {v R : ℝ},
    1 < (N:ℝ) → 8 ≤ v → v ≤ log N/4 → 2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → 1 ≤ R →
    ∀ {ε P : ℝ}, 0 ≤ ε → ε ≤ 1 → log (2*N)/(log z*R) ≤ ε → 0 ≤ P →
    ∀ (mode : PrimeCountMode) (m : ℤ),
    let M := primeModelSum mode (fun p : z.primesLE ↦ (p:ℕ))
    (∀ k, M.real {k} ≤ P) →
    ‖(∑ n ∈ Ico N (2*N), smoothingKernel η R ((modeDifference mode n:ℝ)-m)) -
      (N:ℂ)*smoothedPointMass M η R m‖ ≤ K*N*(exp (-c*v)+ε*P) := by
  obtain ⟨A,hA,c,hc,H⟩ := primeBand_arithmetic_test hF hT
  obtain ⟨D,hD,hpert⟩ := smoothingKernel_perturb η
  let B := (SchwartzMap.seminorm ℝ 0 0) (𝓕 η)
  have hB : 0 ≤ B := by apply apply_nonneg
  let K := A*B+D*(4+A)+1
  refine ⟨K,by dsimp [K]; positivity,c,hc,?_⟩
  intro N z v R hN hv hvN hz hzc hR ε P hε hε1 hs hP mode m M hcap
  have hprob (p : z.primesLE) : IsProbabilityMeasure (jumpLaw mode ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have : IsProbabilityMeasure M := by
    unfold M primeModelSum independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let I := Ico N (2*N)
  let b (n : ℕ) := primeBandDifference mode z.primesLE n
  let φ (k : ℤ) := smoothingKernel η R ((k:ℝ)-m)
  let E (k : ℤ) := latticeEnvelope R (k-m)
  have hp : 0 < R := by linarith
  have hk (k : ℤ) : ‖φ k‖ ≤ B := by
    dsimp [φ,smoothingKernel]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hp).mpr hR)).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have HK := H hN hv hvN hz hzc (S:=z.primesLE) (by rfl) mode φ hB hk
  change ‖(∑ n ∈ I, φ (b n)) - (N:ℂ)*∫ k, smoothingKernel η R ((k:ℝ)-m) ∂M‖ ≤ _ at HK
  rw [integral_smoothingKernel_eq M η hR m] at HK
  have HE := H hN hv hvN hz hzc (S:=z.primesLE) (by rfl) mode (fun k ↦ (E k:ℂ))
    (by norm_num : (0:ℝ) ≤ 1) (fun k ↦ by
      change ‖((latticeEnvelope R (k-m) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (latticeEnvelope_range hR _).1]
      exact (latticeEnvelope_range hR (k-m)).2)
  have henv : (∑ n ∈ I, E (b n)) ≤ N*(4*P+A*exp (-c*v)) := by
    have heq : (∑ n ∈ I, (E (b n):ℂ)) - N*∫ k, (E k:ℂ) ∂M =
        ↑((∑ n ∈ I, E (b n)) - N*∫ k, E k ∂M) := by push_cast; rw [integral_complex_ofReal]
    change ‖(∑ n ∈ I, (E (b n):ℂ)) - N*∫ k, (E k:ℂ) ∂M‖ ≤ _ at HE
    rw [heq, Complex.norm_real, Real.norm_eq_abs, one_mul] at HE
    have heM := integral_latticeEnvelope_le M hR hP hcap m
    change (∫ k, E k ∂M) ≤ 4*P at heM
    linarith only [(abs_le.mp HE).2,mul_le_mul_of_nonneg_left heM (Nat.cast_nonneg N)]
  have hpt (n : ℕ) (hn : n ∈ I) :
      ‖φ (modeDifference mode n)-φ (b n)‖ ≤ D*ε*E (b n) := by
    have hnpos : 0 < n := lt_of_lt_of_le (by exact_mod_cast (show (0:ℝ)<N by linarith)) (mem_Ico.mp hn).1
    let h := (modeDifference mode n:ℝ)-b n
    have hlog := log_le_log (show 0 < (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ 2*(N:ℝ) by exact_mod_cast (mem_Ico.mp hn).2)
    have hzL : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
    have hh : |h/R| ≤ ε := by
      rw [abs_div,abs_of_pos hp]
      apply (div_le_div_of_nonneg_right (omitted_difference (by omega : 1<z) hnpos mode) hp.le).trans
      rw [div_div]; exact (div_le_div_of_nonneg_right hlog (mul_nonneg hzL.le hp.le)).trans hs
    have heq : ((b n-m : ℤ):ℝ)+h = (modeDifference mode n:ℝ)-m := by dsimp [h]; push_cast; ring
    have hh' := hpert hp (b n-m) h (hh.trans hε1)
    rw [heq, Int.cast_sub] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD) (latticeEnvelope_range hR _).1)
  have hd : ‖(∑ n ∈ I, φ (modeDifference mode n)) - ∑ n ∈ I, φ (b n)‖ ≤ D*ε*(N*(4*P+A*exp (-c*v))) := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left henv (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd HK) |>.trans
  have hsmall := mul_le_mul_of_nonneg_right hε1
    (show 0 ≤ D*(N:ℝ)*A*exp (-c*v) by positivity)
  have hmain : A*B+D*A ≤ K := by dsimp [K]; linarith
  have hextra : 4*D ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hA.le hB, mul_nonneg hD hA.le]
  nlinarith only [hsmall,mul_le_mul_of_nonneg_right hmain
    (show 0 ≤ (N:ℝ)*exp (-c*v) by positivity),
    mul_le_mul_of_nonneg_right hextra (show 0 ≤ (N:ℝ)*ε*P by positivity)]

/-- Low-frequency contribution of the *actual* difference on every large
integer dyadic interval. The absolute O(U^(-5/8)) error is uniform in m. -/
theorem dyadic_low_frequency (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) (h0 : η 0=1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t=0) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      let R := U^(1/4:ℝ)
      ∀ (mode : PrimeCountMode) (m : ℤ),
      ‖(∑ n ∈ Ico N (2*N), smoothingKernel η R ((modeDifference mode n:ℝ)-m)) -
        (N:ℂ)*(latticeGaussianMass U m : ℂ)‖ ≤ C*N/U^(5/8:ℝ) := by
  obtain ⟨K,hK,c,hc,H⟩ := dyadic_smoothing_reduction hF hT η
  obtain ⟨B,hB,HB⟩ := independent_band_local_limit hM
  obtain ⟨A,hA,HA⟩ := smoothed_independent_band hM η h0 hsupp
  let C := K*(1+4*(B+1))+A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hvt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hut
  have hex := ((tendsto_exp_mul_div_rpow_atTop 10 c hc).comp hvt).eventually_ge_atTop 1
  filter_upwards [hnat.eventually HB,hnat.eventually HA,hut.eventually smoothPair_stage_scales,
    hut.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ), hex] with N hband hsm hsc hu hN hExp
  intro U R mode m
  let v := U^(1/16:ℝ)
  let Z := lowPrimeCutoff N U
  let z := ⌊Z⌋₊
  let M := primeModelSum mode (fun p : z.primesLE ↦ (p:ℕ))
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
  have hS : modelPrimeBand 0 Z = z.primesLE := by
    simp [modelPrimeBand,primesTo,Nat.primesLE_zero,z]
  have hP (k : ℤ) : M.real {k} ≤ (B+1)/v^8 := by
    have HH := hband N hx le_rfl 0 hU.le mode k
    change |(primeModelSum mode (fun p : modelPrimeBand 0 Z ↦ (p:ℕ))).real {k}-_| ≤ B/U at HH
    rw [hS] at HH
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
  have hr := H hN' hv8 hvN hz (hzle.trans_eq hZ) hR (by positivity) hε1 hratio
    (show 0 ≤ (B+1)/v^8 by positivity) mode m hP
  have hm := (hsm N hx le_rfl 0 hU.le mode m).1
  change ‖smoothedPointMass (primeModelSum mode (fun p : modelPrimeBand 0 Z ↦ (p:ℕ))) η R m -
    ↑(latticeGaussianMass U m)‖ ≤ A*R/U at hm
  rw [hS] at hm
  have hm' : ‖(N:ℂ)*smoothedPointMass M η R m - (N:ℂ)*latticeGaussianMass U m‖ ≤ N*(A*R/U) := by
    rw [← mul_sub,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr hm') |>.trans
  rw [hden,hR4,hU16]
  calc
    _ ≤ K*N*(1/v^10+4/v^2*((B+1)/v^8)) + N*(A*v^4/v^16) := by gcongr
    _ = K*N*(1+4*(B+1))/v^10 + (N*A)/v^12 := by field_simp [hv0.ne']
    _ ≤ K*N*(1+4*(B+1))/v^10 + (N*A)/v^10 := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (show 0 ≤ (N:ℝ)*A by positivity) (pow_pos hv0 _)
        (pow_le_pow_right₀ hv1 (by decide : 10≤12)))
    _ = _ := by dsimp [C]; ring

end AllScalesEPSElliott
