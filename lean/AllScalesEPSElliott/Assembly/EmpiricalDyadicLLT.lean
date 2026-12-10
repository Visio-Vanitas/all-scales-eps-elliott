import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.LowFrequency.DyadicSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Finset Real MeasureTheory
open scoped SchwartzMap ComplexConjugate
noncomputable section

/-- The normalized distribution of the actual difference at n ∈ [N,2N). -/
def dyadicDifferenceLaw (N : ℕ) (mode : PrimeCountMode) : Measure ℤ :=
  ENNReal.ofReal ((N:ℝ)⁻¹) • ∑ n ∈ Ico N (2*N), Measure.dirac (modeDifference mode n)

instance (N : ℕ) (mode : PrimeCountMode) : IsFiniteMeasure (dyadicDifferenceLaw N mode) := by
  constructor
  simp [dyadicDifferenceLaw]
  finiteness

theorem dyadicDifferenceLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (mode : PrimeCountMode) (g : ℤ → E) :
    (∫ j, g j ∂dyadicDifferenceLaw N mode) =
      (N:ℝ)⁻¹ • ∑ n ∈ Ico N (2*N), g (modeDifference mode n) := by
  rw [dyadicDifferenceLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by finiteness))]
  simp only [integral_dirac]

theorem dyadicDifferenceLaw_probability {N : ℕ} (hN : 0 < N) (mode : PrimeCountMode) :
    IsProbabilityMeasure (dyadicDifferenceLaw N mode) := by
  constructor
  rw [dyadicDifferenceLaw, smul_apply, sum_apply, smul_eq_mul]
  simp [Nat.card_Ico, show 2*N-N=N by omega, ENNReal.ofReal_inv_of_pos (show 0 < (N:ℝ) by exact_mod_cast hN)]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

def dyadicDifferenceCount (N : ℕ) (mode : PrimeCountMode) (m : ℤ) : ℕ :=
  ((Ico N (2*N)).filter (fun n ↦ modeDifference mode n = m)).card

theorem dyadicDifferenceLaw_mass (N : ℕ) (mode : PrimeCountMode) (m : ℤ) :
    (dyadicDifferenceLaw N mode).real {m} = (dyadicDifferenceCount N mode m:ℝ)/N := by
  rw [← integral_indicator_one (measurableSet_singleton m), dyadicDifferenceLaw_integral]
  simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, Finset.sum_boole]
  rw [dyadicDifferenceCount,div_eq_mul_inv,mul_comm]

/-- Orientation agrees with g(n) conjugate(g(n+1)). -/
def dyadicPhaseCorrelation (N : ℕ) (mode : PrimeCountMode) (a : ℝ) : ℂ :=
  (N:ℂ)⁻¹ * ∑ n ∈ Ico N (2*N),
    additiveChar a (modeCount mode n) * conj (additiveChar a (modeCount mode (n+1)))

theorem dyadicDifferenceLaw_char (N : ℕ) (mode : PrimeCountMode) (a : ℝ) :
    charFun ((dyadicDifferenceLaw N mode).map ((↑) : ℤ → ℝ)) (2*π*a) =
      dyadicPhaseCorrelation N mode (-a) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    dyadicDifferenceLaw_integral,dyadicPhaseCorrelation,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp [additiveChar,modeDifference]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
  ring

theorem dyadicDifferenceLaw_smoothed {N : ℕ} (mode : PrimeCountMode) (η : 𝓢(ℝ,ℂ))
    {R : ℝ} (hR : 1 ≤ R) (m : ℤ) :
    smoothedPointMass (dyadicDifferenceLaw N mode) η R m =
      (N:ℂ)⁻¹ * ∑ n ∈ Ico N (2*N), smoothingKernel η R ((modeDifference mode n:ℝ)-m) := by
  rw [← integral_smoothingKernel_eq _ η hR m, dyadicDifferenceLaw_integral,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast]

/-- The ordinary dyadic LLT follows from the remaining two-point phase
correlation estimate. Its only extra premise specifies the arithmetic sum
itself on precisely the required frequency range. -/
theorem dyadic_llt_of_high_frequency (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput)
    (hhigh : ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      ∀ (mode : PrimeCountMode) (a : ℝ), 1/U^(1/4:ℝ) ≤ |a| → |a| ≤ 1/2 →
        ‖dyadicPhaseCorrelation N mode a‖ ≤ B*exp (-c*sqrt U)) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ (mode : PrimeCountMode) (m : ℤ),
      let U := log (log N)
      |(dyadicDifferenceCount N mode m:ℝ)/N - latticeGaussianMass U m| ≤ C/U^(5/8:ℝ) := by
  obtain ⟨η,heven,hone,hoff,_⟩ := exists_eps_cutoff
  obtain ⟨A,hA,Hlow⟩ := dyadic_low_frequency hF hT hM η (hone 0 (by norm_num)) hoff
  obtain ⟨c,hc,B,hB,Hhigh⟩ := hhigh
  let M := 1+SchwartzMap.seminorm ℝ 0 0 η
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M*B+A,by positivity,?_⟩
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hrt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hut
  have hst := tendsto_sqrt_atTop.comp hut
  have hex := ((tendsto_exp_mul_div_rpow_atTop (5/4) c hc).comp hst).eventually_ge_atTop 1
  filter_upwards [Hlow,Hhigh,hrt.eventually_gt_atTop 4,hut.eventually_gt_atTop 0,hex,
    eventually_gt_atTop (0:ℕ)] with N hl hh hR hU he hN
  intro mode m U
  let R := U^(1/4:ℝ)
  change 4 < R at hR
  change 0 < U at hU
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let μ := dyadicDifferenceLaw N mode
  have hpow : (sqrt U)^(5/4:ℝ) = U^(5/8:ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul hU.le]; norm_num
  have hx : exp (-c*sqrt U) ≤ 1/U^(5/8:ℝ) := by
    change 1 ≤ exp (c*sqrt U)/(sqrt U)^(5/4:ℝ) at he
    rw [hpow,le_div_iff₀ (by positivity),one_mul] at he
    rw [neg_mul,exp_neg,one_div]; exact inv_anti₀ (by positivity) he
  have h := point_mass_unsmoothing μ η heven hone hoff hR (by positivity : 0 ≤ B*exp (-c*sqrt U))
    (fun a ha ha' ↦ by
      rw [dyadicDifferenceLaw_char]
      exact hh mode (-a) (by rw [abs_neg]; exact ha) (by simpa using ha')) m
  have hs := hl mode m
  change ‖(∑ n ∈ Ico N (2*N), smoothingKernel η R ((modeDifference mode n:ℝ)-m)) -
    (N:ℂ)*(latticeGaussianMass U m:ℂ)‖ ≤ A*N/U^(5/8:ℝ) at hs
  have hlow : ‖smoothedPointMass μ η R m - (latticeGaussianMass U m:ℂ)‖ ≤ A/U^(5/8:ℝ) := by
    rw [dyadicDifferenceLaw_smoothed mode η (by linarith)]
    let Q := ∑ n ∈ Ico N (2*N), smoothingKernel η R ((modeDifference mode n:ℝ)-m)
    change ‖(N:ℂ)⁻¹*Q - _‖ ≤ _
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show (N:ℂ)⁻¹*Q - (latticeGaussianMass U m:ℂ) =
      (N:ℂ)⁻¹*(Q - N*latticeGaussianMass U m) by field_simp, norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hs (inv_pos.mpr hN').le).trans_eq (by field_simp)
  have hsum := (norm_sub_le_norm_sub_add_norm_sub (μ.real {m}:ℂ)
    (smoothedPointMass μ η R m) (latticeGaussianMass U m:ℂ)).trans (add_le_add h hlow)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,dyadicDifferenceLaw_mass] at hsum
  apply hsum.trans
  change M*(B*exp (-c*sqrt U))+_ ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hB.le) hM0) le_rfl).trans_eq (by ring)

end
end AllScalesEPSElliott
