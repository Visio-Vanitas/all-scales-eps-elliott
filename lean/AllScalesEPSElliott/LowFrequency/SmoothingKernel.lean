import AllScalesEPSElliott.LowFrequency.FourierCutoffAndPoisson
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Real Complex Filter
open scoped FourierTransform SchwartzMap

/-- One even cutoff that is exactly one on the required inner interval. -/
theorem exists_eps_cutoff : ∃ η : 𝓢(ℝ, ℂ), Function.Even (η : ℝ → ℂ) ∧
    (∀ t : ℝ, |t| ≤ 1 → η t = 1) ∧ (∀ t : ℝ, 2 < |t| → η t = 0) ∧
    (∀ t : ℝ, η t = ((η t).re : ℂ)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hcompact : HasCompactSupport (fun x : ℝ ↦ ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp)
  let η := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨η, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · change ((b (-t) : ℝ) : ℂ) = b t
    rw [b.neg]
  · change ((b t : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    simpa [b, Metric.mem_closedBall, Real.dist_eq] using ht
  · change ((b t : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    simpa [b, Real.dist_eq] using ht.le
  · rfl

/-- Fourier cutoff kernel in cycles per unit, sampled on the rescaled lattice. -/
noncomputable def smoothingKernel (η : 𝓢(ℝ, ℂ)) (R : ℝ) (x : ℝ) : ℂ :=
  (R : ℂ)⁻¹ * (𝓕 η) (x/R)

theorem smoothingKernel_eq_angular (η : 𝓢(ℝ, ℂ)) (R x : ℝ) :
    smoothingKernel η R x = (1/(R:ℂ)) * angularFourier η (2*π*x/R) := by
  rw [smoothingKernel, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    one_div, angularFourier]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, mul_comm]
  congr 3
  push_cast
  ring

theorem smoothingKernel_normalized (η : 𝓢(ℝ, ℂ)) (hzero : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) {R : ℝ} (hR : 2 < R) :
    (∑' j : ℤ, smoothingKernel η R j) = 1 := by
  simpa only [smoothingKernel_eq_angular] using fourier_cutoff_poisson η hzero hsupp hR

/-- A positive integrable majorant on the rescaled lattice. -/
noncomputable def latticeEnvelope (R : ℝ) (j : ℤ) : ℝ := R/(R+|(j : ℝ)|)^2

theorem latticeEnvelope_bound {R : ℝ} (hR : 1 ≤ R) :
    Summable (latticeEnvelope R) ∧ (∑' j : ℤ, latticeEnvelope R j) ≤ 4 := by
  have hp : 0 < R := by linarith
  let a (n : ℕ) := R/(R+n)^2
  let b (n : ℕ) := 2*R/(R+n)
  have hstep (n : ℕ) : a n ≤ b n - b (n+1) := by
    dsimp [a,b]; push_cast
    field_simp
    nlinarith only [hR, Nat.cast_nonneg (α:=ℝ) n]
  have hb (N : ℕ) : ∑ n ∈ Finset.range N, a n ≤ 2 := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (b n - b (n+1)) := Finset.sum_le_sum (fun i _ ↦ hstep i)
      _ = b 0 - b N := Finset.sum_range_sub' b N
      _ ≤ _ := by dsimp [b]; simp [hp.ne']; positivity
  have hnon (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hs := summable_of_sum_range_le hnon hb
  have hsum := Real.tsum_le_of_sum_range_le hnon hb
  have h₁ (n : ℕ) : latticeEnvelope R n = a n := by simp [a,latticeEnvelope]
  have h₂ (n : ℕ) : latticeEnvelope R (-(n:ℤ)) = a n := by simp [a,latticeEnvelope]
  have sp : Summable (fun n : ℕ ↦ latticeEnvelope R n) := by simpa only [h₁] using hs
  have sn : Summable (fun n : ℕ ↦ latticeEnvelope R (-n)) := by simpa only [h₂] using hs
  refine ⟨sp.of_nat_of_neg sn, ?_⟩
  rw [sp.tsum_of_nat_of_neg sn]
  simp only [h₁,h₂]
  have hz : 0 ≤ latticeEnvelope R 0 := by dsimp [latticeEnvelope]; positivity
  linarith only [hz, hsum]

private theorem envelope_scale {R : ℝ} (hR : 0 < R) (j : ℤ) :
    latticeEnvelope R j = R⁻¹ / (1 + |(j:ℝ)/R|)^2 := by
  rw [latticeEnvelope, abs_div, abs_of_pos hR]
  field_simp [hR.ne']

/-- Absolute zeroth and first moments of the kernel are controlled by one
summable envelope, with constants independent of the scale R. -/
theorem smoothingKernel_weight (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R → ∀ j : ℤ,
      ‖smoothingKernel η R j‖ * (1 + |(j:ℝ)/R|) ≤ K * latticeEnvelope R j := by
  let F := 𝓕 η
  let K := 2^(3:ℕ) * (Finset.Iic (3,0)).sup (fun k ↦ SchwartzMap.seminorm ℝ k.1 k.2) F
  have HK (t : ℝ) : (1 + |t|)^3 * ‖F t‖ ≤ K := by
    simpa [K,Real.norm_eq_abs] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(3,0)) le_rfl le_rfl F t
  refine ⟨K, (mul_nonneg (by positivity) (norm_nonneg _)).trans (HK 0), ?_⟩
  intro R hR j
  rw [smoothingKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    envelope_scale hR]
  let v := 1 + |(j:ℝ)/R|
  have hv : 0 < v := by dsimp [v]; positivity
  change R⁻¹*‖F _‖*v ≤ K*(R⁻¹/v^2)
  rw [mul_assoc, show K*(R⁻¹/v^2) = R⁻¹*(K/v^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hR).le
  rw [le_div_iff₀ (sq_pos_of_pos hv)]
  calc _ = v^3*‖F ((j:ℝ)/R)‖ := by ring
       _ ≤ _ := HK _

/-- The mean-value bound is valid for shifts chosen separately at every
integer, with no independence between the shift and the prime-factor count. -/
theorem smoothingKernel_perturb (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R → ∀ (j : ℤ) (h : ℝ), |h/R| ≤ 1 →
      ‖smoothingKernel η R (j+h) - smoothingKernel η R j‖ ≤
        K * |h/R| * latticeEnvelope R j := by
  obtain ⟨K,hK,H⟩ := schwartz_shift_bound (𝓕 η) 2
  refine ⟨K,hK,?_⟩
  intro R hR j h hh
  rw [smoothingKernel, smoothingKernel, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR, add_div, envelope_scale hR]
  apply (mul_le_mul_of_nonneg_left (H ((j:ℝ)/R) (h/R) hh) (inv_pos.mpr hR).le).trans_eq
  ring

end AllScalesEPSElliott
