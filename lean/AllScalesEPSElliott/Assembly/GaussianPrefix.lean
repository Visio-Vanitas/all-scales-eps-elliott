import AllScalesEPSElliott.Assembly.PrefixCounts
import AllScalesEPSElliott.LowFrequency.SmoothedModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Real
noncomputable section

def gaussianDensity (u : ℝ) (m : ℤ) : ℝ :=
  latticeGaussianMass u m

private theorem gaussian_reparam {u : ℝ} (hu : 0 < u) (m : ℤ) :
    gaussianDensity u m = 1/(√u*(2*√π)) * exp (-((m:ℝ)/√u)^2/4) := by
  rw [gaussianDensity, latticeGaussianMass, sqrt_mul pi_pos.le, div_pow, sq_sqrt hu.le]
  have he : -((m:ℝ)^2/u)/4 = -((m:ℝ)^2)/(4*u) := by ring
  rw [he]
  ring

/-- A comparison independent of the lattice displacement. -/
theorem gaussian_variance_error {U V : ℝ} (hU : 0 < U) (hhalf : U/2 ≤ V) (m : ℤ) :
    |gaussianDensity V m - gaussianDensity U m| ≤ 12*|V-U|/(√U)^3 := by
  have hV : 0 < V := by linarith
  have hs : √U/2 ≤ √V := by
    nlinarith only [sq_sqrt hU.le, sq_sqrt hV.le, hhalf,
      sq_nonneg (√V-√U/2), sqrt_nonneg V, sqrt_nonneg U,
      mul_self_le_mul_self_iff (sqrt_nonneg V) (show 0 ≤ √U/2 by positivity)]
  have h := llt_gaussian_scale_error (sqrt_pos.mpr hU) hs m
  rw [gaussian_reparam hV, gaussian_reparam hU]
  simpa only [sq_sqrt hU.le, sq_sqrt hV.le] using h

/-- The variance can be frozen at the outer scale uniformly in the integer
displacement, even on the last retained half-open interval. -/
theorem dyadic_gaussian_variation {X x : ℝ} (hX : 16 ≤ X)
    (hu : 2*log 4 ≤ log (log X)) (hx : x ∈ Set.Icc (√X/2) (X/2)) (m : ℤ) :
    |gaussianDensity (log (log x)) m - gaussianDensity (log (log X)) m| ≤
      12 * log 4 / (√(log (log X))) ^ 3 := by
  let U := log (log X)
  let V := log (log x)
  obtain ⟨hlo,hhi⟩ := dyadic_loglog_variation hX hx
  change U-log 4 ≤ V at hlo
  change V ≤ U at hhi
  change 2*log 4 ≤ U at hu
  have hU : 0 < U := by linarith [log_pos (by norm_num : (1:ℝ)<4)]
  apply (gaussian_variance_error hU (by linarith : U/2 ≤ V) m).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  gcongr
  linarith only [hlo]

/-- Pass a dyadic absolute-error LLT with varying Gaussian to the closed
prefix count. The sole endpoint discrepancy is at most one integer. -/
theorem countDiff_prefix_of_dyadic_gaussian {X E : ℝ} (hX : 16 ≤ X)
    (hu : 2*log 4 ≤ log (log X)) (hE : 0 ≤ E) (f : ℕ → ℕ) (m : ℤ)
    (h : ∀ x ∈ Set.Icc (√X/2) (X/2),
      |(dyadicDiffCount f m x:ℝ) - x*gaussianDensity (log (log x)) m| ≤ x*E) :
    |(countDiff f X m:ℝ) - X*gaussianDensity (log (log X)) m| ≤
      1 + (X*(E + 12*log 4 / (√(log (log X)))^3) + √X*(1+|gaussianDensity (log (log X)) m|)) := by
  apply countDiff_of_dyadic (by linarith) (add_nonneg hE (by positivity)) f m
  intro x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  apply (abs_sub_le _ (x*gaussianDensity (log (log x)) m) _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg hx0, mul_add]
  exact add_le_add (h x hx) (mul_le_mul_of_nonneg_left (dyadic_gaussian_variation hX hu hx m) hx0)

end
end AllScalesEPSElliott
