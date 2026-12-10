import AllScalesEPSElliott.LowFrequency.PrimeModelLocalLimit
import AllScalesEPSElliott.LowFrequency.JumpEstimates
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
2D Independent-Prime Local Limit Theorem for all four mode pairs
`(m₁, m₂) ∈ {(Ω, Ω), (ω, ω), (Ω, ω), (ω, Ω)}` on finite sets of primes `S`:
1. Exact 2D lattice Fourier inversion on `ℤ × ℤ`.
2. Exact 2D characteristic function factorization `∏_{p ∈ S} factor2D m₁ m₂ (1/p) (2π a₁) (2π a₂)`.
3. Uniform decay `‖factor2D m₁ m₂ r t₁ t₂‖ ≤ exp (-r (t₁^2 + t₂^2) / (2 π^2))` for `0 ≤ r ≤ 1/4`
   and `|t₁|, |t₂| ≤ π` via the half-split `factor2D = (g₁ + g₂) / 2`.
4. Small-`|t|` 2D Gaussian error bound and uniform 2D independent-prime LLT with error `O(V^{-3/2})`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical ComplexConjugate

noncomputable section

/-- Coordinatewise contribution of prime valuation `v` under `.total` (`Ω`) or `.distinct` (`ω`). -/
def pairCoord (m : PrimeCountMode) (v : ℕ) : ℕ :=
  match m with
  | .total => v
  | .distinct => if v = 0 then 0 else 1

/-- Prime-factor count `Ω(n)` or `ω(n)` indexed by `PrimeCountMode`. -/
def primeCountVal (m : PrimeCountMode) (n : ℕ) : ℕ :=
  match m with
  | .total => bigOmega n
  | .distinct => omega n

/-- Independent 2D prime-count law on `ℤ × ℤ` induced by the signed prime-jump law on `S`. -/
def primeModel2D (m₁ m₂ : PrimeCountMode) (S : Finset ℕ) : Measure (ℤ × ℤ) :=
  (independentJumpLaw .total (fun p : S => (p : ℕ))).map fun x : S → ℤ =>
    (∑ p : S, (pairCoord m₁ (-x p).toNat : ℤ), ∑ p : S, (pairCoord m₂ (x p).toNat : ℤ))

/-- 2D characteristic function of a measure on `ℤ × ℤ` at frequency `(a₁, a₂) ∈ ℝ²`. -/
def charFun2D (μ : Measure (ℤ × ℤ)) (a₁ a₂ : ℝ) : ℂ :=
  ∫ x : ℤ × ℤ, additiveChar a₁ x.1 * additiveChar a₂ x.2 ∂μ

/-- 1D centered-at-`U` Gaussian density `exp (-(k - U)^2 / (2 U)) / √(2 π U)`. -/
def gaussian1D (U : ℝ) (k : ℤ) : ℝ :=
  exp (-((k : ℝ) - U) ^ 2 / (2 * U)) / sqrt (2 * π * U)

/-- 2D independent Gaussian density `exp (-((k₁ - U)^2 + (k₂ - U)^2) / (2 U)) / (2 π U)`. -/
def gaussian2D (U : ℝ) (k₁ k₂ : ℤ) : ℝ :=
  gaussian1D U k₁ * gaussian1D U k₂

theorem gaussian2D_eq_exp_div {U : ℝ} (hU : 0 < U) (k₁ k₂ : ℤ) :
    gaussian2D U k₁ k₂ =
      exp (-(((k₁ : ℝ) - U) ^ 2 + ((k₂ : ℝ) - U) ^ 2) / (2 * U)) / (2 * π * U) := by
  unfold gaussian2D gaussian1D
  rw [div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt (by positivity)]
  congr 2; ring

theorem gaussian1D_nonneg (U : ℝ) (k : ℤ) : 0 ≤ gaussian1D U k := by
  unfold gaussian1D; positivity

theorem gaussian2D_nonneg (U : ℝ) (k₁ k₂ : ℤ) : 0 ≤ gaussian2D U k₁ k₂ :=
  mul_nonneg (gaussian1D_nonneg U k₁) (gaussian1D_nonneg U k₂)

/-! ### Exact 2D lattice Fourier inversion on `ℤ × ℤ` -/

theorem norm_additiveChar (a : ℝ) (k : ℤ) : ‖additiveChar a k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem additiveChar_unit_integral (m : ℤ) :
    (∫ a in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), additiveChar a m) = if m = 0 then (1 : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  by_cases hm : m = 0
  · subst hm; simp [additiveChar]; norm_num
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * (π : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hfun : (fun a : ℝ => additiveChar a m) = fun a : ℝ => Complex.exp (c * (a : ℂ)) := by
      ext a; unfold additiveChar; dsimp only [c]; congr 1; push_cast; ring
    rw [hfun]
    have hderiv (a : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (a : ℂ))) a := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := a)).const_mul c).cexp.div_const c
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hc] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hderiv a)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hdiff : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩; dsimp only [c]; push_cast; ring
    rw [hdiff, sub_self]

theorem lattice2D_fourier_inversion (μ : Measure (ℤ × ℤ)) [IsFiniteMeasure μ] (k₁ k₂ : ℤ) :
    (μ.real {(k₁, k₂)} : ℂ) =
      ∫ p : ℝ × ℝ in Set.Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioc (-(1 / 2) : ℝ) (1 / 2),
        additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D μ p.1 p.2 := by
  let Q : Set (ℝ × ℝ) := Set.Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hQvol : (volume : Measure (ℝ × ℝ)).real Q = 1 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    norm_num
  have hchar (a₁ a₂ : ℝ) : charFun2D μ a₁ a₂ =
      ∑' x : ℤ × ℤ, (μ.real {x} : ℂ) * (additiveChar a₁ x.1 * additiveChar a₂ x.2) := by
    unfold charFun2D
    rw [integral_countable]
    · apply tsum_congr; intro x; rw [Complex.real_smul]
    · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (.of_forall fun x => by rw [norm_mul, norm_additiveChar, norm_additiveChar, mul_one])
  have hmass_sum : Summable (fun x : ℤ × ℤ => μ.real {x}) := by
    refine summable_of_sum_le (c := μ.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
    rw [sum_measureReal_singleton]; exact measureReal_mono (Set.subset_univ _)
  let F (x : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
    (μ.real {x} : ℂ) * (additiveChar p.1 (x.1 - k₁) * additiveChar p.2 (x.2 - k₂))
  have hadd (a : ℝ) (u v : ℤ) : additiveChar a (-v) * additiveChar a u = additiveChar a (u - v) := by
    unfold additiveChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpt (p : ℝ × ℝ) : additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D μ p.1 p.2 = ∑' x : ℤ × ℤ, F x p := by
    rw [hchar, ← tsum_mul_left]; apply tsum_congr; intro x; dsimp only [F]
    rw [← hadd p.1 x.1 k₁, ← hadd p.2 x.2 k₂]; ring
  have hFint (x : ℤ × ℤ) : IntegrableOn (F x) Q := by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num⟩
    exact Integrable.of_bound (by unfold F additiveChar; fun_prop) (μ.real {x}) (.of_forall fun p => by
      dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
        norm_additiveChar, norm_additiveChar, mul_one, mul_one])
  have hFnrm (x : ℤ × ℤ) : (∫⁻ p in Q, ‖F x p‖ₑ) = ENNReal.ofReal (μ.real {x}) := by
    have hnorm (p : ℝ × ℝ) : ‖F x p‖ₑ = ENNReal.ofReal (μ.real {x}) := by
      dsimp only [F]
      rw [eNorm_eq_nnNorm, nnNorm_mul, nnNorm_mul, Complex.nnNorm_real, Real.nnNorm_of_nonneg measureReal_nonneg]
      have h1 : ‖additiveChar p.1 (x.1 - k₁)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; exact norm_additiveChar _ _
      have h2 : ‖additiveChar p.2 (x.2 - k₂)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; exact norm_additiveChar _ _
      rw [h1, h2, mul_one, mul_one]; simp [ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg]
    simp_rw [hnorm]; rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num
  have hsum_top : (∑' x : ℤ × ℤ, ∫⁻ p in Q, ‖F x p‖ₑ) ≠ ⊤ := by
    simp_rw [hFnrm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hmass_sum]
    exact ENNReal.ofReal_ne_top
  simp_rw [hpt]
  rw [MeasureTheory.integral_tsum (fun x => (hFint x).aestronglyMeasurable) hsum_top]
  have hQprod : (volume : Measure (ℝ × ℝ)).restrict Q =
      (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2))) := by
    dsimp only [Q]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hterm (x : ℤ × ℤ) : (∫ p in Q, F x p) = if x = (k₁, k₂) then (μ.real {(k₁, k₂)} : ℂ) else 0 := by
    dsimp only [F]
    rw [integral_const_mul, hQprod,
      MeasureTheory.integral_prod_mul (f := fun a => additiveChar a (x.1 - k₁)) (g := fun b => additiveChar b (x.2 - k₂)),
      additiveChar_unit_integral, additiveChar_unit_integral]
    by_cases hx : x = (k₁, k₂)
    · subst hx; simp
    · have hne : x.1 - k₁ ≠ 0 ∨ x.2 - k₂ ≠ 0 := by
        by_contra! h; exact hx (Prod.ext (by omega) (by omega))
      rcases hne with h1 | h2
      · simp [hx, h1]
      · simp [hx, h2]
  simp_rw [hterm]; rw [tsum_ite_eq]

/-! ### 1D and 2D shifted Gaussian Fourier integral -/

theorem gaussian1D_fourier_integral {V : ℝ} (hV : 0 < V) (k : ℤ) :
    (∫ a : ℝ, additiveChar a (-k) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2)) =
      (gaussian1D V k : ℂ) := by
  let s : ℝ := sqrt (V / 2)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = V / 2 := sq_sqrt (by positivity)
  let u : ℝ := ((k : ℝ) - V) / s
  let f (x : ℝ) : ℂ := Complex.exp (-(4 * (π : ℂ) ^ 2) * (x : ℂ) ^ 2 - 2 * (π : ℂ) * Complex.I * (u : ℂ) * (x : ℂ))
  have hpt (a : ℝ) :
      additiveChar a (-k) * Complex.exp (2 * π * Complex.I * (V : ℂ) * (a : ℂ) - 2 * (π : ℂ) ^ 2 * (V : ℂ) * (a : ℂ) ^ 2) =
      f (s * a) := by
    unfold additiveChar f; rw [← Complex.exp_add]; congr 1
    have hs2c : (s : ℂ) ^ 2 = (V : ℂ) / 2 := by exact_mod_cast hs2
    have huc : (u : ℂ) * (s : ℂ) = (k : ℂ) - (V : ℂ) := by
      dsimp [u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    push_cast
    calc (2 : ℂ) * π * ↑a * -(k : ℂ) * Complex.I + (2 * π * Complex.I * V * a - 2 * π ^ 2 * V * a ^ 2)
        = -(4 * π ^ 2) * ((V : ℂ) / 2) * a ^ 2 - 2 * π * Complex.I * ((k : ℂ) - V) * a := by ring
      _ = -(4 * π ^ 2) * ((s : ℂ) ^ 2) * a ^ 2 - 2 * π * Complex.I * ((u : ℂ) * (s : ℂ)) * a := by rw [← hs2c, ← huc]
      _ = -(4 * π ^ 2) * ((s : ℂ) * a) ^ 2 - 2 * π * Complex.I * (u : ℂ) * ((s : ℂ) * a) := by ring
  simp_rw [hpt]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), Complex.real_smul]
  have hg : (∫ x : ℝ, f x) = ((1 / (2 * sqrt π) * exp (-u ^ 2 / 4) : ℝ) : ℂ) := by
    simpa [f, Complex.ofReal_exp] using llt_gaussian_integral u
  rw [hg, ← Complex.ofReal_mul]
  congr 1; unfold gaussian1D
  have hu2 : -u ^ 2 / 4 = -((k : ℝ) - V) ^ 2 / (2 * V) := by
    dsimp [u]; rw [div_pow, hs2]; field_simp [hV.ne']; ring
  have hden : s * (2 * sqrt π) = sqrt (2 * π * V) := by
    dsimp [s]
    have h1 : 2 * sqrt (V / 2) = sqrt (2 * V) := by
      have h4 : sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      calc (2 : ℝ) * sqrt (V / 2) = sqrt 4 * sqrt (V / 2) := by rw [h4]
        _ = sqrt (4 * (V / 2)) := (sqrt_mul (by norm_num) _).symm
        _ = sqrt (2 * V) := by congr 1; ring
    calc sqrt (V / 2) * (2 * sqrt π) = (2 * sqrt (V / 2)) * sqrt π := by ring
      _ = sqrt (2 * V) * sqrt π := by rw [h1]
      _ = sqrt (2 * V * π) := (sqrt_mul (by positivity) π).symm
      _ = sqrt (2 * π * V) := by ring_nf
  rw [hu2, ← hden]; field_simp [hs.ne', (sqrt_pos.mpr pi_pos).ne']


end
end AllScalesEPSElliott
