import AllScalesEPSElliott.Applications.Joint2DFourierCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Per-prime 2D characteristic factor bounds and uniform 2D independent-prime LLT with error `O(V^{-3/2})`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Per-prime 2D characteristic factor and uniform decay / Gaussian approximation -/

private def halfModeTerm (m : PrimeCountMode) (r t : ℝ) : ℂ :=
  match m with
  | .total => ((1 - r : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) / (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  | .distinct => (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- Exact per-prime 2D characteristic factor for `(pairCoord m₁ (-x).toNat, pairCoord m₂ x.toNat)`. -/
def factor2D (m₁ m₂ : PrimeCountMode) (r t₁ t₂ : ℝ) : ℂ :=
  ((1 - 2 * r : ℝ) : ℂ) + halfModeTerm m₁ r t₁ + halfModeTerm m₂ r t₂

theorem continuous_factor2D (m₁ m₂ : PrimeCountMode) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Continuous (fun p : ℝ × ℝ => factor2D m₁ m₂ r (2 * π * p.1) (2 * π * p.2)) := by
  have hne (t : ℝ) : 1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := by
    intro h0
    have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      have := eq_of_sub_eq_zero h0; rw [← this, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith
  unfold factor2D halfModeTerm
  cases m₁ <;> cases m₂ <;> fun_prop (disch := intro x; exact hne _)

private theorem halfModeTerm_sum (m : PrimeCountMode) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    HasSum (fun j : ℕ => ((jumpMass .total (p : ℝ)⁻¹ ((j + 1 : ℕ) : ℤ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((pairCoord m (j + 1) : ℕ) : ℂ)))
      (halfModeTerm m (p : ℝ)⁻¹ t) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr : r ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  have hr1 : r < 1 := by linarith
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hmass (j : ℕ) : jumpMass .total r ((j + 1 : ℕ) : ℤ) = (1 - r) * r ^ (j + 1) := by
    dsimp only [r]
    have hna : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := by omega
    rw [← jumpLaw_singleton .total hr0 hr, prime_jump_cardinality_law .total p hp,
      ite_eq_right (by positivity : ((j + 1 : ℕ) : ℤ) ≠ 0), hna]
  cases m
  · dsimp only [halfModeTerm, pairCoord]
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (((1 - r : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
    convert hgeom using 1
    · ext j; rw [hmass j]; push_cast
      rw [mul_pow, ← Complex.exp_nat_mul, pow_succ]
      have hexp : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ))) =
          Complex.exp (Complex.I * (t : ℂ) * ((j : ℂ) + 1)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((1 - (r : ℂ)) * ((r : ℂ) ^ j * (r : ℂ))) * Complex.exp (Complex.I * (t : ℂ) * ((j : ℂ) + 1))
          = (1 - (r : ℂ)) * (r : ℂ) * (r : ℂ) ^ j * (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ)))) := by
            rw [hexp]; ring
        _ = ((1 - (r : ℂ)) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ)))) := by
            ring
    · rw [div_eq_mul_inv]
  · dsimp only [halfModeTerm, pairCoord]
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 - r) * r)
    have hgeom_r : HasSum (fun j : ℕ => jumpMass .total r ((j + 1 : ℕ) : ℤ)) r := by
      convert hgeom using 1
      · ext j; rw [hmass j, pow_succ]; ring
      · field_simp [(sub_pos.mpr hr1).ne']
    have hgeom_c := (Complex.ofRealCLM.hasSum hgeom_r).mul_right (Complex.exp (Complex.I * (t : ℂ)))
    convert hgeom_c using 1
    · ext j; dsimp only [r]; simp [Complex.ofRealCLM_apply]
    · dsimp only [r]; simp [Complex.ofRealCLM_apply]

theorem charFun2D_primeModel2D (m₁ m₂ : PrimeCountMode) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a₁ a₂ : ℝ) :
    charFun2D (primeModel2D m₁ m₂ S) a₁ a₂ =
      ∏ p : S, factor2D m₁ m₂ ((p : ℕ) : ℝ)⁻¹ (2 * π * a₁) (2 * π * a₂) := by
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hS p p.2).two_le))
  unfold charFun2D primeModel2D
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  let f (p : S) (x : ℤ) : ℂ :=
    additiveChar a₁ (pairCoord m₁ (-x).toNat : ℤ) * additiveChar a₂ (pairCoord m₂ x.toNat : ℤ)
  have hprod (x : S → ℤ) :
      additiveChar a₁ (∑ p : S, (pairCoord m₁ (-x p).toNat : ℤ)) *
        additiveChar a₂ (∑ p : S, (pairCoord m₂ (x p).toNat : ℤ)) = ∏ p : S, f p (x p) := by
    rw [Finset.prod_mul_distrib]; congr 1 <;>
      · unfold additiveChar; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hprod]
  rw [independentJumpLaw, integral_fintype_prod_eq_prod (f := f)]
  apply Finset.prod_congr rfl; intro p _
  have hr0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ := by positivity
  have hr : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hS p p.2).two_le)
  rw [jumpLaw, integral_sum_dirac (by simp)]
  have hpt (j : ℤ) : (ENNReal.ofReal (jumpMass .total ((p : ℕ) : ℝ)⁻¹ j)).toReal • f p j =
      ((jumpMass .total ((p : ℕ) : ℝ)⁻¹ j : ℝ) : ℂ) * f p j := by
    have hnn : 0 ≤ jumpMass .total ((p : ℕ) : ℝ)⁻¹ j := by
      rw [← jumpLaw_singleton .total hr0 hr]; exact measureReal_nonneg
    rw [ENNReal.toReal_ofReal hnn, Complex.real_smul]
  simp_rw [hpt]
  have hpos := halfModeTerm_sum m₂ (hS p p.2) (2 * π * a₂)
  have hneg := halfModeTerm_sum m₁ (hS p p.2) (2 * π * a₁)
  have hpos' : HasSum (fun j : ℕ => ((jumpMass .total ((p : ℕ) : ℝ)⁻¹ ((j : ℤ) + 1) : ℝ) : ℂ) * f p ((j : ℤ) + 1))
      (halfModeTerm m₂ ((p : ℕ) : ℝ)⁻¹ (2 * π * a₂)) := by
    convert hpos using 1; ext j
    have hjeq : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    rw [hjeq]; congr 1
    have hneg0 : (-((j : ℤ) + 1)).toNat = 0 := by omega
    have hpos1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    simp only [f, hneg0, hpos1, pairCoord]; cases m₁ <;> cases m₂ <;> simp [additiveChar] <;>
      · congr 1; ring
  have hneg' : HasSum (fun j : ℕ => ((jumpMass .total ((p : ℕ) : ℝ)⁻¹ (-((j : ℤ) + 1)) : ℝ) : ℂ) * f p (-((j : ℤ) + 1)))
      (halfModeTerm m₁ ((p : ℕ) : ℝ)⁻¹ (2 * π * a₁)) := by
    convert hneg using 1; ext j
    have hjeq : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    rw [jumpMass_neg, hjeq]; congr 1
    have hneg1 : (-(-((j : ℤ) + 1))).toNat = j + 1 := by omega
    have hpos0 : (-((j : ℤ) + 1)).toNat = 0 := by omega
    simp only [f, hneg1, hpos0, pairCoord]; cases m₁ <;> cases m₂ <;> simp [additiveChar] <;>
      · congr 1; ring
  have hall := hpos'.of_add_one_of_neg_add_one hneg' (f := fun j : ℤ => ((jumpMass .total ((p : ℕ) : ℝ)⁻¹ j : ℝ) : ℂ) * f p j)
  rw [hall.tsum_eq]
  have hf0 : f p 0 = 1 := by simp only [f, neg_zero, Int.toNat_zero, pairCoord]; cases m₁ <;> cases m₂ <;> simp [additiveChar]
  rw [hf0, mul_one, show jumpMass .total ((p : ℕ) : ℝ)⁻¹ 0 = 1 - 2 * ((p : ℕ) : ℝ)⁻¹ by simp [jumpMass]]
  unfold factor2D; ring

/-- Half-split uniform decay: `‖factor2D m₁ m₂ r t₁ t₂‖ ≤ exp (-r (t₁^2 + t₂^2) / (2 π^2))`
for EVERY `0 ≤ r ≤ 1/4` (`p ≥ 5`) and `|t₁|, |t₂| ≤ π`! -/
theorem norm_factor2D_le (m₁ m₂ : PrimeCountMode) {r t₁ t₂ : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (ht₁ : |t₁| ≤ π) (ht₂ : |t₂| ≤ π) :
    ‖factor2D m₁ m₂ r t₁ t₂‖ ≤ exp (-r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) := by
  have hhalf (m : PrimeCountMode) (t : ℝ) (ht : |t| ≤ π) :
      ‖((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m r t‖ ≤ 1 - r * (1 - cos t) / 2 := by
    have hc1 : 0 ≤ 1 - cos t := sub_nonneg.mpr (cos_le_one t)
    have hc2 : 1 - cos t ≤ 2 := by linarith [neg_one_le_cos t]
    have hsq_le : ‖((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m r t‖ ^ 2 ≤ 1 - r * (1 - cos t) := by
      cases m
      · dsimp only [halfModeTerm]
        have hden_ne : (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := by
          intro h0
          have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
            have := eq_of_sub_eq_zero h0; rw [← this, norm_one]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
            show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
          linarith
        have hrat : ((1 - 2 * r : ℝ) : ℂ) + 2 * (((1 - r : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) /
            (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            (((1 - 2 * r : ℝ) : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
          field_simp [hden_ne]; push_cast; ring
        rw [hrat, norm_div, div_pow]
        have hnum : ‖((1 - 2 * r : ℝ) : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 =
            (1 - r) ^ 2 - 2 * r * (1 - 2 * r) * (1 - cos t) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : (((1 - 2 * r : ℝ) : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re = 1 - 2 * r + r * cos t := by
            simp [Complex.exp_re, Complex.exp_im]
          have him : (((1 - 2 * r : ℝ) : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im = r * sin t := by
            simp [Complex.exp_re, Complex.exp_im]
          rw [hre, him]; nlinarith [sin_sq_add_cos_sq t]
        have hden : ‖1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - cos t) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re = 1 - r * cos t := by
            simp [Complex.exp_re, Complex.exp_im]
          have him : (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im = -(r * sin t) := by
            simp [Complex.exp_re, Complex.exp_im]
          rw [hre, him]; nlinarith [sin_sq_add_cos_sq t]
        have hdpos : 0 < (1 - r) ^ 2 + 2 * r * (1 - cos t) := by nlinarith [sq_nonneg (1 - r)]
        rw [hnum, hden, div_le_iff₀ hdpos]
        have hfac : 4 * (1 - r) ≥ (1 + r) ^ 2 := by nlinarith
        have hden_le : (1 - r) ^ 2 + 2 * r * (1 - cos t) ≤ (1 + r) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hr0 hc1]
      · dsimp only [halfModeTerm]
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (((1 - 2 * r : ℝ) : ℂ) + 2 * ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re = 1 - 2 * r + 2 * r * cos t := by
          simp [Complex.exp_re, Complex.exp_im]; ring
        have him : (((1 - 2 * r : ℝ) : ℂ) + 2 * ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im = 2 * r * sin t := by
          simp [Complex.exp_re, Complex.exp_im]; ring
        rw [hre, him]
        have hid : (1 - 2 * r + 2 * r * cos t) * (1 - 2 * r + 2 * r * cos t) + (2 * r * sin t) * (2 * r * sin t) =
            1 - 4 * r * (1 - 2 * r) * (1 - cos t) := by
          calc (1 - 2 * r + 2 * r * cos t) * (1 - 2 * r + 2 * r * cos t) + (2 * r * sin t) * (2 * r * sin t)
              = (1 - 2 * r) ^ 2 + 4 * r * (1 - 2 * r) * cos t + 4 * r ^ 2 * (sin t ^ 2 + cos t ^ 2) := by ring
            _ = (1 - 2 * r) ^ 2 + 4 * r * (1 - 2 * r) * cos t + 4 * r ^ 2 * 1 := by rw [sin_sq_add_cos_sq]
            _ = 1 - 4 * r * (1 - 2 * r) * (1 - cos t) := by ring
        rw [hid]; nlinarith [mul_nonneg hr0 hc1]
    have hnn : 0 ≤ 1 - r * (1 - cos t) / 2 := by nlinarith
    have hsq2 : ‖((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m r t‖ ^ 2 ≤ (1 - r * (1 - cos t) / 2) ^ 2 :=
      hsq_le.trans (by nlinarith [sq_nonneg (r * (1 - cos t))])
    exact le_of_sq_le_sq hsq2 hnn
  have hsplit : factor2D m₁ m₂ r t₁ t₂ =
      (1 / 2 : ℂ) * (((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m₁ r t₁) +
      (1 / 2 : ℂ) * (((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m₂ r t₂) := by
    unfold factor2D; ring
  have htri : ‖factor2D m₁ m₂ r t₁ t₂‖ ≤ 1 - r * ((1 - cos t₁) + (1 - cos t₂)) / 4 := by
    rw [hsplit]
    have h1 := hhalf m₁ t₁ ht₁; have h2 := hhalf m₂ t₂ ht₂
    have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h1' : ‖(1 / 2 : ℂ) * (((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m₁ r t₁)‖ ≤ (1 / 2 : ℝ) * (1 - r * (1 - cos t₁) / 2) := by
      rw [norm_mul, hn12]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h2' : ‖(1 / 2 : ℂ) * (((1 - 2 * r : ℝ) : ℂ) + 2 * halfModeTerm m₂ r t₂)‖ ≤ (1 / 2 : ℝ) * (1 - r * (1 - cos t₂) / 2) := by
      rw [norm_mul, hn12]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h := (norm_add_le _ _).trans (add_le_add h1' h2')
    linarith only [h]
  have hcos (t : ℝ) (ht : |t| ≤ π) : 2 * t ^ 2 / π ^ 2 ≤ 1 - cos t := by
    have hsin := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith only [ht])
    have hsq : t ^ 2 / π ^ 2 ≤ (sin (|t| / 2)) ^ 2 := by
      have h1 : 2 / π * (|t| / 2) = |t| / π := by ring
      rw [h1] at hsin
      have h2 := pow_le_pow_left₀ (by positivity) hsin 2
      rwa [div_pow, sq_abs] at h2
    have hcos_id : 1 - cos t = 2 * (sin (|t| / 2)) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (|t| / 2) = |t| by ring, cos_abs]; ring
    rw [hcos_id]; linarith only [hsq, show 2 * t ^ 2 / π ^ 2 = 2 * (t ^ 2 / π ^ 2) by ring]
  have hcomb : r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) ≤ r * ((1 - cos t₁) + (1 - cos t₂)) / 4 := by
    have h := add_le_add (hcos t₁ ht₁) (hcos t₂ ht₂)
    have h' := mul_le_mul_of_nonneg_left h hr0
    linarith only [h', show r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) = r * (2 * t₁ ^ 2 / π ^ 2 + 2 * t₂ ^ 2 / π ^ 2) / 4 by ring]
  have hle : 1 - r * ((1 - cos t₁) + (1 - cos t₂)) / 4 ≤ -r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) + 1 := by
    linarith only [hcomb, show -r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2) = -(r * (t₁ ^ 2 + t₂ ^ 2) / (2 * π ^ 2)) by ring]
  exact htri.trans (hle.trans (add_one_le_exp _))

/-- Small-`|t|` Taylor error comparing `factor2D` to the 2D shifted Gaussian factor. -/
theorem factor2D_sub_gauss_le (m₁ m₂ : PrimeCountMode) {r t₁ t₂ : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    ‖factor2D m₁ m₂ r t₁ t₂ -
        Complex.exp ((r : ℂ) * (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) +
          (r : ℂ) * (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2))‖ ≤
      2 * r ^ 2 * (|t₁| + |t₂|) + 8 * r ^ 2 * (t₁ ^ 2 + t₂ ^ 2) + r * (|t₁| ^ 3 + |t₂| ^ 3) := by
  have h1m (t : ℝ) (_ht : |t| ≤ 1) : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |sin (t / 2)| ≤ 2 * |t / 2| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
      _ = |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hδ (m : PrimeCountMode) (t : ℝ) (ht : |t| ≤ 1) :
      ‖halfModeTerm m r t - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 * r ^ 2 * |t| := by
    cases m
    · dsimp only [halfModeTerm]
      have hden_ge : (3 / 4 : ℝ) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ := by
        have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
            show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        rw [norm_one, h1] at this; linarith
      have hden_ne : (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hden_ge; linarith
      have hdiff : ((1 - r : ℝ) : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) =
          (r : ℂ) ^ 2 * Complex.exp (Complex.I * (t : ℂ)) * (Complex.exp (Complex.I * (t : ℂ)) - 1) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
        field_simp [hden_ne]; push_cast; ring
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnum : r ^ 2 * ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ r ^ 2 * |t| :=
        mul_le_mul_of_nonneg_left (by simpa only [mul_comm Complex.I] using h1m t ht) (sq_nonneg r)
      calc r ^ 2 * ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ / ‖1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
          ≤ (r ^ 2 * |t|) / (3 / 4 : ℝ) := div_le_div₀ (by positivity) hnum (by norm_num) (by simpa only [mul_comm Complex.I] using hden_ge)
        _ ≤ 2 * r ^ 2 * |t| := by nlinarith [mul_nonneg (sq_nonneg r) (abs_nonneg t)]
    · simp [halfModeTerm]; positivity
  have hexp_it (t : ℝ) (ht : |t| ≤ 1) :
      ‖(Complex.exp (Complex.I * (t : ℂ)) - 1) - (Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 := by
    have hnormIt : ‖Complex.I * (t : ℂ)‖ = |t| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := Complex.exp_bound (x := Complex.I * (t : ℂ)) (by rw [hnormIt]; exact ht) (n := 3) (by decide)
    have hsum3 : (∑ m ∈ Finset.range 3, (Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ)) =
        1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, mul_pow, Complex.I_sq]
      norm_num; ring
    have hsimp : (Complex.exp (Complex.I * (t : ℂ)) - 1) - (Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2) =
        Complex.exp (Complex.I * (t : ℂ)) - ∑ m ∈ Finset.range 3, (Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ) := by
      rw [hsum3]; ring
    rw [hsimp]
    refine h.trans ?_
    rw [hnormIt]
    have hconst : ((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial : ℝ) * (3 : ℕ) : ℝ)⁻¹ ≤ 1 := by norm_num [Nat.factorial]
    exact mul_le_of_le_one_right (by positivity) hconst
  let z : ℂ := (r : ℂ) * (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2) + (r : ℂ) * (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2)
  have hz_le : ‖z‖ ≤ 2 * r * (|t₁| + |t₂|) := by
    have h1 (t : ℝ) (ht : |t| ≤ 1) : ‖(r : ℂ) * (Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2)‖ ≤ 2 * r * |t| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have ha : ‖Complex.I * (t : ℂ)‖ = |t| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb : ‖(t : ℂ) ^ 2 / 2‖ = |t| ^ 2 / 2 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]
      have hsub : ‖Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2‖ ≤ 2 * |t| := by
        have htri := norm_sub_le (Complex.I * (t : ℂ)) ((t : ℂ) ^ 2 / 2)
        rw [ha, hb] at htri
        have hsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
        linarith only [htri, hsq, abs_nonneg t]
      exact (mul_le_mul_of_nonneg_left hsub hr0).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add (h1 t₁ ht₁) (h1 t₂ ht₂)).trans_eq (by ring))
  have hz1 : ‖z‖ ≤ 1 := hz_le.trans (by nlinarith)
  have hexp_z : ‖Complex.exp z - (1 + z)‖ ≤ 8 * r ^ 2 * (t₁ ^ 2 + t₂ ^ 2) := by
    have h : ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
      rw [show Complex.exp z - (1 + z) = Complex.exp z - 1 - z by ring]
      exact Complex.norm_exp_sub_one_sub_id_le hz1
    refine h.trans ?_
    have hsq1 : ‖z‖ ^ 2 ≤ (2 * r * (|t₁| + |t₂|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
    have hsq2 : (|t₁| + |t₂|) ^ 2 ≤ 2 * (t₁ ^ 2 + t₂ ^ 2) := by
      nlinarith [sq_nonneg (|t₁| - |t₂|), sq_abs t₁, sq_abs t₂]
    nlinarith [sq_nonneg r]
  have hdiff_id : factor2D m₁ m₂ r t₁ t₂ - (1 + z) =
      (halfModeTerm m₁ r t₁ - (r : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ))) +
      (halfModeTerm m₂ r t₂ - (r : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ))) +
      (r : ℂ) * ((Complex.exp (Complex.I * (t₁ : ℂ)) - 1) - (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2)) +
      (r : ℂ) * ((Complex.exp (Complex.I * (t₂ : ℂ)) - 1) - (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2)) := by
    unfold factor2D; dsimp only [z]; push_cast; ring
  have hpart1 : ‖factor2D m₁ m₂ r t₁ t₂ - (1 + z)‖ ≤ 2 * r ^ 2 * (|t₁| + |t₂|) + r * (|t₁| ^ 3 + |t₂| ^ 3) := by
    rw [hdiff_id]
    have h1 := hδ m₁ t₁ ht₁; have h2 := hδ m₂ t₂ ht₂
    have h3 : ‖(r : ℂ) * ((Complex.exp (Complex.I * (t₁ : ℂ)) - 1) - (Complex.I * (t₁ : ℂ) - (t₁ : ℂ) ^ 2 / 2))‖ ≤ r * |t₁| ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left (hexp_it t₁ ht₁) hr0
    have h4 : ‖(r : ℂ) * ((Complex.exp (Complex.I * (t₂ : ℂ)) - 1) - (Complex.I * (t₂ : ℂ) - (t₂ : ℂ) ^ 2 / 2))‖ ≤ r * |t₂| ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left (hexp_it t₂ ht₂) hr0
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [h1, h2, h3, h4]
  have htri := norm_sub_le_norm_sub_add_norm_sub (factor2D m₁ m₂ r t₁ t₂) (1 + z) (Complex.exp z)
  rw [norm_sub_rev (1 + z) (Complex.exp z)] at htri
  linarith only [htri, hpart1, hexp_z]

end
end AllScalesEPSElliott
