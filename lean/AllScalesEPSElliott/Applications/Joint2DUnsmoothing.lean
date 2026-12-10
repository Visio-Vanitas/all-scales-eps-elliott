import AllScalesEPSElliott.Applications.Joint2DSmoothing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
2D product Schwartz smoothing (`smoothed2D`), 2D kernel perturbation (`smoothingKernel2D_perturb`),
2D smoothed Gaussian approximation (`smoothed2D_gaussian_error`), and 2D high-frequency Fourier
point-mass unsmoothing (`point_mass_unsmoothing_2D`) on `ℤ × ℤ`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- 2D product Schwartz smoothing of a measure `M` on `ℤ × ℤ` at `(k₁, k₂)`. -/
def smoothed2D (M : Measure (ℤ × ℤ)) (η : 𝓢(ℝ, ℂ)) (R : ℝ) (k₁ k₂ : ℤ) : ℂ :=
  ∑' j : ℤ × ℤ, (M.real {(k₁ + j.1, k₂ + j.2)} : ℂ) *
    (smoothingKernel η R j.1 * smoothingKernel η R j.2)

theorem integral_smoothingKernel2D_eq (M : Measure (ℤ × ℤ)) [IsFiniteMeasure M]
    (η : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : 1 ≤ R) (k₁ k₂ : ℤ) :
    (∫ x : ℤ × ℤ, smoothingKernel η R ((x.1 : ℝ) - k₁) * smoothingKernel η R ((x.2 : ℝ) - k₂) ∂M) =
      smoothed2D M η R k₁ k₂ := by
  have hR0 : 0 < R := by linarith
  have hbdd (t : ℝ) : ‖smoothingKernel η R t‖ ≤ (SchwartzMap.seminorm ℝ 0 0) (𝓕 η) := by
    rw [smoothingKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hR0).mpr hR)).trans
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  have hint : Integrable (fun x : ℤ × ℤ =>
      smoothingKernel η R ((x.1 : ℝ) - k₁) * smoothingKernel η R ((x.2 : ℝ) - k₂)) M :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (((SchwartzMap.seminorm ℝ 0 0) (𝓕 η)) ^ 2) (.of_forall fun x => by
        rw [norm_mul, pow_two]; exact mul_le_mul (hbdd _) (hbdd _) (norm_nonneg _) (apply_nonneg _ _))
  rw [integral_countable hint, smoothed2D]
  have H := (Equiv.addLeft (k₁, k₂)).tsum_eq (fun x : ℤ × ℤ =>
    (M.real {x} : ℂ) * (smoothingKernel η R ((x.1 : ℝ) - k₁) * smoothingKernel η R ((x.2 : ℝ) - k₂)))
  simp only [Complex.real_smul]
  rw [← H]
  refine tsum_congr fun j => ?_
  have hp : (k₁, k₂) + j = (k₁ + j.1, k₂ + j.2) := rfl
  simp only [Equiv.coe_addLeft, hp, Int.cast_add, add_sub_cancel_left]

theorem integral_latticeEnvelope2D_le (M : Measure (ℤ × ℤ)) [IsFiniteMeasure M]
    {P R : ℝ} (hR : 1 ≤ R) (hP : 0 ≤ P) (hcap : ∀ x : ℤ × ℤ, M.real {x} ≤ P) (k₁ k₂ : ℤ) :
    (∫ x : ℤ × ℤ, latticeEnvelope R (x.1 - k₁) * latticeEnvelope R (x.2 - k₂) ∂M) ≤ 16 * P := by
  obtain ⟨hE, hEsum⟩ := latticeEnvelope_bound hR
  have hprod_sum : Summable (fun j : ℤ × ℤ => latticeEnvelope R j.1 * latticeEnvelope R j.2) :=
    hE.mul_of_nonneg hE (fun _ => (latticeEnvelope_range hR _).1) (fun _ => (latticeEnvelope_range hR _).1)
  have hprod_tsum : (∑' j : ℤ × ℤ, latticeEnvelope R j.1 * latticeEnvelope R j.2) ≤ 16 := by
    have hE_nn : 0 ≤ ∑' j : ℤ, latticeEnvelope R j := tsum_nonneg fun j => (latticeEnvelope_range hR j).1
    rw [← hE.tsum_mul_tsum hE hprod_sum]
    nlinarith only [hEsum, hE_nn]
  have hint : Integrable (fun x : ℤ × ℤ => latticeEnvelope R (x.1 - k₁) * latticeEnvelope R (x.2 - k₂)) M :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun x => by
      have h1 := latticeEnvelope_range hR (x.1 - k₁); have h2 := latticeEnvelope_range hR (x.2 - k₂)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1))
  rw [integral_countable hint]
  have H := (Equiv.addLeft (k₁, k₂)).tsum_eq (fun x : ℤ × ℤ =>
    M.real {x} • (latticeEnvelope R (x.1 - k₁) * latticeEnvelope R (x.2 - k₂)))
  simp only [Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, smul_eq_mul] at H ⊢
  rw [← H]
  have hpt (j : ℤ × ℤ) : M.real {(k₁ + j.1, k₂ + j.2)} * (latticeEnvelope R j.1 * latticeEnvelope R j.2) ≤
      P * (latticeEnvelope R j.1 * latticeEnvelope R j.2) :=
    mul_le_mul_of_nonneg_right (hcap _) (mul_nonneg (latticeEnvelope_range hR _).1 (latticeEnvelope_range hR _).1)
  have hss := (hprod_sum.mul_left P).of_nonneg_of_le
    (fun j => mul_nonneg measureReal_nonneg (mul_nonneg (latticeEnvelope_range hR _).1 (latticeEnvelope_range hR _).1)) hpt
  refine (hss.tsum_le_tsum hpt (hprod_sum.mul_left P)).trans ?_
  rw [tsum_mul_left, mul_comm 16]; exact mul_le_mul_of_nonneg_left hprod_tsum hP

theorem smoothingKernel2D_perturb (η : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R → ∀ (j₁ j₂ : ℤ) (e₁ e₂ : ℝ),
      |e₁ / R| ≤ 1 → |e₂ / R| ≤ 1 →
      ‖smoothingKernel η R ((j₁ : ℝ) + e₁) * smoothingKernel η R ((j₂ : ℝ) + e₂) -
        smoothingKernel η R j₁ * smoothingKernel η R j₂‖ ≤
        K * (|e₁ / R| + |e₂ / R|) * (latticeEnvelope R j₁ * latticeEnvelope R j₂) := by
  obtain ⟨Kw, hKw, hwt⟩ := smoothingKernel_weight η
  obtain ⟨Kp, hKp, hper⟩ := smoothingKernel_perturb η
  refine ⟨Kp * (Kw + Kp), by positivity, ?_⟩
  intro R hR j₁ j₂ e₁ e₂ he₁ he₂
  have hL0 (j : ℤ) : 0 ≤ latticeEnvelope R j := by unfold latticeEnvelope; positivity
  have hK_le (j : ℤ) : ‖smoothingKernel η R j‖ ≤ Kw * latticeEnvelope R j :=
    (le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg ((j : ℝ) / R)])).trans (hwt hR j)
  have hK2_le : ‖smoothingKernel η R ((j₂ : ℝ) + e₂)‖ ≤ (Kw + Kp) * latticeEnvelope R j₂ := by
    have h1 := norm_le_norm_sub_add (smoothingKernel η R ((j₂ : ℝ) + e₂)) (smoothingKernel η R j₂)
    have h2 := (hper hR j₂ e₂ he₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKp he₂) (hL0 j₂))
    linarith only [h1, h2, hK_le j₂]
  have hid : smoothingKernel η R ((j₁ : ℝ) + e₁) * smoothingKernel η R ((j₂ : ℝ) + e₂) -
      smoothingKernel η R j₁ * smoothingKernel η R j₂ =
      (smoothingKernel η R ((j₁ : ℝ) + e₁) - smoothingKernel η R j₁) * smoothingKernel η R ((j₂ : ℝ) + e₂) +
      smoothingKernel η R j₁ * (smoothingKernel η R ((j₂ : ℝ) + e₂) - smoothingKernel η R j₂) := by ring
  rw [hid]
  have h1 : ‖(smoothingKernel η R ((j₁ : ℝ) + e₁) - smoothingKernel η R j₁) * smoothingKernel η R ((j₂ : ℝ) + e₂)‖ ≤
      Kp * (Kw + Kp) * |e₁ / R| * (latticeEnvelope R j₁ * latticeEnvelope R j₂) := by
    rw [norm_mul]
    exact (mul_le_mul (hper hR j₁ e₁ he₁) hK2_le (norm_nonneg _)
      (mul_nonneg (mul_nonneg hKp (abs_nonneg _)) (hL0 j₁))).trans_eq (by ring)
  have h2 : ‖smoothingKernel η R j₁ * (smoothingKernel η R ((j₂ : ℝ) + e₂) - smoothingKernel η R j₂)‖ ≤
      Kp * (Kw + Kp) * |e₂ / R| * (latticeEnvelope R j₁ * latticeEnvelope R j₂) := by
    rw [norm_mul]
    have hstep := mul_le_mul (hK_le j₁) (hper hR j₂ e₂ he₂) (norm_nonneg _) (mul_nonneg hKw (hL0 j₁))
    have hKw_le : Kw ≤ Kw + Kp := by linarith
    refine hstep.trans ?_
    calc Kw * latticeEnvelope R j₁ * (Kp * |e₂ / R| * latticeEnvelope R j₂)
        = (Kp * Kw) * |e₂ / R| * (latticeEnvelope R j₁ * latticeEnvelope R j₂) := by ring
      _ ≤ (Kp * (Kw + Kp)) * |e₂ / R| * (latticeEnvelope R j₁ * latticeEnvelope R j₂) := by
          gcongr; exact mul_nonneg (hL0 j₁) (hL0 j₂)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem smoothed2D_term_bound (η : 𝓢(ℝ, ℂ)) {Kw R δ V32 : ℝ} (hKw : 0 ≤ Kw)
    (hp : 0 < R) (hR1 : 1 ≤ R) (hδ : 0 ≤ δ) (hV32 : 0 < V32)
    (hker : ∀ {R : ℝ}, 0 < R → ∀ j : ℤ, ‖smoothingKernel η R j‖ * (1 + |(j : ℝ) / R|) ≤ Kw * latticeEnvelope R j)
    {M : Measure (ℤ × ℤ)} {g : ℝ} {k₁ k₂ : ℤ} (j : ℤ × ℤ)
    (hshift : |M.real {(k₁ + j.1, k₂ + j.2)} - g| ≤ δ + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / V32) :
    ‖((M.real {(k₁ + j.1, k₂ + j.2)} : ℂ) - (g : ℂ)) * (smoothingKernel η R j.1 * smoothingKernel η R j.2)‖ ≤
      (Kw ^ 2 * (δ + R / V32)) * (latticeEnvelope R j.1 * latticeEnvelope R j.2) := by
  have hB : δ + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / V32 ≤
      (δ + R / V32) * ((1 + |(j.1 : ℝ) / R|) * (1 + |(j.2 : ℝ) / R|)) := by
    have hge1 : 1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R ≤ (1 + |(j.1 : ℝ) / R|) * (1 + |(j.2 : ℝ) / R|) := by
      rw [abs_div, abs_div, abs_of_pos hp, add_div]
      nlinarith [mul_nonneg (div_nonneg (abs_nonneg (j.1 : ℝ)) hp.le) (div_nonneg (abs_nonneg (j.2 : ℝ)) hp.le)]
    have hstep : δ + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / V32 ≤
        (δ + R / V32) * (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) := by
      have h1 : (R / V32) * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) = (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / V32 := by
        field_simp [hp.ne']
      have hnn : 0 ≤ δ * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) + R / V32 :=
        add_nonneg (mul_nonneg hδ (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hp.le)) (div_nonneg hp.le hV32.le)
      linarith only [h1, hnn, show (δ + R / V32) * (1 + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) =
        δ + (R / V32) * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) +
          (δ * ((|(j.1 : ℝ)| + |(j.2 : ℝ)|) / R) + R / V32) by ring]
    exact hstep.trans (mul_le_mul_of_nonneg_left hge1 (add_nonneg hδ (div_nonneg hp.le hV32.le)))
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |M.real {(k₁ + j.1, k₂ + j.2)} - g| * (‖smoothingKernel η R j.1‖ * ‖smoothingKernel η R j.2‖)
      ≤ ((δ + R / V32) * ((1 + |(j.1 : ℝ) / R|) * (1 + |(j.2 : ℝ) / R|))) *
          (‖smoothingKernel η R j.1‖ * ‖smoothingKernel η R j.2‖) :=
        mul_le_mul_of_nonneg_right (hshift.trans hB) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (δ + R / V32) *
          ((‖smoothingKernel η R j.1‖ * (1 + |(j.1 : ℝ) / R|)) * (‖smoothingKernel η R j.2‖ * (1 + |(j.2 : ℝ) / R|))) := by ring
    _ ≤ (δ + R / V32) * ((Kw * latticeEnvelope R j.1) * (Kw * latticeEnvelope R j.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hker hp j.1) (hker hp j.2)
          (mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (abs_nonneg _)))
          (mul_nonneg hKw (latticeEnvelope_range hR1 j.1).1)) (add_nonneg hδ (div_nonneg hp.le hV32.le))
    _ = (Kw ^ 2 * (δ + R / V32)) * (latticeEnvelope R j.1 * latticeEnvelope R j.2) := by ring

/-- 2D smoothed Gaussian approximation error `O(δ + R / U^{3/2})`. -/
theorem smoothed2D_gaussian_error (η : 𝓢(ℝ, ℂ)) (h0 : η 0 = 1)
    (hsupp : ∀ x : ℝ, 2 < |x| → η x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Measure (ℤ × ℤ)) {U R δ : ℝ}, 0 < U → 2 < R → 0 ≤ δ →
      (∀ j₁ j₂ : ℤ, |M.real {(j₁, j₂)} - gaussian2D U j₁ j₂| ≤ δ) → ∀ k₁ k₂ : ℤ,
      ‖smoothed2D M η R k₁ k₂ - (gaussian2D U k₁ k₂ : ℂ)‖ ≤ K * (δ + R / U ^ (3 / 2 : ℝ)) := by
  obtain ⟨Kw, hKw, hker⟩ := smoothingKernel_weight η
  refine ⟨16 * Kw ^ 2, mul_nonneg (by norm_num) (sq_nonneg Kw), ?_⟩
  intro M U R δ hU hR hδ hloc k₁ k₂
  have hp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨hE, hEsum⟩ := latticeEnvelope_bound hR1
  have hprodE : Summable (fun j : ℤ × ℤ => latticeEnvelope R j.1 * latticeEnvelope R j.2) :=
    hE.mul_of_nonneg hE (fun _ => (latticeEnvelope_range hR1 _).1) (fun _ => (latticeEnvelope_range hR1 _).1)
  have hprodE_tsum : (∑' j : ℤ × ℤ, latticeEnvelope R j.1 * latticeEnvelope R j.2) ≤ 16 := by
    have hE_nn : 0 ≤ ∑' j : ℤ, latticeEnvelope R j := tsum_nonneg fun j => (latticeEnvelope_range hR1 j).1
    rw [← hE.tsum_mul_tsum hE hprodE]
    nlinarith only [hEsum, hE_nn]
  have hsv (j : ℤ) : ‖smoothingKernel η R j‖ ≤ Kw * latticeEnvelope R j :=
    (le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg ((j : ℝ) / R)])).trans (hker hp j)
  have hsk : Summable (fun j : ℤ => smoothingKernel η R j) := .of_norm_bounded (hE.mul_left Kw) hsv
  have hsk2 : Summable (fun j : ℤ × ℤ => smoothingKernel η R j.1 * smoothingKernel η R j.2) := by
    refine .of_norm_bounded (hprodE.mul_left (Kw ^ 2)) fun j => ?_
    rw [norm_mul, pow_two]
    exact (mul_le_mul (hsv j.1) (hsv j.2) (norm_nonneg _) (mul_nonneg hKw (latticeEnvelope_range hR1 j.1).1)).trans_eq (by ring)
  have hnorm2 : (∑' j : ℤ × ℤ, smoothingKernel η R j.1 * smoothingKernel η R j.2) = 1 := by
    rw [← hsk.tsum_mul_tsum hsk hsk2, smoothingKernel_normalized η h0 hsupp hR, mul_one]
  have hshift (j : ℤ × ℤ) : |M.real {(k₁ + j.1, k₂ + j.2)} - gaussian2D U k₁ k₂| ≤
      δ + (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / U ^ (3 / 2 : ℝ) := by
    have hg : |gaussian2D U (k₁ + j.1) (k₂ + j.2) - gaussian2D U k₁ k₂| ≤
        (|(j.1 : ℝ)| + |(j.2 : ℝ)|) / U ^ (3 / 2 : ℝ) := by
      simpa only [sub_neg_eq_add, Int.cast_neg, abs_neg] using gaussian2D_shift_lipschitz hU k₁ k₂ (-j.1) (-j.2)
    exact (abs_sub_le (M.real {(k₁ + j.1, k₂ + j.2)}) (gaussian2D U (k₁ + j.1) (k₂ + j.2)) _).trans
      (add_le_add (hloc (k₁ + j.1) (k₂ + j.2)) hg)
  have hV32_pos : 0 < U ^ (3 / 2 : ℝ) := rpow_pos_of_pos hU _
  generalize U ^ (3 / 2 : ℝ) = V32 at hshift hV32_pos ⊢
  generalize gaussian2D U k₁ k₂ = g at hshift ⊢
  have hC0 : 0 ≤ Kw ^ 2 * (δ + R / V32) := mul_nonneg (sq_nonneg Kw) (add_nonneg hδ (div_nonneg hp.le hV32_pos.le))
  let f (j : ℤ × ℤ) : ℂ :=
    ((M.real {(k₁ + j.1, k₂ + j.2)} : ℂ) - (g : ℂ)) * (smoothingKernel η R j.1 * smoothingKernel η R j.2)
  have herr (j : ℤ × ℤ) : ‖f j‖ ≤ (Kw ^ 2 * (δ + R / V32)) * (latticeEnvelope R j.1 * latticeEnvelope R j.2) :=
    smoothed2D_term_bound η hKw hp hR1 hδ hV32_pos hker j (hshift j)
  have hsf : Summable f := .of_norm_bounded (hprodE.mul_left (Kw ^ 2 * (δ + R / V32))) herr
  have hsg := hsk2.mul_left (g : ℂ)
  have hde : smoothed2D M η R k₁ k₂ = (∑' j, f j) + (g : ℂ) := by
    rw [smoothed2D, ← mul_one (g : ℂ), ← hnorm2, ← tsum_mul_left, ← hsf.tsum_add hsg]
    apply tsum_congr; intro j; dsimp only [f]; ring
  rw [hde, add_sub_cancel_right]
  calc ‖∑' j : ℤ × ℤ, f j‖ ≤ ∑' j : ℤ × ℤ, ‖f j‖ := norm_tsum_le_tsum_norm hsf.norm
    _ ≤ ∑' j : ℤ × ℤ, (Kw ^ 2 * (δ + R / V32)) * (latticeEnvelope R j.1 * latticeEnvelope R j.2) :=
        hsf.norm.tsum_le_tsum herr (hprodE.mul_left (Kw ^ 2 * (δ + R / V32)))
    _ ≤ (Kw ^ 2 * (δ + R / V32)) * 16 := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hprodE_tsum hC0
    _ = 16 * Kw ^ 2 * (δ + R / V32) := by ring

/-- 2D Fourier representation of `smoothed2D`. -/
theorem smoothed2D_fourier (M : Measure (ℤ × ℤ)) [IsFiniteMeasure M] (η : 𝓢(ℝ, ℂ))
    (heven : Function.Even (η : ℝ → ℂ)) {R : ℝ} (hR : 1 ≤ R) (k₁ k₂ : ℤ) :
    smoothed2D M η R k₁ k₂ =
      ∫ p : ℝ × ℝ, η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) *
        charFun2D M p.1 p.2 := by
  have hR0 : 0 < R := by linarith
  have hunit (a : ℝ) (q : ℤ) : ‖additiveChar a q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let F (x : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
    (η (R * p.1) * additiveChar p.1 (x.1 - k₁)) * (η (R * p.2) * additiveChar p.2 (x.2 - k₂))
  have hη1 : Integrable (fun a : ℝ => η (R * a)) volume := η.integrable.comp_mul_left' hR0.ne'
  have hη2 : Integrable (fun p : ℝ × ℝ => ‖η (R * p.1)‖ * ‖η (R * p.2)‖) volume := by
    rw [Measure.volume_eq_prod]; exact hη1.norm.mul_prod hη1.norm
  have hInt : Integrable (Function.uncurry F) (M.prod volume) := by
    refine (hη2.comp_snd M).mono' ?_ (.of_forall fun u => ?_)
    · have h1 : Measurable (fun u : (ℤ × ℤ) × (ℝ × ℝ) => ((u.1.1 - k₁ : ℤ) : ℝ)) :=
        (measurable_of_countable (fun x : ℤ × ℤ => ((x.1 - k₁ : ℤ) : ℝ))).comp measurable_fst
      have h2 : Measurable (fun u : (ℤ × ℤ) × (ℝ × ℝ) => ((u.1.2 - k₂ : ℤ) : ℝ)) :=
        (measurable_of_countable (fun x : ℤ × ℤ => ((x.2 - k₂ : ℤ) : ℝ))).comp measurable_fst
      dsimp [Function.uncurry, F, additiveChar]; fun_prop
    · simp only [Function.uncurry, F, norm_mul, hunit, mul_one, le_rfl]
  have hK1 (d : ℤ) : (∫ a : ℝ, η (R * a) * additiveChar a d) = smoothingKernel η R d := by
    rw [smoothingKernel_eq_angular]
    have H := fourier_cutoff_integral η heven hR0 d
    dsimp [additiveChar]; convert H using 1
    apply integral_congr_ae; filter_upwards with a
    rw [show 2 * π * a * (d : ℝ) = 2 * π * (d : ℝ) * a by ring]
  have hK (x : ℤ × ℤ) : (∫ p : ℝ × ℝ, F x p) =
      smoothingKernel η R ((x.1 : ℝ) - k₁) * smoothingKernel η R ((x.2 : ℝ) - k₂) := by
    dsimp only [F]
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun a => η (R * a) * additiveChar a (x.1 - k₁))
        (g := fun b => η (R * b) * additiveChar b (x.2 - k₂)),
      hK1, hK1, Int.cast_sub, Int.cast_sub]
  rw [← integral_smoothingKernel2D_eq M η hR k₁ k₂]
  simp_rw [← hK]
  rw [integral_integral_swap hInt]
  apply integral_congr_ae; filter_upwards with p
  unfold charFun2D; rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with x
  dsimp only [F, additiveChar]
  have ha1 : additiveChar p.1 (-k₁) * additiveChar p.1 x.1 = additiveChar p.1 (x.1 - k₁) := by
    unfold additiveChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have ha2 : additiveChar p.2 (-k₂) * additiveChar p.2 x.2 = additiveChar p.2 (x.2 - k₂) := by
    unfold additiveChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
  dsimp only [additiveChar] at ha1 ha2
  calc (η (R * p.1) * Complex.exp (↑(2 * π * p.1 * ↑(x.1 - k₁)) * Complex.I)) *
          (η (R * p.2) * Complex.exp (↑(2 * π * p.2 * ↑(x.2 - k₂)) * Complex.I))
      = η (R * p.1) * η (R * p.2) *
          (Complex.exp (↑(2 * π * p.1 * ↑(-k₁)) * Complex.I) * Complex.exp (↑(2 * π * p.1 * ↑x.1) * Complex.I)) *
          (Complex.exp (↑(2 * π * p.2 * ↑(-k₂)) * Complex.I) * Complex.exp (↑(2 * π * p.2 * ↑x.2) * Complex.I)) := by
        rw [ha1, ha2]; ring
    _ = _ := by ring

/-- 2D Fourier point-mass unsmoothing: if `charFun2D M` is bounded by `E` whenever
at least one frequency exceeds `1/R` inside `[-1/2, 1/2]²`, then the point mass differs
from `smoothed2D M η R k₁ k₂` by at most `(1 + ‖η‖_∞²) * E`. -/
theorem point_mass_unsmoothing_2D (M : Measure (ℤ × ℤ)) [IsFiniteMeasure M]
    (η : 𝓢(ℝ, ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    {R E : ℝ} (hR : 4 < R) (hE : 0 ≤ E)
    (hchar : ∀ a₁ a₂ : ℝ, |a₁| ≤ 1 / 2 → |a₂| ≤ 1 / 2 → (1 / R ≤ |a₁| ∨ 1 / R ≤ |a₂|) →
      ‖charFun2D M a₁ a₂‖ ≤ E)
    (k₁ k₂ : ℤ) :
    ‖(M.real {(k₁, k₂)} : ℂ) - smoothed2D M η R k₁ k₂‖ ≤
      (1 + ((SchwartzMap.seminorm ℝ 0 0) η) ^ 2) * E := by
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let Q : Set (ℝ × ℝ) := Set.Ioc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hQvol : (volume : Measure (ℝ × ℝ)).real Q = 1 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num
  have hunit (a : ℝ) (q : ℤ) : ‖additiveChar a q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsuppQ (p : ℝ × ℝ) (hp : p ∉ Q) :
      η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 = 0 := by
    have hgt : 2 < |R * p.1| ∨ 2 < |R * p.2| := by
      have hout : ¬ (-(1 / 2 : ℝ) < p.1 ∧ p.1 ≤ 1 / 2) ∨ ¬ (-(1 / 2 : ℝ) < p.2 ∧ p.2 ≤ 1 / 2) := by
        by_contra! h; exact hp ⟨h.1, h.2⟩
      rcases hout with h1 | h2
      · left; rw [abs_mul, abs_of_pos hR0]
        have : 1 / 2 ≤ |p.1| := by
          rw [le_abs]; by_cases hle : p.1 ≤ 1 / 2
          · right; have hlt : p.1 ≤ -(1 / 2) := not_lt.mp fun h => h1 ⟨h, hle⟩; linarith
          · left; linarith
        nlinarith
      · right; rw [abs_mul, abs_of_pos hR0]
        have : 1 / 2 ≤ |p.2| := by
          rw [le_abs]; by_cases hle : p.2 ≤ 1 / 2
          · right; have hlt : p.2 ≤ -(1 / 2) := not_lt.mp fun h => h2 ⟨h, hle⟩; linarith
          · left; linarith
        nlinarith
    rcases hgt with h1 | h2
    · rw [hoff _ h1, zero_mul, zero_mul, zero_mul, zero_mul]
    · rw [hoff _ h2, mul_zero, zero_mul, zero_mul, zero_mul]
  have hsm_Q : smoothed2D M η R k₁ k₂ =
      ∫ p in Q, η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 := by
    rw [smoothed2D_fourier M η heven hR1 k₁ k₂, ← integral_indicator hQ]
    apply integral_congr_ae; filter_upwards with p
    by_cases hp : p ∈ Q
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, hsuppQ p hp]
  have hmeas_char : Measurable (fun p : ℝ × ℝ => charFun2D M p.1 p.2) := by
    have h1 (p : ℝ × ℝ) : charFun2D M p.1 p.2 =
        ∑' x : ℤ × ℤ, (M.real {x} : ℂ) * (additiveChar p.1 x.1 * additiveChar p.2 x.2) := by
      unfold charFun2D; rw [integral_countable]
      · apply tsum_congr; intro x; rw [Complex.real_smul]
      · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (.of_forall fun x => by rw [norm_mul, hunit, hunit, mul_one])
    simp_rw [h1]; refine Measurable.tsum fun x => ?_
    unfold additiveChar; fun_prop
  have hchar_bdd (p : ℝ × ℝ) : ‖charFun2D M p.1 p.2‖ ≤ M.real Set.univ := by
    unfold charFun2D
    calc ‖∫ x : ℤ × ℤ, additiveChar p.1 x.1 * additiveChar p.2 x.2 ∂M‖
        ≤ ∫ x : ℤ × ℤ, ‖additiveChar p.1 x.1 * additiveChar p.2 x.2‖ ∂M := norm_integral_le_integral_norm _
      _ = ∫ _ : ℤ × ℤ, (1 : ℝ) ∂M := by
          apply integral_congr_ae; filter_upwards with x; rw [norm_mul, hunit, hunit, mul_one]
      _ = M.real Set.univ := by simp
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num⟩
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2) Q :=
    Integrable.of_bound (by unfold additiveChar; exact ((by fun_prop : Measurable _).mul hmeas_char).aestronglyMeasurable)
      (M.real Set.univ) (.of_forall fun p => by rw [norm_mul, norm_mul, hunit, hunit, one_mul, one_mul]; exact hchar_bdd p)
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2) Q :=
    Integrable.of_bound (by unfold additiveChar; exact ((by fun_prop : Measurable _).mul hmeas_char).aestronglyMeasurable)
      (((SchwartzMap.seminorm ℝ 0 0) η) ^ 2 * M.real Set.univ) (.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hunit, hunit, mul_one, mul_one, pow_two]
        exact mul_le_mul (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ _ _) (SchwartzMap.norm_le_seminorm ℝ _ _)
          (norm_nonneg _) (apply_nonneg _ _)) (hchar_bdd p) (norm_nonneg _) (by positivity))
  rw [lattice2D_fourier_inversion M k₁ k₂, hsm_Q, ← integral_sub hint1 hint2]
  have hpt (p : ℝ × ℝ) (hp : p ∈ Q) :
      ‖additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 -
        η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2‖ ≤
        (1 + ((SchwartzMap.seminorm ℝ 0 0) η) ^ 2) * E := by
    have hfac : additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 -
        η (R * p.1) * η (R * p.2) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 =
        (1 - η (R * p.1) * η (R * p.2)) * additiveChar p.1 (-k₁) * additiveChar p.2 (-k₂) * charFun2D M p.1 p.2 := by ring
    rw [hfac, norm_mul, norm_mul, norm_mul, hunit, hunit, mul_one, mul_one]
    by_cases hlow : |p.1| < 1 / R ∧ |p.2| < 1 / R
    · have h1 : |R * p.1| ≤ 1 := by rw [abs_mul, abs_of_pos hR0]; exact (mul_le_mul_of_nonneg_left hlow.1.le hR0.le).trans_eq (mul_one_div_cancel hR0.ne')
      have h2 : |R * p.2| ≤ 1 := by rw [abs_mul, abs_of_pos hR0]; exact (mul_le_mul_of_nonneg_left hlow.2.le hR0.le).trans_eq (mul_one_div_cancel hR0.ne')
      rw [hone _ h1, hone _ h2, mul_one, sub_self, norm_zero, zero_mul]; positivity
    · have hhi : 1 / R ≤ |p.1| ∨ 1 / R ≤ |p.2| := by
        by_contra! h; exact hlow h
      have hp1 : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
      have hp2 : |p.2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
      have hηb : ‖1 - η (R * p.1) * η (R * p.2)‖ ≤ 1 + ((SchwartzMap.seminorm ℝ 0 0) η) ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, pow_two]
        exact add_le_add le_rfl (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ _ _) (SchwartzMap.norm_le_seminorm ℝ _ _)
          (norm_nonneg _) (apply_nonneg _ _))
      exact mul_le_mul hηb (hchar p.1 p.2 hp1 hp2 hhi) (norm_nonneg _) (by positivity)
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Q)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num) hpt
  rwa [hQvol, mul_one] at hbound

end
end AllScalesEPSElliott
