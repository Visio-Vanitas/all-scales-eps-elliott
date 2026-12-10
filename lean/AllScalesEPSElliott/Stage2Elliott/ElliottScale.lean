import AllScalesEPSElliott.HighFrequency.UniformShortSums

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Real Finset Filter
noncomputable section

def elliottMStar (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {v | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (log (2 * X ^ 2)) ^ (1/125 : ℝ) ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
      v = squaredDistance f (twistedChar χ t) (X/2)}

def elliottScaleL (A κ : ℝ) (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  min ((log X) ^ (1/A)) (exp (κ * elliottMStar f X))

private theorem distance_nonneg {f : ℕ → ℂ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x : ℝ) :
    0 ≤ squaredDistance f (twistedChar χ t) x := by
  apply sum_nonneg
  intro p hp
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans
    ((norm_mul_le ..).trans (by
      rw [norm_star]
      exact (mul_le_mul (hf p (Nat.prime_of_mem_primesLE hp)) (norm_twistedChar_le χ t p)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))) (Nat.cast_nonneg _)

private theorem one_le_conductor_window {X : ℝ} (hX : 3 ≤ X) :
    1 ≤ (log (2 * X ^ 2)) ^ (1/125 : ℝ) := by
  apply one_le_rpow _ (by norm_num)
  exact (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by nlinarith only [hX,sq_nonneg (X-2)]))

theorem elliottMStar_nonneg {f : ℕ → ℂ} {X : ℝ} (hX : 3 ≤ X)
    (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) : 0 ≤ elliottMStar f X := by
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using one_le_conductor_window hX,1,0,by simpa only [abs_zero] using sq_nonneg X,rfl⟩
  · rintro v ⟨q,hq,_,χ,t,_,rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    exact distance_nonneg hf χ t _

theorem elliottMStar_le_distance {f : ℕ → ℂ} {X : ℝ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) (hQ : (q : ℝ) ≤ (log (2*X^2))^(1/125 : ℝ))
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ X^2) :
    elliottMStar f X ≤ squaredDistance f (twistedChar χ t) (X/2) := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro v ⟨r,hr,_,ψ,s,_,rfl⟩
    let : NeZero r := ⟨hr.ne'⟩
    exact distance_nonneg hf ψ s _
  · exact ⟨q,hq,hQ,χ,t,ht,rfl⟩

theorem elliottMStar_le_primeMass {X : ℝ} {f : ℕ → ℂ} (hX : 3 ≤ X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) :
    elliottMStar f X ≤ 2*primeMass (primesTo X) := by
  let g := twistedChar (q := 1) 1 0
  apply (elliottMStar_le_distance hf (q := 1) (by decide) (by simpa using one_le_conductor_window hX)
    1 0 (by simpa only [abs_zero] using sq_nonneg X)).trans
  have hsub : primesTo (X/2) ⊆ primesTo X := Nat.primesLE_mono (Nat.floor_mono (by linarith : X/2 ≤ X))
  apply le_trans _ (mul_le_mul_of_nonneg_left (primeMass_mono hsub) (by norm_num : (0:ℝ) ≤ 2))
  rw [primeMass,mul_sum]
  apply sum_le_sum
  intro p hp
  have hz := (Complex.abs_re_le_norm (f p * star (g p))).trans
    ((norm_mul_le ..).trans ((mul_le_mul (hf p (Nat.prime_of_mem_primesLE hp))
      (by simpa [g] using norm_twistedChar_le (q:=1) 1 0 p : ‖star (g p)‖ ≤ 1)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  change (1-(f p * star (g p)).re)/(p:ℝ) ≤ _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hz).1]) (by positivity)

theorem elliott_mrt_distance {f : ℕ → ℂ} {X Y Q : ℝ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hY : 0 ≤ Y) (hlo : X/2 ≤ Y) (hhi : Y ≤ X^2) (hQ : 1 ≤ Q)
    (hcap : Q ≤ (log (2*X^2))^(1/125 : ℝ)) :
    elliottMStar f X ≤ mrtDistance f Y Q := by
  apply mrt_distance_of_phase_bound hlo hY hQ hf
  intro q hq hqQ χ t ht
  exact elliottMStar_le_distance hf hq (hqQ.trans hcap) χ t (ht.trans hhi)

theorem elliott_scale_absorption {X A κ γ : ℝ} (hX : 1 < X) (hγ : 0 ≤ γ) (f : ℕ → ℂ) :
    (elliottScaleL A κ f X) ^ (-γ) =
      max ((log X)^(-γ / A)) (exp (-κ * γ * elliottMStar f X)) := by
  let u := (log X) ^ (1/A)
  let v := exp (κ * elliottMStar f X)
  have hu : 0 < u := rpow_pos_of_pos (log_pos hX) _
  have hv : 0 < v := exp_pos _
  have h1 : u ^ (-γ) = (log X)^(-γ / A) := by
    dsimp [u]
    rw [← rpow_mul (log_pos hX).le]
    congr 1
    ring
  have h2 : v ^ (-γ) = exp (-κ * γ * elliottMStar f X) := by
    dsimp [v]
    rw [← exp_mul]
    congr 1
    ring
  rw [← h1, ← h2]
  change (min u v) ^ (-γ) = _
  have θ := antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hγ)
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (show v ^ (-γ) ≤ u ^ (-γ) from θ hu hv h)]
  · rw [min_eq_right h, max_eq_right (show u ^ (-γ) ≤ v ^ (-γ) from θ hv hu h)]

theorem elliott_scale_rhs {X A κ γ : ℝ} (hX : 1 < X) (hγ : 0 ≤ γ) (f : ℕ → ℂ) :
    (elliottScaleL A κ f X) ^ (-γ) ≤
      exp (-κ * γ * elliottMStar f X) + (log X)^(-γ / A) := by
  rw [elliott_scale_absorption hX hγ]
  exact max_le (le_add_of_nonneg_left (exp_nonneg _))
    (le_add_of_nonneg_right (rpow_nonneg (log_pos hX).le _))

theorem elliott_high_frequency_distance (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X))^(-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α^2 * log (log X)) (sqrt (log (log X))) / 16 ≤ elliottMStar f X := by
  filter_upwards [three_regime_phase_distance hM hV hP, eventually_ge_atTop (3:ℝ)] with X h hX
  intro w α f hw hα hα' hf hp
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using one_le_conductor_window hX,1,0,by simpa only [abs_zero] using sq_nonneg X,rfl⟩
  · rintro v ⟨q,hq,hq',χ,t,ht,rfl⟩
    exact h w α f q χ t hw hα hα' hf hp hq hq' ht

end
end AllScalesEPSElliott
