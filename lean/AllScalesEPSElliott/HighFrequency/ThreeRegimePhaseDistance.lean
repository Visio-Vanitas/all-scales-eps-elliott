import AllScalesEPSElliott.HighFrequency.PhaseDistanceBands
import AllScalesEPSElliott.HighFrequency.PhaseScaleBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Real Finset
noncomputable section

private theorem compare_bands {u : ℝ} (hu : 0 ≤ u)
    (hx : epsScale ((7/8)*u) ≤ epsScale u / 2) :
    logPrimeBand (3/4) (7/8) u ⊆ vkBand (epsScale u) ∧
    vkBand (epsScale u) ⊆ pntBand (epsScale u) := by
  constructor
  · intro p hp
    obtain ⟨hp, hlow, hhi⟩ := mem_logPrimeBand.mp hp
    exact mem_filter.mpr ⟨mem_primesTo.mpr ⟨hp, hhi.trans hx⟩, by
      rw [exp_rpow_at_scale]; exact hlow.le⟩
  · intro p hp
    obtain ⟨hp, hlow⟩ := mem_filter.mp hp
    apply mem_filter.mpr ⟨hp, ?_⟩
    rw [exp_rpow_at_scale] at hlow ⊢
    have hpos : 0 < u := by
      by_contra! hn
      have : u = 0 := le_antisymm hn hu
      rw [this] at hx
      simp [epsScale] at hx
      linarith [exp_pos (1:ℝ)]
    apply lt_of_lt_of_le _ hlow
    exact exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))

/-- For each admissible frequency and each twist, this estimate holds for
every one-bounded function taking the prescribed value on primes above w. -/
theorem phase_distance_at_scale (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ u : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ) (q : ℕ)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
    w ≤ u → u ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
    (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
    0 < q → (q : ℝ) ≤ (log (2*(epsScale u)^2))^(1/125 : ℝ) → |t| ≤ (epsScale u)^2 →
    (1/16) * α^2 * u ≤ squaredDistance f (twistedChar χ t) (epsScale u / 2) := by
  obtain ⟨B, _, hv⟩ := hV.estimate
  obtain ⟨D, _, hd⟩ := hP.estimate
  have hx : Tendsto epsScale atTop atTop := tendsto_exp_atTop.comp tendsto_exp_atTop
  filter_upwards [hx.eventually hv, hx.eventually hd, phase_scale_cutoffs,
    primeMass_logPrimeBand hM (a:=3/4) (b:=7/8) (by norm_num) (by norm_num),
    primeMass_logPrimeBand hM (a:=1/8) (b:=1/4) (by norm_num) (by norm_num),
    eventually_ge_atTop (32:ℝ), eventually_ge_atTop (16*(B+2)), eventually_ge_atTop (16*(D+2))]
    with u hV hP hc hmass hsMass hu huB huD w α f q χ t hw ha ha' hf hfp hq hq' ht
  let : NeZero q := ⟨hq.ne'⟩
  have hu0 : 0 < u := by linarith
  obtain ⟨hlim, hw', hqmax, herr⟩ := hc
  obtain ⟨hbig, hmid⟩ := compare_bands hu0.le hlim
  have hqsmall := lt_of_le_of_lt hq' hqmax
  have hPdata (p : ℕ) (hp : p ∈ pntBand (epsScale u)) :
      p ∈ primesTo (epsScale u/2) ∧ w < p ∧ q < p := by
    obtain ⟨hpr, hcut⟩ := mem_filter.mp hp
    rw [exp_rpow_at_scale] at hcut
    have hsmall := (epsScale_mono (show (1/8)*u ≤ (1/2)*u by linarith)).trans_lt hcut
    exact ⟨hpr, hw.trans_lt (hw'.trans hsmall), by exact_mod_cast hqsmall.trans hsmall⟩
  have hnorm : ‖additiveChar α 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsquare : α^2 ≤ 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp ha'
    nlinarith only [mul_nonneg (by linarith : 0 ≤ α+1) (by linarith : 0 ≤ 1-α)]
  have hsmallR : (1/16)*α^2*u ≤ u/16 := by nlinarith only [mul_le_mul_of_nonneg_right hsquare hu0.le]
  by_cases hfirst : χ ≠ 1 ∨ 2*log (log (epsScale u)) ≤ |t|
  · have h := hV q hq hq' χ t ht hfirst
    have hdist := distance_ge_mass_sub_norm f (twistedChar χ t)
      (X := epsScale u/2) (s := vkBand (epsScale u))
      (fun _ hp => (hPdata _ (hmid hp)).1) hf (norm_twistedChar_le _ t) hnorm
      (fun p hp => hfp _ (mem_primesTo.mp (hPdata _ (hmid hp)).1).1 (hPdata p (hmid hp)).2.1)
    linarith only [hsmallR, hmass, primeMass_mono hbig, h, hdist, huB]
  push Not at hfirst
  obtain ⟨rfl, ht'⟩ := hfirst
  by_cases hsecond : (log (epsScale u)) ^ (-(1/2) : ℝ) ≤ |t|
  · have h := hP t hsecond ht'
    have heq : (∑ p ∈ pntBand (epsScale u), twistedChar (1 : DirichletCharacter ℂ q) t p / (p:ℂ)) =
        ∑ p ∈ pntBand (epsScale u), archPhase t p / (p:ℂ) := by
      apply sum_congr rfl
      intro p hp
      rw [principal_twist_above hq (mem_primesTo.mp (hPdata p hp).1).1 (hPdata p hp).2.2]
    have hdist := distance_ge_mass_sub_norm f (twistedChar (1 : DirichletCharacter ℂ q) t)
      (X := epsScale u/2) (s := pntBand (epsScale u))
      (fun p hp => (hPdata p hp).1) hf (norm_twistedChar_le _ t) hnorm
      (fun p hp => hfp p (mem_primesTo.mp (hPdata p hp).1).1 (hPdata p hp).2.1)
    rw [heq] at hdist
    linarith only [hsmallR, hmass, primeMass_mono (Subset.trans hbig hmid), h, hdist, huD]
  · have htiny : |t| ≤ exp (-(1/2)*u) := by
      simpa [epsScale, ← exp_mul, mul_comm] using (le_of_not_ge hsecond)
    have hab : u^(-(1/2) : ℝ) ≤ α^2 := by
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ha 2
      rwa [← Real.rpow_mul_natCast hu0.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
        show (-(1/4):ℝ) * (2:ℕ) = -(1/2) by norm_num] at hh
    have hsubset : logPrimeBand (1/8) (1/4) u ⊆ primesTo (epsScale u/2) := by
      intro p hp
      obtain ⟨hpp, _, hhi⟩ := mem_logPrimeBand.mp hp
      exact mem_primesTo.mpr ⟨hpp, hhi.trans ((epsScale_mono (by linarith)).trans hlim)⟩
    have hdist := distance_ge_small_mass f hq hsubset hf ha' (t:=t) (by
      intro p hp
      obtain ⟨hpp, hlo, hhi⟩ := mem_logPrimeBand.mp hp
      refine ⟨by exact_mod_cast hqsmall.trans hlo, hfp p hpp (hw.trans_lt (hw'.trans hlo)), ?_⟩
      have hlog : log p ≤ exp ((1/4)*u) := by
        simpa [epsScale] using Real.log_le_log (by exact_mod_cast hpp.pos) hhi
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le))]
      apply (mul_le_mul htiny hlog (log_nonneg (by exact_mod_cast hpp.one_le)) (exp_nonneg _)).trans
      rw [← exp_add, show -(1/2)*u+(1/4)*u=-(1/4)*u by ring]
      exact herr.trans hab)
    have hsm : u/16 ≤ primeMass (logPrimeBand (1/8) (1/4) u) := by linarith only [hu, hsMass]
    nlinarith only [hdist, mul_le_mul_of_nonneg_left hsm (sq_nonneg α),
      mul_nonneg (sq_nonneg α) hu0.le]

/-- The range threshold is independent of the modulus, character, frequency,
and values on the small primes, including possible coprimality gates. -/
theorem three_regime_phase_distance (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ) (q : ℕ)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
    w ≤ log (log X) → (log (log X)) ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
    (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
    0 < q → (q : ℝ) ≤ (log (2*X^2))^(1/125 : ℝ) → |t| ≤ X^2 →
    max (α^2 * log (log X)) (√(log (log X))) / 16 ≤
      squaredDistance f (twistedChar χ t) (X/2) := by
  have htend := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [htend.eventually (phase_distance_at_scale hM hV hP),
    eventually_gt_atTop (1:ℝ), htend.eventually_gt_atTop (0:ℝ)] with X h hX hu w α f q χ t hw ha ha' hf hfp hq hq' ht
  let u := log (log X)
  change 0 < u at hu
  have hscale : epsScale u = X := by
    rw [epsScale, exp_log (log_pos hX), exp_log (lt_trans zero_lt_one hX)]
  have hqscale : (q:ℝ) ≤ (log (2*(epsScale u)^2))^(1/125 : ℝ) := by rwa [hscale]
  have htscale : |t| ≤ (epsScale u)^2 := by rwa [hscale]
  specialize h w α f q χ t hw ha ha' hf hfp hq hqscale htscale
  change (1/16)*α^2*u ≤ squaredDistance _ _ (epsScale u/2) at h
  rw [hscale] at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hu.le _) ha 2
  change (u^(-(1/4):ℝ))^2 ≤ |α|^2 at hpow
  rw [← Real.rpow_mul_natCast hu.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
      show (-(1/4):ℝ) * (2:ℕ) = -(1/2) by norm_num] at hpow
  have hid : u^(-(1/2):ℝ) * u = √u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hu.ne']; norm_num
  have hs := mul_le_mul_of_nonneg_right hpow hu.le
  rw [hid] at hs
  change max (α^2 * u) (√u) / 16 ≤ _
  rw [max_eq_left hs]
  linarith only [h]

end
end AllScalesEPSElliott
