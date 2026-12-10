import AllScalesEPSElliott.Stage2Elliott.SymmetricCentering
import AllScalesEPSElliott.Stage2Elliott.MainTheorem
import AllScalesEPSElliott.Stage2Elliott.ClosedIntervals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Symmetric Stage 2 quantitative binary Elliott theorem: places the non-pretentious
scale `elliottScaleL` and `elliottMStar` on the second factor `g` as well as the
first factor `f`, yielding both prefix and closed near-full interval decay whenever
either `f` or `g` is non-pretentious, using zero new external hypotheses.
-/

namespace AllScalesEPSElliott

open Finset Filter Real Stage2Graph DirectedSpectral
open scoped Classical

noncomputable section

/-- Unnormalized power estimate driven by the second factor's Elliott scale `elliottScaleL A (1/40) g X`. -/
def ElliottUnnormalizedRateRight (A lam C : ℝ) : Prop :=
  ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
    IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (elliottScaleL A (1 / 40) g X) ^ (1 / 100 : ℝ) →
    1 ≤ l → (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * (elliottScaleL A (1 / 40) g X) ^ (-lam)

theorem small_defect_elliott_estimate_right (hθ : ModFiveThetaInput) (hM : MertensInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ K > (0 : ℝ), lam ≤ 1 / 100 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1 / 40) g X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l → (l : ℝ) < L ^ lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam * log L →
      (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ K * L ^ (-lam) := by
  obtain ⟨A, hA, W, hW, Cspec, hSpec, hSpectral⟩ := Data.directed_graph_correlation h007
  obtain ⟨C, hC, hcent⟩ := Data.moving_centering_transfer_right hM hMRT
  let lam := 1 / (200000 * W)
  let E := C * (exp 1 + 4)
  have hE : 0 < E := by dsimp [E]; positivity
  have hw : 0 < W := by linarith only [hW]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam' : lam ≤ 1 / 100 := by
    dsimp [lam]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hW]
  refine ⟨A, hA, lam, hlam, 2 * (E + Cspec), by positivity, hlam', ?_⟩
  filter_upwards [hSpectral, hcent, exists_selected_graph_mass hθ hW] with L hsp hce hsup
  intro X f g h l b hscale hX hf hg hh hh' hl hl' hsmall
  have hA1 : 1 ≤ A := by linarith only [hA]
  obtain ⟨hL, hLX, hcap⟩ := elliott_scale_range hX hA1 (by norm_num : (0 : ℝ) ≤ 1 / 40)
    (fun p hp => hg.2.1 p hp.pos)
  rw [← hscale] at hL hLX hcap
  have hl'' := hl'.le.trans (rpow_le_rpow_of_exponent_le hL hlam')
  obtain ⟨s, _, hJ, ha, _, hm⟩ := hsup A X h l b f g hA1 hcap hh hh' hl hl'' hf hg hsmall.le
  let G := selectedGraph X L W h l b s
  have hG : G.Admissible A := ha
  have hGJ : G.J = ⌊log L / (2400 * W)⌋₊ := hJ
  have hs := hsp G rfl rfl hG hGJ (Data.graphPhase f g) f g (fun d q => by
    simpa only [Data.graphPhase, Data.extractionPhase, norm_star] using norm_sgn0_le_one (f (d * q) * g (d * q)))
    hf.2.1 hg.2.1
  have hdist : L ≤ exp (elliottMStar g X / 40) := hscale ▸ (by
    change min _ (exp ((1 / 40) * elliottMStar g X)) ≤ exp (elliottMStar g X / 40)
    rw [show elliottMStar g X / 40 = (1 / 40) * elliottMStar g X by ring]
    exact min_le_right _ _)
  have he := hce G rfl hG hA (by change 1 ≤ W; linarith only [hW]) f g hf hg hdist
  have hbudget := moving_centering_budget hL hW hLX hh' hl'' hGJ
  obtain ⟨hS, _, hV, _, _⟩ := G.spectral_supply_bounds hG (by change 1 ≤ W; linarith only [hW])
  have hpSV := mul_pos (zero_lt_one.trans_le hS) (zero_lt_one.trans_le hV)
  have he' : ‖(∑ j ∈ G.bins, G.binCorrelation j (Data.graphPhase f g) f g false) -
      (G.fullDivisibilityMass f g : ℂ) * G.normalizedPrefix f g‖ ≤ E * (G.S * G.V) * L ^ (-(1 / (2400 * W))) :=
    he.trans ((mul_le_mul_of_nonneg_left hbudget (show 0 ≤ C * G.S * G.V by
      have hS' := zero_le_one.trans hS; have hV' := zero_le_one.trans hV; positivity)).trans_eq (by dsimp only [E]; ring))
  have hs' : ‖∑ j ∈ G.bins, G.binCorrelation j (Data.graphPhase f g) f g false‖ ≤
      Cspec * (G.S * G.V) * L ^ (-(1 / (2400 * W))) := hs.trans_eq (by ring)
  have hdiv := case2_divide_mass hW hL hpSV _ _ hm he' hs' (add_nonneg hE.le hSpec.le)
  change ‖elliottProgressionSum f g X h l b / (X : ℂ)‖ ≤ _ at hdiv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hX] : 0 ≤ X)] at hdiv
  rw [one_div, inv_mul_eq_div]; exact hdiv

theorem rate_of_small_defect_estimate_right (hθ : ModFiveThetaInput) (hM : MertensInput)
    {A lam K : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 100) (hK : 0 < K)
    (hcase : ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1 / 40) g X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 1 ≤ l → (l : ℝ) < L ^ lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam * log L →
      (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ K * L ^ (-lam)) :
    ∃ C > (0 : ℝ), ElliottUnnormalizedRateRight A lam C := by
  obtain ⟨C₁, h₁, H₁⟩ := case1_large_defect_unnormalized hθ hM
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp hcase
  let T := max 1 L₀
  have hT : 1 ≤ T := le_max_left ..
  let C := max (max K (C₁ + 1)) (max 2 (T ^ lam))
  refine ⟨C, lt_of_lt_of_le hK ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro X hX f g hf hg h l b hh hcap hl
  let L := elliottScaleL A (1 / 40) g X
  have hXp : 0 < X := by linarith
  obtain ⟨hL, hLX, _⟩ := elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1 / 40 : ℝ))
    (fun p hp => hg.2.1 p hp.pos)
  change 1 ≤ L at hL; change L ≤ X at hLX; change (h : ℝ) ≤ L ^ _ at hcap; change _ ≤ C * L ^ (-lam)
  have hLp := zero_lt_one.trans_le hL
  have hpow : 0 ≤ L ^ (-lam) := rpow_nonneg hLp.le _
  have hle (D : ℝ) (hd : D ≤ C) : D * L ^ (-lam) ≤ C * L ^ (-lam) := mul_le_mul_of_nonneg_right hd hpow
  by_cases small : L < T
  · have hb := (elliottProgressionSum_norm_bounds hf hg X h l b).1
    have hsum : (∑ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
      have hh := sum_le_sum (s := Icc 1 ⌊X⌋₊) (fun n hn => hf.2.1 n (mem_Icc.mp hn).1)
      simpa [Nat.card_Icc] using hh.trans (show (∑ _n ∈ Icc 1 ⌊X⌋₊, (1 : ℝ)) ≤ X by
        simpa [Nat.card_Icc] using Nat.floor_le hXp.le)
    have hunit : (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ 1 := by
      rw [one_div, inv_mul_eq_div, div_le_one hXp]; exact hb.trans hsum
    refine hunit.trans (le_trans ?_ (hle _ ((le_max_right ..).trans (le_max_right ..))))
    rw [rpow_neg hLp.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hLp _)]
    exact rpow_le_rpow hLp.le small.le hlam.le
  have hshift : (h : ℝ) / X ≤ L ^ (-lam) := by
    rw [rpow_neg hLp.le, ← one_div, div_le_div_iff₀ hXp (rpow_pos_of_pos hLp lam), one_mul]
    calc _ ≤ L ^ (1 / 100 : ℝ) * L ^ lam := mul_le_mul_of_nonneg_right hcap (rpow_nonneg hLp.le _)
         _ ≤ L ^ (1 : ℝ) := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by linarith)
         _ ≤ X := by simpa using hLX
  by_cases big : L ^ lam ≤ (l : ℝ)
  · have H := large_modulus_unnormalized hXp hLp hf.2.1 hg.2.1 h l b big
    have h1 : (1 : ℝ) / X ≤ h / X := by gcongr; exact_mod_cast hh
    have HC := hle 2 ((le_max_left ..).trans (le_max_right ..))
    linarith only [H, h1, hshift, HC]
  by_cases hd : lam * log L ≤ max (amplitudeDefect f X) (amplitudeDefect g X)
  · have H := H₁ X L lam (by linarith) hLp f g hf hg hd h l b
    have HC := hle (C₁ + 1) ((le_max_right ..).trans (le_max_left ..))
    linarith only [H, hshift, HC]
  exact (h₀ L ((le_max_right ..).trans (le_of_not_gt small)) X f g h l b rfl hX hf hg hh hcap hl
    (lt_of_not_ge big) (lt_of_not_ge hd)).trans (hle K ((le_max_left ..).trans (le_max_left ..)))

/-- Common global constants simultaneously supporting left-factor (`f`) and right-factor (`g`)
unnormalized quantitative binary Elliott estimates. -/
theorem stage2_unnormalized_rate_symmetric (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), lam ≤ 1 / 100 ∧
      ElliottUnnormalizedRate A lam C ∧ ElliottUnnormalizedRateRight A lam C := by
  obtain ⟨A₁, hA₁, lam₁, hlam₁, C₁, hC₁, hsm₁, H₁⟩ := stage2_unnormalized_rate hθ hMRT h007
  obtain ⟨A₂, hA₂, lam₂, hlam₂, K₂, hK₂, hsm₂, H₂⟩ :=
    small_defect_elliott_estimate_right hθ proved_mertens_input hMRT h007
  obtain ⟨C₂, hC₂, R₂⟩ := rate_of_small_defect_estimate_right hθ proved_mertens_input hA₂ hlam₂ hsm₂ hK₂ H₂
  let A := max A₁ A₂
  let lam := min lam₁ lam₂
  let C := max C₁ C₂
  have hA : 1000 ≤ A := hA₁.trans (le_max_left _ _)
  have hlam : 0 < lam := lt_min hlam₁ hlam₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hsm : lam ≤ 1 / 100 := (min_le_left _ _).trans hsm₁
  have hscale_mono {a b : ℝ} (hab : a ≤ b) (ha : 1 ≤ a) {X : ℝ} (hX : 3 ≤ X) (f : ℕ → ℂ) :
      elliottScaleL b (1 / 40) f X ≤ elliottScaleL a (1 / 40) f X := by
    have hx : 0 < X := by linarith
    have hl1 : 1 ≤ log X := (le_log_iff_exp_le hx).mpr (exp_one_lt_three.le.trans hX)
    exact min_le_min (rpow_le_rpow_of_exponent_le hl1 (one_div_le_one_div_of_le (by linarith) hab)) le_rfl
  refine ⟨A, hA, lam, hlam, C, hC, hsm, ?_, ?_⟩
  · intro X hX f g hf hg h l b hh hh' hl
    have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1 / 40 : ℝ))
      (fun p hp => hf.2.1 p hp.pos)).1
    have hLm := hscale_mono (le_max_left A₁ A₂) (by linarith only [hA₁]) hX f
    have hh1 : (h : ℝ) ≤ (elliottScaleL A₁ (1 / 40) f X) ^ (1 / 100 : ℝ) :=
      hh'.trans (rpow_le_rpow (zero_le_one.trans hL) hLm (by norm_num))
    calc _ ≤ C₁ * (elliottScaleL A₁ (1 / 40) f X) ^ (-lam₁) := H₁ X hX f g hf hg h l b hh hh1 hl
         _ ≤ C₁ * (elliottScaleL A (1 / 40) f X) ^ (-lam₁) := by
            apply mul_le_mul_of_nonneg_left _ hC₁.le
            exact antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hlam₁.le)
              (zero_lt_one.trans_le hL) (zero_lt_one.trans_le (hL.trans hLm)) hLm
         _ ≤ C₁ * (elliottScaleL A (1 / 40) f X) ^ (-lam) := by
            apply mul_le_mul_of_nonneg_left _ hC₁.le
            exact rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
         _ ≤ C * (elliottScaleL A (1 / 40) f X) ^ (-lam) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (zero_le_one.trans hL) _)
  · intro X hX f g hf hg h l b hh hh' hl
    have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1 / 40 : ℝ))
      (fun p hp => hg.2.1 p hp.pos)).1
    have hLm := hscale_mono (le_max_right A₁ A₂) (by linarith only [hA₂]) hX g
    have hh2 : (h : ℝ) ≤ (elliottScaleL A₂ (1 / 40) g X) ^ (1 / 100 : ℝ) :=
      hh'.trans (rpow_le_rpow (zero_le_one.trans hL) hLm (by norm_num))
    calc _ ≤ C₂ * (elliottScaleL A₂ (1 / 40) g X) ^ (-lam₂) := R₂ X hX f g hf hg h l b hh hh2 hl
         _ ≤ C₂ * (elliottScaleL A (1 / 40) g X) ^ (-lam₂) := by
            apply mul_le_mul_of_nonneg_left _ hC₂.le
            exact antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hlam₂.le)
              (zero_lt_one.trans_le hL) (zero_lt_one.trans_le (hL.trans hLm)) hLm
         _ ≤ C₂ * (elliottScaleL A (1 / 40) g X) ^ (-lam) := by
            apply mul_le_mul_of_nonneg_left _ hC₂.le
            exact rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
         _ ≤ C * (elliottScaleL A (1 / 40) g X) ^ (-lam) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (zero_le_one.trans hL) _)

/-- Right-factor closed-interval decay matching `ElliottClosedIntervalDecay`. -/
def ElliottClosedIntervalDecayRight (A lam C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → let σ := min (1 / A) (δ / 40)
    let c₀ := lam * σ / 2
    0 < c₀ ∧ ∀ (X : ℝ), 3 ≤ X → ∀ (f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      IsOneBoundedMultiplicative g → ElliottIntervalDistanceLower g X (δ * log (log X)) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (log X) ^ (σ / 100) → 1 ≤ l → (l : ℝ) ≤ (log X) ^ c₀ →
        (l / X) * ‖elliottClosedIntervalSum f g X X h l b‖ ≤ (3 * C + 1) * (log X) ^ (-c₀) ∧
        ∀ H : ℝ, X * (log X) ^ (-c₀ / 2) ≤ H → H ≤ X →
          (l / H) * ‖elliottClosedIntervalSum f g X H h l b‖ ≤ (3 * C + 1) * (log X) ^ (-c₀ / 2)

private theorem common_distance_le_r {g : ℕ → ℂ} {X Y m : ℝ} (hX : 3 ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (hg : IsOneBoundedMultiplicative g)
    (hcommon : ElliottIntervalDistanceLower g X m) : m ≤ elliottMStar g Y := by
  have h₁ : 0 < X := by linarith
  have h₂ := h₁.trans_le hXY
  have hcond : 1 ≤ (log (2 * Y ^ 2)) ^ (1 / 125 : ℝ) :=
    one_le_rpow ((le_log_iff_exp_le (by positivity)).mpr (exp_one_lt_three.le.trans
      (by nlinarith only [hX, hXY, sq_nonneg (Y - 1)]))) (by norm_num)
  apply le_csInf
  · exact ⟨_, 1, by decide, by simpa using hcond, 1, 0, by simpa only [abs_zero] using sq_nonneg Y, rfl⟩
  · rintro x ⟨q, hq, hq', χ, t, ht, rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    have hYY : Y ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ h₂.le hY _
    have hcap : (q : ℝ) ≤ (log (2 * (2 * X) ^ 2)) ^ (1 / 125 : ℝ) := by
      apply hq'.trans; gcongr; exact log_nonneg (by nlinarith only [hX, hXY, sq_nonneg (Y - 1)])
    exact (hcommon q hq hcap χ t (ht.trans hYY)).trans
      (squaredDistance_mono_of_bounded g _ (fun p hp => hg.2.1 _ hp.pos) (norm_twistedChar_le χ t) (by linarith : X / 2 ≤ Y / 2))

private theorem closed_norm_r {X H : ℝ} (hX : 3 ≤ X) (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) (h l : ℕ) (b : ℤ) :
    ‖elliottClosedIntervalSum f g X H h l b‖ ≤ ‖elliottIntervalSum f g X H h l b‖ + 1 := by
  let S := Icc ⌈X⌉₊ ⌊X + H⌋₊
  let T := Ioc ⌊X⌋₊ ⌊X + H⌋₊
  let F (n : ℕ) : ℂ := if (n : ℤ) ≡ b [ZMOD (l : ℤ)] then f n * g (n + h) else 0
  have hST : T ⊆ S := fun n hn =>
    mem_Icc.mpr ⟨Nat.ceil_le.mpr (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le, (mem_Ioc.mp hn).2⟩
  have hsingle : S \ T ⊆ {⌊X⌋₊} := by
    intro n hn; obtain ⟨hs, ht⟩ := mem_sdiff.mp hn
    have hsmall : n ≤ ⌊X⌋₊ := le_of_not_gt fun hh => ht (mem_Ioc.mpr ⟨hh, (mem_Icc.mp hs).2⟩)
    exact mem_singleton.mpr (le_antisymm hsmall ((Nat.floor_le_ceil X).trans (mem_Icc.mp hs).1))
  have htail : ‖∑ n ∈ S \ T, F n‖ ≤ 1 := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _n ∈ S \ T, (1 : ℝ) := sum_le_sum fun n hn => by
            have hx : 0 < n := by rw [mem_singleton.mp (hsingle hn)]; exact Nat.floor_pos.mpr (by linarith only [hX])
            unfold F; split
            · rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 n hx)).trans (hg.2.1 _ (Nat.add_pos_left hx _))
            · simp
         _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsingle)
  change ‖∑ n ∈ S, F n‖ ≤ ‖∑ n ∈ T, F n‖ + 1
  rw [← sum_sdiff hST]
  exact (norm_add_le ..).trans (by linarith only [htail])

theorem closed_interval_decay_of_rate_right {A lam C : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam)
    (hsmall : lam ≤ 1 / 100) (hC : 0 ≤ C) (rate : ElliottUnnormalizedRateRight A lam C) :
    ElliottClosedIntervalDecayRight A lam C := by
  have hA' : 0 < A := by linarith only [hA]
  intro δ hδ σ c₀
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨hc₀, ?_⟩
  intro X hX f g hf hg hcommon h l b hh hhb hl hlb
  have hx : 0 < X := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hx).mpr (exp_one_lt_three.le.trans hX)
  have hp := zero_lt_one.trans_le hlog
  let K := (log X) ^ σ
  have hK : 0 < K := rpow_pos_of_pos hp _
  have hprefix (Y : ℝ) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) :
      ‖elliottProgressionSum f g Y h l b‖ ≤ C * Y * K ^ (-lam) := by
    have hypos := hx.trans_le hXY
    have hs : K ≤ elliottScaleL A (1 / 40) g Y := by
      apply le_min
      · exact (rpow_le_rpow_of_exponent_le hlog (min_le_left ..)).trans
          (rpow_le_rpow hp.le (log_le_log hx hXY) (by positivity))
      · rw [show K = exp (log (log X) * σ) by exact rpow_def_of_pos hp σ, exp_le_exp]
        have hc := common_distance_le_r hX hXY hY hg hcommon
        have hm := mul_le_mul_of_nonneg_left (min_le_right (1 / A) (δ / 40)) (log_nonneg hlog)
        dsimp [σ] at *; linarith only [hc, hm]
    have hhK : (h : ℝ) ≤ K ^ (1 / 100 : ℝ) := by
      dsimp only [K]; rw [← rpow_mul hp.le, show σ * (1 / 100) = σ / 100 by ring]; exact hhb
    have hb := rate Y (hX.trans hXY) f g hf hg h l b hh
      (hhK.trans (rpow_le_rpow hK.le hs (by norm_num))) hl
    have hr := mul_le_mul_of_nonneg_left (antitoneOn_rpow_Ioi_of_exponent_nonpos
      (neg_nonpos.mpr hlam.le) hK (hK.trans_le hs) hs) hC
    have hb' := hb.trans hr
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hypos] at hb'
    change _ ≤ C * K ^ (-lam) * Y at hb'; linarith only [hb']
  have hbound (Y : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
      (l : ℝ) * ‖elliottIntervalSum f g X Y h l b‖ ≤ 3 * C * X * (log X) ^ (-c₀) := by
    have hsplit : elliottIntervalSum f g X Y h l b =
        elliottProgressionSum f g (X + Y) h l b - elliottProgressionSum f g X h l b := by
      unfold elliottIntervalSum elliottProgressionSum
      have hN := Nat.floor_mono (show X ≤ X + Y by linarith)
      have hun : Icc 1 ⌊X + Y⌋₊ = Icc 1 ⌊X⌋₊ ∪ Ioc ⌊X⌋₊ ⌊X + Y⌋₊ := by ext; simp; omega
      rw [hun, sum_union (disjoint_left.mpr fun n hn hs => (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hs).1)]
      abel
    have h₁ := hprefix X le_rfl (by linarith)
    have h₂ := hprefix (X + Y) (by linarith) (by linarith)
    rw [hsplit]
    have hscale : K ^ (-lam) * (log X) ^ c₀ = (log X) ^ (-c₀) := by
      dsimp only [K, c₀]; rw [← rpow_mul hp.le, ← rpow_add hp]; congr 1; ring
    have hpow : 0 ≤ K ^ (-lam) := rpow_nonneg hK.le _
    have ht : ‖elliottProgressionSum f g (X + Y) h l b - elliottProgressionSum f g X h l b‖ ≤
        3 * C * X * K ^ (-lam) :=
      (norm_sub_le ..).trans ((add_le_add h₂ h₁).trans (by
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYX hC) hpow]))
    calc _ ≤ (log X) ^ c₀ * (3 * C * X * K ^ (-lam)) := mul_le_mul hlb ht (norm_nonneg _) (rpow_nonneg hp.le _)
         _ = 3 * C * X * (K ^ (-lam) * (log X) ^ c₀) := by ring
         _ = _ := by rw [hscale]
  have hσ₁ : σ ≤ 1 := (min_le_left ..).trans ((div_le_one hA').mpr (by linarith only [hA]))
  have hpow : c₀ + c₀ ≤ 1 := by dsimp only [c₀]; nlinarith only [mul_le_mul_of_nonneg_left hσ₁ hlam.le, hsmall]
  have hmul : (l : ℝ) * (log X) ^ c₀ ≤ X := calc
    _ ≤ (log X) ^ c₀ * (log X) ^ c₀ := mul_le_mul_of_nonneg_right hlb (rpow_nonneg hp.le _)
    _ = (log X) ^ (c₀ + c₀) := (rpow_add hp ..).symm
    _ ≤ log X := rpow_le_self_of_one_le hlog hpow
    _ ≤ X := log_le_self hx.le
  have hlX : (l : ℝ) ≤ X * (log X) ^ (-c₀) := by
    rw [rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hp _)]; exact hmul
  have hcost (Y : ℝ) (hY : 0 < Y) (β : ℝ) (hend : (l : ℝ) ≤ Y * (log X) ^ β)
      (hhalf : (l / Y) * ‖elliottIntervalSum f g X Y h l b‖ ≤ 3 * C * (log X) ^ β) :
      (l / Y) * ‖elliottClosedIntervalSum f g X Y h l b‖ ≤ (3 * C + 1) * (log X) ^ β := by
    have he : (l : ℝ) / Y ≤ (log X) ^ β := (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using hend)
    have htr := mul_le_mul_of_nonneg_left (closed_norm_r (H := Y) hX f g hf hg h l b)
      (div_nonneg (Nat.cast_nonneg l) hY.le)
    rw [mul_add, mul_one] at htr; linarith only [htr, hhalf, he]
  refine ⟨hcost X hx (-c₀) hlX ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hx]; linarith only [hbound X hx.le le_rfl]
  · intro Y hY hYX
    have hY' := (mul_pos hx (rpow_pos_of_pos hp _)).trans_le hY
    have hpow' : (log X) ^ (-c₀) = (log X) ^ (-c₀ / 2) * (log X) ^ (-c₀ / 2) := by
      rw [← rpow_add hp]; congr 1; ring
    have hnear : (l / Y) * ‖elliottIntervalSum f g X Y h l b‖ ≤ 3 * C * (log X) ^ (-c₀ / 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hY']
      apply (hbound Y hY'.le hYX).trans
      change 3 * C * X * (log X) ^ (-c₀) ≤ _; rw [hpow']
      have hm := mul_le_mul_of_nonneg_left hY (show 0 ≤ 3 * C * (log X) ^ (-c₀ / 2) by positivity)
      linarith only [hm]
    apply hcost Y hY' (-c₀ / 2) _ hnear
    apply hlX.trans; rw [hpow', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hY (rpow_nonneg hp.le _)

/-- Master symmetric closed-interval decay: both left-factor (`f`) and right-factor (`g`)
non-pretentiousness yield uniform dyadic and near-full closed-interval decay. -/
theorem dyadic_and_near_full_interval_elliott_symmetric (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ),
      ElliottClosedIntervalDecay A lam C ∧ ElliottClosedIntervalDecayRight A lam C := by
  obtain ⟨A, hA, lam, hlam, C, hC, hsm, H₁, H₂⟩ := stage2_unnormalized_rate_symmetric hθ hMRT h007
  exact ⟨A, hA, lam, hlam, C, hC,
    closed_interval_decay_of_rate hA hlam hsm hC.le H₁,
    closed_interval_decay_of_rate_right hA hlam hsm hC.le H₂⟩

/-- Master symmetric quantitative binary Elliott theorem on `[1, X]`. -/
theorem uniform_quantitative_binary_elliott_symmetric (hθ : ModFiveThetaInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000 : ℝ), ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ X : ℝ, 3 ≤ X →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → 1 ≤ l →
        ((h : ℝ) ≤ (elliottScaleL A (1 / 40) f X) ^ (1 / 100 : ℝ) →
          (l : ℝ) ≤ (elliottScaleL A (1 / 40) f X) ^ (lam / 4) →
          (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1 / 40) (lam / 2) f X) ∧
        ((h : ℝ) ≤ (elliottScaleL A (1 / 40) g X) ^ (1 / 100 : ℝ) →
          (l : ℝ) ≤ (elliottScaleL A (1 / 40) g X) ^ (lam / 4) →
          (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * elliottError A (1 / 40) (lam / 2) g X) := by
  obtain ⟨A, hA, lam, hlam, C, hC, _, H₁, H₂⟩ := stage2_unnormalized_rate_symmetric hθ hMRT h007
  refine ⟨A, hA, lam, hlam, C, hC, fun X hX f g hf hg h l b hh hl => ⟨?_, ?_⟩⟩
  · intro hh' hl'
    exact normalized_of_uniform_rate (by linarith only [hA]) hlam hC.le H₁ hX f g hf hg h l b hh hl hh' hl'
  · intro hh' hl'
    let L := elliottScaleL A (1 / 40) g X
    have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : (0 : ℝ) ≤ 1 / 40)
      (fun p hp => hg.2.1 p hp.pos)).1
    calc _ = (l : ℝ) * ((1 / X) * ‖elliottProgressionSum f g X h l b‖) := by ring
         _ ≤ L ^ (lam / 4) * (C * L ^ (-lam)) :=
            mul_le_mul hl' (H₂ X hX f g hf hg h l b hh hh' hl) (by positivity) (rpow_nonneg (by linarith : 0 ≤ L) _)
         _ = C * L ^ (lam / 4 - lam) := by rw [sub_eq_add_neg, rpow_add (zero_lt_one.trans_le hL)]; ring
         _ ≤ C * L ^ (-(lam / 2)) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) hC.le
         _ ≤ _ := mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) (by positivity) g) hC.le

end
end AllScalesEPSElliott
