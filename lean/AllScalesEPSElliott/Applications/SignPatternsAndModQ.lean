import AllScalesEPSElliott.Applications.ModQFourierCore
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales two-point joint equidistribution modulo `(q₁, q₂)` for general additive
functions (including all four pairs of `Ω` and `ω`) and all-scales two-point Liouville
sign patterns `(λ(n), λ(n + h)) = (ε₁, ε₂)` on prefix intervals `[1, X]`, dyadic
intervals `[X, 2X]`, and near-full short intervals `[X, X + H]` (`X (log X)^{-c₀} ≤ H ≤ X`),
uniformly over moving shifts `1 ≤ h ≤ (log X)^{θ_h}` and arithmetic progressions
`n ≡ b (mod l)` with `1 ≤ l ≤ (log X)^{θ_l}`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical

noncomputable section

/-- Non-trivial Fourier mode decay for `e((r₁/q₁) F₁(n) + (r₂/q₂) F₂(n + h))` on both `[1, X]` and `[X, X + H]`. -/
private theorem mod_q_nontriv_bounds (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput)
    (q₁ q₂ : ℕ) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (w₀ : ℝ) (c₁ c₂ : ℤ)
    (hc₁ : c₁.natAbs.Coprime q₁) (hc₂ : c₂.natAbs.Coprime q₂) :
    ∃ θh > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), c ≤ 1 / 4 ∧
      ∀ᶠ X : ℝ in atTop,
      ∀ (F₁ F₂ : ℕ → ℤ), IsAdditiveInt F₁ → IsAdditiveInt F₂ →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₁ p ≡ c₁ [ZMOD (q₁ : ℤ)]) →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₂ p ≡ c₂ [ZMOD (q₂ : ℤ)]) →
      ∀ (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (log X) ^ c →
        ∀ r₁ r₂ : ℕ, r₁ < q₁ → r₂ < q₂ → ¬(r₁ = 0 ∧ r₂ = 0) →
          (l / X) * ‖elliottProgressionSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X h l b‖ ≤
            C * (log X) ^ (-c) ∧
          ∀ H : ℝ, X * (log X) ^ (-c) ≤ H → H ≤ X →
            (l / H) * ‖elliottClosedIntervalSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X H h l b‖ ≤
              (3 * C + 1) * (log X) ^ (-c) := by
  have hM := proved_mertens_input
  have hP := classical_pnt_prime_sum_of_mod_five hθ
  obtain ⟨A, hA, lam, hlam, C, hC, hsm, rateL, rateR⟩ := stage2_unnormalized_rate_symmetric hθ hMRT h007
  have hdecL := closed_interval_decay_of_rate hA hlam hsm hC.le rateL
  have hdecR := closed_interval_decay_of_rate_right hA hlam hsm hC.le rateR
  let qm : ℕ := max q₁ q₂
  have hqm : (2 : ℝ) ≤ (qm : ℝ) := by exact_mod_cast le_trans hq₁ (le_max_left q₁ q₂)
  let δ : ℝ := 1 / (32 * (qm : ℝ) ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let σ : ℝ := min (1 / A) (δ / 40)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := lam * σ / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let c : ℝ := c₀ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_le : c ≤ 1 / 4 := by
    have hσ1 : σ ≤ 1 := (min_le_left _ _).trans ((div_le_one (by linarith)).mpr (by linarith))
    dsimp only [c, c₀]; nlinarith [mul_le_mul_of_nonneg_left hσ1 hlam.le, hsm]
  refine ⟨σ / 100, by positivity, c, hc, C, hC, hc_le, ?_⟩
  have hut := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [elliottIntervalDistanceLower_of_phase hM hV hP,
    elliott_high_frequency_distance hM hV hP,
    eventually_ge_atTop (3 : ℝ),
    hut.eventually_ge_atTop (max w₀ ((qm : ℝ) ^ 4))]
    with X hdistInt hdistPref hX hu F₁ F₂ hF₁ hF₂ hFp₁ hFp₂ h l b hh hhb hl hlb r₁ r₂ hr₁ hr₂ hne
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans hX)
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  let U := log (log X)
  have huw : w₀ ≤ U := (le_max_left _ _).trans hu
  have huq : (qm : ℝ) ^ 4 ≤ U := (le_max_right _ _).trans hu
  have hu0 : 0 ≤ U := (by positivity : (0 : ℝ) ≤ (qm : ℝ) ^ 4).trans huq
  have hq₁_le : (q₁ : ℝ) ≤ (qm : ℝ) := by exact_mod_cast le_max_left q₁ q₂
  have hq₂_le : (q₂ : ℝ) ≤ (qm : ℝ) := by exact_mod_cast le_max_right q₁ q₂
  have hl_le_c0 : (l : ℝ) ≤ (log X) ^ c₀ :=
    hlb.trans (rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [c]; linarith))
  have herr_eq : (log X) ^ (-(lam * min (1 / A) (δ / 40) / 2) / 2) = (log X) ^ (-c) := by
    dsimp only [c, c₀, σ]; congr 1; ring
  have hq_inv (q : ℕ) (hq2 : 2 ≤ q) (hqm' : (q : ℝ) ≤ qm) {α : ℝ} (hlo : 1 / (q : ℝ) ≤ |α|) :
      U ^ (-(1 / 4) : ℝ) ≤ |α| ∧ δ * U ≤ max (α ^ 2 * U) (sqrt U) / 32 ∧
      δ * U ≤ max (α ^ 2 * U) (sqrt U) / 16 := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlo' : 1 / (qm : ℝ) ≤ |α| := (one_div_le_one_div_of_le hqpos hqm').trans hlo
    have hU4 : U ^ (-(1 / 4) : ℝ) ≤ 1 / (qm : ℝ) := by
      rw [rpow_neg hu0, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      calc (qm : ℝ) = ((qm : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by rw [← rpow_natCast_mul (by positivity)]; norm_num
           _ ≤ U ^ (1 / 4 : ℝ) := rpow_le_rpow (by positivity) huq (by norm_num)
    have hsq : 1 / (qm : ℝ) ^ 2 ≤ α ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlo' 2
      simpa [div_pow, sq_abs] using this
    have hδ1 : δ * U ≤ (α ^ 2 * U) / 32 := by
      dsimp only [δ]; rw [show 1 / (32 * (qm : ℝ) ^ 2) * U = (1 / (qm : ℝ) ^ 2 * U) / 32 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hu0) (by norm_num)
    have hδ2 : (α ^ 2 * U) / 32 ≤ max (α ^ 2 * U) (sqrt U) / 32 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    have hδ3 : max (α ^ 2 * U) (sqrt U) / 32 ≤ max (α ^ 2 * U) (sqrt U) / 16 := by
      have : 0 ≤ max (α ^ 2 * U) (sqrt U) := le_trans (sqrt_nonneg U) (le_max_right _ _)
      linarith
    exact ⟨hU4.trans hlo', hδ1.trans hδ2, hδ1.trans (hδ2.trans hδ3)⟩
  have hscale (f : ℕ → ℂ) (hMstar : δ * U ≤ elliottMStar f X) :
      (log X) ^ σ ≤ elliottScaleL A (1 / 40) f X ∧
      (h : ℝ) ≤ (elliottScaleL A (1 / 40) f X) ^ (1 / 100 : ℝ) := by
    have hL : (log X) ^ σ ≤ elliottScaleL A (1 / 40) f X := by
      apply le_min (rpow_le_rpow_of_exponent_le hlog1 (min_le_left _ _))
      rw [rpow_def_of_pos hlogp, exp_le_exp]
      have hσ2 : σ ≤ δ / 40 := min_le_right _ _
      change U * σ ≤ (1 / 40) * elliottMStar f X
      linarith only [hMstar, mul_le_mul_of_nonneg_left hσ2 hu0]
    refine ⟨hL, hhb.trans ?_⟩
    rw [show σ / 100 = σ * (1 / 100) by ring, rpow_mul hlogp.le]
    exact rpow_le_rpow (rpow_nonneg hlogp.le _) hL (by norm_num)
  have hf1 := additiveModPhase_multiplicative (q := q₁) (r := r₁) hF₁
  have hf2 := additiveModPhase_multiplicative (q := q₂) (r := r₂) hF₂
  by_cases hr10 : r₁ = 0
  · have hr2pos : 0 < r₂ := Nat.pos_of_ne_zero (fun h0 => hne ⟨hr10, h0⟩)
    obtain ⟨α, hlo, hhi, hαeq⟩ := centered_freq_of_coprime hq₂ hr2pos hr₂ hc₂
    have ⟨hαU, hδI, hδU⟩ := hq_inv q₂ hq₂ hq₂_le hlo
    have hMstar : δ * U ≤ elliottMStar (additiveModPhase q₂ r₂ F₂) X :=
      hδU.trans (hdistPref w₀ α _ huw hαU hhi (fun p hp => hf2.2.1 p hp.pos)
        (fun p hp hwp => hαeq (F₂ p) (hFp₂ p hp hwp)))
    obtain ⟨hL, hhL⟩ := hscale _ hMstar
    have hdist : ElliottIntervalDistanceLower (additiveModPhase q₂ r₂ F₂) X (δ * U) :=
      fun q hq hq' χ t ht => hδI.trans (hdistInt w₀ α _ huw hαU hhi
        (fun p hp => hf2.2.1 p hp.pos) (fun p hp hwp => hαeq (F₂ p) (hFp₂ p hp hwp)) q hq hq' χ t ht)
    refine ⟨?_, fun H hHlo hHhi => ?_⟩
    · have hR := rateR X hX _ _ hf1 hf2 h l b hh hhL hl
      have hdcy := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hlogp _) hL (neg_nonpos.mpr hlam.le)
      have hb1 := mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hdcy hC.le)) (Nat.cast_nonneg l)
      rw [← rpow_mul hlogp.le] at hb1
      calc (l / X) * ‖elliottProgressionSum _ _ X h l b‖
          = (l : ℝ) * ((1 / X) * ‖elliottProgressionSum _ _ X h l b‖) := by ring
        _ ≤ (l : ℝ) * (C * (log X) ^ (σ * -lam)) := hb1
        _ ≤ (log X) ^ c * (C * (log X) ^ (σ * -lam)) := mul_le_mul_of_nonneg_right hlb (by positivity)
        _ = C * (log X) ^ (c + σ * -lam) := by rw [mul_left_comm, ← rpow_add hlogp]
        _ ≤ C * (log X) ^ (-c) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [c, c₀]; nlinarith [hσ, hlam])) hC.le
    · have hHlo' : X * (log X) ^ (-(lam * min (1 / A) (δ / 40) / 2) / 2) ≤ H := by rwa [herr_eq]
      have hbd := ((hdecR δ hδ).2 X hX _ _ hf1 hf2 hdist h l b hh hhb hl hl_le_c0).2 H hHlo' hHhi
      rwa [herr_eq] at hbd
  · have hr1pos : 0 < r₁ := Nat.pos_of_ne_zero hr10
    obtain ⟨α, hlo, hhi, hαeq⟩ := centered_freq_of_coprime hq₁ hr1pos hr₁ hc₁
    have ⟨hαU, hδI, hδU⟩ := hq_inv q₁ hq₁ hq₁_le hlo
    have hMstar : δ * U ≤ elliottMStar (additiveModPhase q₁ r₁ F₁) X :=
      hδU.trans (hdistPref w₀ α _ huw hαU hhi (fun p hp => hf1.2.1 p hp.pos)
        (fun p hp hwp => hαeq (F₁ p) (hFp₁ p hp hwp)))
    obtain ⟨hL, hhL⟩ := hscale _ hMstar
    have hdist : ElliottIntervalDistanceLower (additiveModPhase q₁ r₁ F₁) X (δ * U) :=
      fun q hq hq' χ t ht => hδI.trans (hdistInt w₀ α _ huw hαU hhi
        (fun p hp => hf1.2.1 p hp.pos) (fun p hp hwp => hαeq (F₁ p) (hFp₁ p hp hwp)) q hq hq' χ t ht)
    refine ⟨?_, fun H hHlo hHhi => ?_⟩
    · have hL' := rateL X hX _ _ hf1 hf2 h l b hh hhL hl
      have hdcy := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hlogp _) hL (neg_nonpos.mpr hlam.le)
      have hb1 := mul_le_mul_of_nonneg_left (hL'.trans (mul_le_mul_of_nonneg_left hdcy hC.le)) (Nat.cast_nonneg l)
      rw [← rpow_mul hlogp.le] at hb1
      calc (l / X) * ‖elliottProgressionSum _ _ X h l b‖
          = (l : ℝ) * ((1 / X) * ‖elliottProgressionSum _ _ X h l b‖) := by ring
        _ ≤ (l : ℝ) * (C * (log X) ^ (σ * -lam)) := hb1
        _ ≤ (log X) ^ c * (C * (log X) ^ (σ * -lam)) := mul_le_mul_of_nonneg_right hlb (by positivity)
        _ = C * (log X) ^ (c + σ * -lam) := by rw [mul_left_comm, ← rpow_add hlogp]
        _ ≤ C * (log X) ^ (-c) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [c, c₀]; nlinarith [hσ, hlam])) hC.le
    · have hHlo' : X * (log X) ^ (-(lam * min (1 / A) (δ / 40) / 2) / 2) ≤ H := by rwa [herr_eq]
      have hbd := ((hdecL δ hδ).2 X hX _ _ hf1 hf2 hdist h l b hh hhb hl hl_le_c0).2 H hHlo' hHhi
      rwa [herr_eq] at hbd

/-- **All-Scales Joint Mod-`(q₁, q₂)` Equidistribution for General Additive Functions.**
Unconditionally (relative to the 4 Stage 1/Stage 2 literature interfaces) establishes power-of-`log X`
equidistribution of `(F₁(n) mod q₁, F₂(n + h) mod q₂)` across ALL scales `[1, X]`, dyadic `[X, 2X]`,
and near-full short intervals `[X, X + H]` (`X (log X)^{-c₀} ≤ H ≤ X`), uniformly over all additive
functions `F₁, F₂` with constant coprime prime residues, all target residues `a₁, a₂`, moving shifts
`1 ≤ h ≤ (log X)^{θ_h}`, and moving arithmetic progressions `n ≡ b (mod l)` (`1 ≤ l ≤ (log X)^{θ_l}`). -/
theorem all_scales_joint_mod_q_equidistribution (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput)
    (q₁ q₂ : ℕ) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (w₀ : ℝ) (c₁ c₂ : ℤ)
    (hc₁ : c₁.natAbs.Coprime q₁) (hc₂ : c₂.natAbs.Coprime q₂) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop,
      ∀ (F₁ F₂ : ℕ → ℤ), IsAdditiveInt F₁ → IsAdditiveInt F₂ →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₁ p ≡ c₁ [ZMOD (q₁ : ℤ)]) →
      (∀ p : ℕ, p.Prime → w₀ < (p : ℝ) → F₂ p ≡ c₂ [ZMOD (q₂ : ℤ)]) →
      ∀ (a₁ a₂ : ℤ) (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (log X) ^ θl →
        |(l / X) * (jointModPrefixCount F₁ F₂ q₁ q₂ a₁ a₂ X h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
          B * (log X) ^ (-c) ∧
        ∀ H : ℝ, X * (log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ X H h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
            B * (log X) ^ (-c) := by
  obtain ⟨θh, hθh, c, hc, C, hC, hcle, Hnt⟩ :=
    mod_q_nontriv_bounds hθ hV hMRT h007 q₁ q₂ hq₁ hq₂ w₀ c₁ c₂ hc₁ hc₂
  refine ⟨θh, hθh, c, hc, c, hc, c, hc, 3 * C + 5, by positivity, ?_⟩
  filter_upwards [Hnt, eventually_ge_atTop (3 : ℝ),
    (tendsto_exp_div_pow_atTop 2).comp tendsto_log_atTop |>.eventually_ge_atTop 1]
    with X hnt hX hexp F₁ F₂ hF₁ hF₂ hFp₁ hFp₂ a₁ a₂ h l b hh hhb hl hlb
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans hX)
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  have herr_nn : 0 ≤ (log X) ^ (-c) := rpow_nonneg hlogp.le _
  have hq₁_pos : 0 < q₁ := by omega
  have hq₂_pos : 0 < q₂ := by omega
  have hlog_sq_le_X : (log X) ^ 2 ≤ X := by
    change 1 ≤ exp (log X) / (log X) ^ 2 at hexp
    rw [exp_log hXpos, le_div_iff₀ (sq_pos_of_pos hlogp), one_mul] at hexp
    exact hexp
  have h0_phase (q : ℕ) (F : ℕ → ℤ) (n : ℕ) : additiveModPhase q 0 F n = 1 := by
    simp [additiveModPhase, additiveChar]
  have hl_div_Y {Y : ℝ} (hY : X * (log X) ^ (-c) ≤ Y) : (l : ℝ) / Y ≤ (log X) ^ (-c) := by
    have hYpos : 0 < Y := (mul_pos hXpos (rpow_pos_of_pos hlogp _)).trans_le hY
    rw [div_le_iff₀ hYpos]
    have hmul : (l : ℝ) ≤ X * (log X) ^ (-(2 * c)) := by
      rw [rpow_neg hlogp.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hlogp _)]
      calc (l : ℝ) * (log X) ^ (2 * c) ≤ (log X) ^ c * (log X) ^ (2 * c) :=
              mul_le_mul_of_nonneg_right hlb (rpow_nonneg hlogp.le _)
           _ = (log X) ^ (c + 2 * c) := (rpow_add hlogp ..).symm
           _ ≤ (log X) ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hlog1 (by linarith)
           _ = (log X) ^ 2 := by norm_cast
           _ ≤ X := hlog_sq_le_X
    calc (l : ℝ) ≤ X * (log X) ^ (-(2 * c)) := hmul
         _ = X * (log X) ^ (-c) * (log X) ^ (-c) := by rw [mul_assoc, ← rpow_add hlogp]; congr 2; ring
         _ ≤ Y * (log X) ^ (-c) := mul_le_mul_of_nonneg_right hY herr_nn
         _ = (log X) ^ (-c) * Y := mul_comm _ _
  have hnt' := hnt F₁ F₂ hF₁ hF₂ hFp₁ hFp₂ h l b hh hhb hl hlb
  constructor
  · have hS00 : elliottProgressionSum (additiveModPhase q₁ 0 F₁) (additiveModPhase q₂ 0 F₂) X h l b =
        ((((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) : ℂ) := by
      unfold elliottProgressionSum
      simp only [h0_phase, mul_one, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    have h00_err : |(l / X) * (elliottProgressionSum (additiveModPhase q₁ 0 F₁)
        (additiveModPhase q₂ 0 F₂) X h l b).re - 1| ≤ 3 * (log X) ^ (-c) := by
      rw [hS00, Complex.ofReal_re]
      have hcnt := card_prefix_modEq_error (by linarith : 1 ≤ X) hl b
      have heq : (l / X) * (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) - 1 =
          (l / X) * ((((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) - X / l) := by
        have hlr : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
        field_simp [hXpos.ne', hlr]
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hXle : X * (log X) ^ (-c) ≤ X :=
        mul_le_of_le_one_right hXpos.le (rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith))
      exact (mul_le_mul (hl_div_Y hXle) hcnt (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hres := fourier_2d_assemble hq₁_pos hq₂_pos a₁ a₂ l hXpos herr_nn hC.le
      (fun r₁ r₂ => elliottProgressionSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X h l b)
      (jointModPrefixCount F₁ F₂ q₁ q₂ a₁ a₂ X h l b)
      (jointModPrefixCount_fourier F₁ F₂ hq₁_pos hq₂_pos a₁ a₂ X h l b)
      ⟨h00_err, by rw [hS00, Complex.ofReal_im]⟩
      (fun r₁ hr₁ r₂ hr₂ hne => (hnt' r₁ r₂ (mem_range.mp hr₁) (mem_range.mp hr₂) hne).1)
    exact hres.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) herr_nn)
  · intro H hHlo hHhi
    have hHpos : 0 < H := (mul_pos hXpos (rpow_pos_of_pos hlogp _)).trans_le hHlo
    have hS00 : elliottClosedIntervalSum (additiveModPhase q₁ 0 F₁) (additiveModPhase q₂ 0 F₂) X H h l b =
        ((((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) : ℂ) := by
      unfold elliottClosedIntervalSum
      simp only [h0_phase, mul_one, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    have h00_err : |(l / H) * (elliottClosedIntervalSum (additiveModPhase q₁ 0 F₁)
        (additiveModPhase q₂ 0 F₂) X H h l b).re - 1| ≤ 3 * (log X) ^ (-c) := by
      rw [hS00, Complex.ofReal_re]
      have hcnt := card_closedInterval_modEq_error (by linarith : 1 ≤ X) hHpos.le hl b
      have heq : (l / H) * (((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) - 1 =
          (l / H) * ((((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) - H / l) := by
        have hlr : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
        field_simp [hHpos.ne', hlr]
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (hl_div_Y hHlo) hcnt (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hres := fourier_2d_assemble hq₁_pos hq₂_pos a₁ a₂ l hHpos herr_nn (by positivity)
      (fun r₁ r₂ => elliottClosedIntervalSum (additiveModPhase q₁ r₁ F₁) (additiveModPhase q₂ r₂ F₂) X H h l b)
      (jointModClosedCount F₁ F₂ q₁ q₂ a₁ a₂ X H h l b)
      (jointModClosedCount_fourier F₁ F₂ hq₁_pos hq₂_pos a₁ a₂ X H h l b)
      ⟨h00_err, by rw [hS00, Complex.ofReal_im]⟩
      (fun r₁ hr₁ r₂ hr₂ hne => (hnt' r₁ r₂ (mem_range.mp hr₁) (mem_range.mp hr₂) hne).2 H hHlo hHhi)
    exact hres.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) herr_nn)

/-- **All-Scales Joint Mod-`(q₁, q₂)` Equidistribution for `(Ω, Ω)`, `(ω, ω)`, `(Ω, ω)`, `(ω, Ω)`.** -/
theorem all_scales_prime_count_mod_q (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput)
    (q₁ q₂ : ℕ) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop,
      ∀ (m₁ m₂ : PrimeCountMode) (a₁ a₂ : ℤ) (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (log X) ^ θl →
        |(l / X) * (jointModPrefixCount (fun n => (modeCount m₁ n : ℤ))
            (fun n => (modeCount m₂ n : ℤ)) q₁ q₂ a₁ a₂ X h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
          B * (log X) ^ (-c) ∧
        ∀ H : ℝ, X * (log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (jointModClosedCount (fun n => (modeCount m₁ n : ℤ))
              (fun n => (modeCount m₂ n : ℤ)) q₁ q₂ a₁ a₂ X H h l b : ℝ) - 1 / ((q₁ : ℝ) * q₂)| ≤
            B * (log X) ^ (-c) := by
  obtain ⟨θh, hθh, θl, hθl, c₀, hc₀, c, hc, B, hB, H⟩ :=
    all_scales_joint_mod_q_equidistribution hθ hV hMRT h007 q₁ q₂ hq₁ hq₂ 0 1 1
      (by simp) (by simp)
  refine ⟨θh, hθh, θl, hθl, c₀, hc₀, c, hc, B, hB, ?_⟩
  filter_upwards [H] with X hX m₁ m₂ a₁ a₂ h l b hh hhb hl hlb
  have hmode_prime (m : PrimeCountMode) (p : ℕ) (hp : p.Prime) : (modeCount m p : ℤ) = 1 := by
    cases m <;> simp [modeCount, bigOmega, omega, hp.primeFactors, cardFactors_apply_prime hp]
  exact hX (fun n => (modeCount m₁ n : ℤ)) (fun n => (modeCount m₂ n : ℤ))
    (isAdditiveInt_modeCount m₁) (isAdditiveInt_modeCount m₂)
    (fun p hp _ => by rw [hmode_prime m₁ p hp])
    (fun p hp _ => by rw [hmode_prime m₂ p hp])
    a₁ a₂ h l b hh hhb hl hlb

/-- Count of Liouville sign pattern `(λ(n), λ(n + h)) = (ε₁, ε₂)` on `[1, X]`, `n ≡ b (mod l)`. -/
def liouvillePatternPrefixCount (ε₁ ε₂ : ℤ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ liouville n = ε₁ ∧ liouville (n + h) = ε₂).card

/-- Count of Liouville sign pattern `(λ(n), λ(n + h)) = (ε₁, ε₂)` on `[X, X + H]`, `n ≡ b (mod l)`. -/
def liouvillePatternClosedCount (ε₁ ε₂ : ℤ) (X H : ℝ) (h l : ℕ) (b : ℤ) : ℕ :=
  ((Icc ⌈X⌉₊ ⌊X + H⌋₊).filter fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ liouville n = ε₁ ∧ liouville (n + h) = ε₂).card

private theorem liouville_eq_sign_iff {n : ℕ} (hn : 0 < n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    liouville n = ε ↔ (bigOmega n : ℤ) ≡ (if ε = 1 then 0 else 1) [ZMOD (2 : ℤ)] := by
  rw [liouville_apply hn.ne']
  change (-1 : ℤ) ^ bigOmega n = ε ↔ _
  rcases hε with rfl | rfl
  · simp only [↓reduceIte]
    rw [neg_one_pow_eq_one_iff_even (by decide), Int.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    rw [neg_one_pow_eq_neg_one_iff_odd (by decide), Int.modEq_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩

/-- **All-Scales Two-Point Liouville Sign Patterns on Prefix, Dyadic, and Near-Full Short Intervals.**
All 4 sign patterns `(λ(n), λ(n + h)) = (ε₁, ε₂) ∈ {-1, 1}²` occur with exact density
`1/4 + O((log X)^{-c})` at ALL scales `X`, uniformly on `[1, X]`, dyadic `[X, 2X]`, and closed
intervals `[X, X + H]` (`X (log X)^{-c₀} ≤ H ≤ X`), over moving shifts `1 ≤ h ≤ (log X)^{θ_h}`
and moving arithmetic progressions `n ≡ b (mod l)` (`1 ≤ l ≤ (log X)^{θ_l}`). -/
theorem all_scales_liouville_sign_patterns (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop,
      ∀ (ε₁ ε₂ : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∀ (h l : ℕ) (b : ℤ),
        1 ≤ h → (h : ℝ) ≤ (log X) ^ θh → 1 ≤ l → (l : ℝ) ≤ (log X) ^ θl →
        |(l / X) * (liouvillePatternPrefixCount ε₁ ε₂ X h l b : ℝ) - 1 / 4| ≤ B * (log X) ^ (-c) ∧
        ∀ H : ℝ, X * (log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (liouvillePatternClosedCount ε₁ ε₂ X H h l b : ℝ) - 1 / 4| ≤ B * (log X) ^ (-c) := by
  obtain ⟨θh, hθh, θl, hθl, c₀, hc₀, c, hc, B, hB, H⟩ :=
    all_scales_prime_count_mod_q hθ hV hMRT h007 2 2 le_rfl le_rfl
  refine ⟨θh, hθh, θl, hθl, c₀, hc₀, c, hc, B, hB, ?_⟩
  filter_upwards [H, eventually_ge_atTop (1 : ℝ)] with X hX hX1 ε₁ ε₂ hε₁ hε₂ h l b hh hhb hl hlb
  let a₁ : ℤ := if ε₁ = 1 then 0 else 1
  let a₂ : ℤ := if ε₂ = 1 then 0 else 1
  have hspec := hX .total .total a₁ a₂ h l b hh hhb hl hlb
  have h14 : (1 : ℝ) / ((2 : ℕ) * (2 : ℕ)) = 1 / 4 := by norm_num
  rw [h14] at hspec
  have hpref_eq : liouvillePatternPrefixCount ε₁ ε₂ X h l b =
      jointModPrefixCount (fun n => (modeCount .total n : ℤ))
        (fun n => (modeCount .total n : ℤ)) 2 2 a₁ a₂ X h l b := by
    unfold liouvillePatternPrefixCount jointModPrefixCount
    congr 1; ext n; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hm, hl1, hl2⟩
      exact ⟨⟨hn1, hn2⟩, hm, (liouville_eq_sign_iff hn1 hε₁).mp hl1,
        (liouville_eq_sign_iff (by omega) hε₂).mp hl2⟩
    · rintro ⟨⟨hn1, hn2⟩, hm, hl1, hl2⟩
      exact ⟨⟨hn1, hn2⟩, hm, (liouville_eq_sign_iff hn1 hε₁).mpr hl1,
        (liouville_eq_sign_iff (by omega) hε₂).mpr hl2⟩
  have hcl_eq (Hlen : ℝ) : liouvillePatternClosedCount ε₁ ε₂ X Hlen h l b =
      jointModClosedCount (fun n => (modeCount .total n : ℤ))
        (fun n => (modeCount .total n : ℤ)) 2 2 a₁ a₂ X Hlen h l b := by
    unfold liouvillePatternClosedCount jointModClosedCount
    have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    congr 1; ext n; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hm, hl1, hl2⟩
      exact ⟨⟨hn1, hn2⟩, hm, (liouville_eq_sign_iff (by omega) hε₁).mp hl1,
        (liouville_eq_sign_iff (by omega) hε₂).mp hl2⟩
    · rintro ⟨⟨hn1, hn2⟩, hm, hl1, hl2⟩
      exact ⟨⟨hn1, hn2⟩, hm, (liouville_eq_sign_iff (by omega) hε₁).mpr hl1,
        (liouville_eq_sign_iff (by omega) hε₂).mpr hl2⟩
  rw [hpref_eq]
  refine ⟨hspec.1, fun Hlen hlo hhi => ?_⟩
  rw [hcl_eq Hlen]
  exact hspec.2 Hlen hlo hhi

end
end AllScalesEPSElliott
