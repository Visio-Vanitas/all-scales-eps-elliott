import AllScalesEPSElliott.Applications.MobiusSignHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales Möbius non-zero sign patterns `(μ(n), μ(n + h)) = (ε₁, ε₂) ∈ {-1, 1}²`
on `[1, X]` and near-full closed intervals `[X, X + H]` (`X (log X)^{-c₀} ≤ H ≤ X`),
uniformly over moving shifts `1 ≤ h ≤ (log X)^{θ_h}` and moving arithmetic progressions
`n ≡ b (mod l)` (`1 ≤ l ≤ (log X)^{θ_l}`).
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- Helper finishing both the prefix and closed-interval branches of `all_scales_mobius_sign_patterns`. -/
private theorem mobius_branches {X C c₀ c : ℝ} {ε₁ ε₂ : ℤ} {h l D : ℕ} {b : ℤ}
    (hX : 16 ≤ X) (hC : 0 < C) (hc₀ : 0 < c₀) (hc_def : c = c₀ / 4) (hc_le1 : c ≤ 1 / 4)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hh : 1 ≤ h) (hl : 1 ≤ l) (hD1 : 1 ≤ D)
    (hsqrtX : 10 * (log X) ^ 4 ≤ sqrt X) (hXbig : 10 * (log X) ^ 4 ≤ X) (hh_le_X : (h : ℝ) ≤ X)
    (hlb_c : (l : ℝ) ≤ (log X) ^ (c / 4)) (hDhi : (D : ℝ) ≤ 2 * (log X) ^ (3 * c / 2))
    (hD_err : 26 * (l : ℝ) * (h : ℝ) / (D : ℝ) ≤ 26 * (log X) ^ (-c))
    (hpref_corr : ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      (f = (fun n => (μ n : ℂ)) ∨ g = (fun n => (μ n : ℂ))) →
      (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * (log X) ^ (-c))
    (hcl_corr : ∀ {H : ℝ}, X * (log X) ^ (-c₀ / 2) ≤ H → H ≤ X →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      (f = (fun n => (μ n : ℂ)) ∨ g = (fun n => (μ n : ℂ))) →
      (l / H) * ‖elliottClosedIntervalSum f g X H h l b‖ ≤ (3 * C + 1) * (log X) ^ (-c)) :
    |(l / X) * (mobiusPatternPrefixCount ε₁ ε₂ X h l b : ℝ) - sqfPairDensity h l b / 4| ≤
      (3 * C + 40) * (log X) ^ (-c) ∧
    ∀ H : ℝ, X * (log X) ^ (-c₀ / 2) ≤ H → H ≤ X →
      |(l / H) * (mobiusPatternClosedCount ε₁ ε₂ X H h l b : ℝ) - sqfPairDensity h l b / 4| ≤
        (3 * C + 40) * (log X) ^ (-c) := by
  have hXpos : 0 < X := by linarith
  have hX3 : 3 ≤ X := by linarith
  have hlog1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans hX3)
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  have hc : 0 < c := by linarith
  have hpos : 0 ≤ (log X) ^ (-c) := rpow_nonneg hlogp.le _
  constructor
  · have hXlo : X * (log X) ^ (-c₀ / 2) ≤ X :=
      mul_le_of_le_one_right hXpos.le (rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith))
    have h2lX : 2 * (l : ℝ) / X ≤ (log X) ^ (-c) := by
      rw [div_le_iff₀ hXpos]
      have h4 : (log X) ^ (c / 4) ≤ (log X) ^ (4 - c) := rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      have h4e : (log X) ^ (4 - c) = (log X) ^ (-c) * (log X) ^ 4 := by
        rw [show (log X) ^ 4 = (log X) ^ (4 : ℝ) by norm_cast, ← rpow_add hlogp]; congr 1; ring
      have h5 : (log X) ^ (-c) * (10 * (log X) ^ 4) ≤ (log X) ^ (-c) * X :=
        mul_le_mul_of_nonneg_left hXbig hpos
      have h4pos : 0 ≤ (log X) ^ (4 - c) := rpow_nonneg hlogp.le _
      linarith only [hlb_c, h4, h4e, h5, h4pos,
        show (log X) ^ (-c) * (10 * (log X) ^ 4) = 10 * ((log X) ^ (-c) * (log X) ^ 4) by ring]
    have hsqf_clean : |((l / X) * (∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
        ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2))) - sqfPairDensity h l b| ≤ 33 * (log X) ^ (-c) := by
      have hsqf := squarefree_pair_prefix_asymptotic hX3 hh hl hD1 b
      have hge := mobius_geom_err hX hc₀ hc_def hc_le1 hsqrtX hlb_c hDhi hXlo
      have hsq_rt : sqrt (X + h) ≤ sqrt (3 * X) := sqrt_le_sqrt (by linarith)
      have hmono : 2 * (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / X ≤
          2 * ((l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (3 * X) + 1) / X) := by
        rw [show 2 * (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / X =
          2 * ((l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / X) by ring]
        gcongr
      linarith only [hsqf, hD_err, hge, hmono, h2lX]
    have hc1 := hpref_corr _ _ moebius_mul_bdd' moebiusSq_mul_bdd' (Or.inl rfl)
    have hc2 := hpref_corr _ _ moebiusSq_mul_bdd' moebius_mul_bdd' (Or.inr rfl)
    have hc3 := hpref_corr _ _ moebius_mul_bdd' moebius_mul_bdd' (Or.inl rfl)
    unfold elliottProgressionSum at hc1 hc2 hc3
    have hcomb := mobius_pattern_combine (s := Icc 1 ⌊X⌋₊) (by positivity : 0 ≤ (l : ℝ) / X) hε₁ hε₂ hsqf_clean hc1 hc2 hc3
    refine hcomb.trans ?_; linarith only [mul_nonneg hC.le hpos, hpos]
  · intro H hHlo hHhi
    have hHpos : 0 < H := (mul_pos hXpos (rpow_pos_of_pos hlogp _)).trans_le hHlo
    have hsqf_clean : |((l / H) * (∑ n ∈ (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
        ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2))) - sqfPairDensity h l b| ≤ 29 * (log X) ^ (-c) := by
      have hsqf := squarefree_pair_closedInterval_asymptotic (by linarith : 1 ≤ X) hHpos hh hl hD1 b
      have hge := mobius_geom_err hX hc₀ hc_def hc_le1 hsqrtX hlb_c hDhi hHlo
      have hsq_rt : sqrt (X + H + h) ≤ sqrt (3 * X) := sqrt_le_sqrt (by linarith)
      have hmono : (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + H + h) + 1) / H ≤
          (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (3 * X) + 1) / H := by gcongr
      linarith only [hsqf, hD_err, hge, hmono]
    have hc1 := hcl_corr hHlo hHhi _ _ moebius_mul_bdd' moebiusSq_mul_bdd' (Or.inl rfl)
    have hc2 := hcl_corr hHlo hHhi _ _ moebiusSq_mul_bdd' moebius_mul_bdd' (Or.inr rfl)
    have hc3 := hcl_corr hHlo hHhi _ _ moebius_mul_bdd' moebius_mul_bdd' (Or.inl rfl)
    unfold elliottClosedIntervalSum at hc1 hc2 hc3
    have hcomb := mobius_pattern_combine (s := Icc ⌈X⌉₊ ⌊X + H⌋₊) (by positivity : 0 ≤ (l : ℝ) / H) hε₁ hε₂ hsqf_clean hc1 hc2 hc3
    refine hcomb.trans ?_; linarith only [mul_nonneg hC.le hpos, hpos]

/-- Pointwise scale and correlation setup for Möbius sign patterns at a fixed large `X`. -/
private theorem mobius_at_scale {A lam C X : ℝ} {ε₁ ε₂ : ℤ} {h l : ℕ} {b : ℤ}
    (hA : 1000 ≤ A) (hlam : 0 < lam) (hC : 0 < C) (hsm : lam ≤ 1 / 100)
    (rateL : ElliottUnnormalizedRate A lam C) (rateR : ElliottUnnormalizedRateRight A lam C)
    (hdecL : ElliottClosedIntervalDecay A lam C) (hdecR : ElliottClosedIntervalDecayRight A lam C)
    (hX : 16 ≤ X) (hu16 : 16 ≤ log (log X)) (hsqX : 10 ≤ sqrt X / (log X) ^ 4)
    (hdistInt : ∀ (w α : ℝ) (f : ℕ → ℂ), w ≤ log (log X) → (log (log X)) ^ (-(1 / 4) : ℝ) ≤ |α| → |α| ≤ 1 / 2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ElliottIntervalDistanceLower f X (max (α ^ 2 * log (log X)) (sqrt (log (log X))) / 32))
    (hdistPref : ∀ (w α : ℝ) (f : ℕ → ℂ), w ≤ log (log X) → (log (log X)) ^ (-(1 / 4) : ℝ) ≤ |α| → |α| ≤ 1 / 2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α ^ 2 * log (log X)) (sqrt (log (log X))) / 16 ≤ elliottMStar f X)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hh : 1 ≤ h) (hhb : (h : ℝ) ≤ (log X) ^ min (min (1 / A) ((1 / 128 : ℝ) / 40) / 100) ((lam * min (1 / A) ((1 / 128 : ℝ) / 40) / 2 / 4) / 4))
    (hl : 1 ≤ l) (hlb : (l : ℝ) ≤ (log X) ^ min ((lam * min (1 / A) ((1 / 128 : ℝ) / 40) / 2) / 2) ((lam * min (1 / A) ((1 / 128 : ℝ) / 40) / 2 / 4) / 4)) :
    let σ := min (1 / A) ((1 / 128 : ℝ) / 40)
    let c₀ := lam * σ / 2
    let c := c₀ / 4
    |(l / X) * (mobiusPatternPrefixCount ε₁ ε₂ X h l b : ℝ) - sqfPairDensity h l b / 4| ≤
      (3 * C + 40) * (log X) ^ (-c) ∧
    ∀ H : ℝ, X * (log X) ^ (-c₀ / 2) ≤ H → H ≤ X →
      |(l / H) * (mobiusPatternClosedCount ε₁ ε₂ X H h l b : ℝ) - sqfPairDensity h l b / 4| ≤
        (3 * C + 40) * (log X) ^ (-c) := by
  let δ : ℝ := 1 / 128
  have hδ : 0 < δ := by norm_num
  let σ : ℝ := min (1 / A) (δ / 40)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := lam * σ / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let c : ℝ := c₀ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hXpos : 0 < X := by linarith
  have hX3 : 3 ≤ X := by linarith
  have hlog1 : 1 ≤ log X := (le_log_iff_exp_le hXpos).mpr (exp_one_lt_three.le.trans hX3)
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  let U := log (log X)
  have hu0 : 0 ≤ U := by linarith
  have hαU : U ^ (-(1 / 4) : ℝ) ≤ |(1 / 2 : ℝ)| := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), rpow_neg hu0, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by rw [← rpow_natCast_mul (by norm_num)]; norm_num
         _ ≤ U ^ (1 / 4 : ℝ) := rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hmu_prime (p : ℕ) (hp : p.Prime) : (μ p : ℂ) = additiveChar (1 / 2) 1 := by
    rw [moebius_apply_prime hp]; unfold additiveChar; push_cast
    rw [show 2 * (π : ℂ) * (1 / 2) * 1 * Complex.I = (π : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
  have hδU1 : δ * U ≤ max ((1 / 2 : ℝ) ^ 2 * U) (sqrt U) / 32 := by
    dsimp [δ]; have := le_max_left ((1 / 2 : ℝ) ^ 2 * U) (sqrt U); linarith
  have hδU2 : δ * U ≤ max ((1 / 2 : ℝ) ^ 2 * U) (sqrt U) / 16 := by
    have : 0 ≤ max ((1 / 2 : ℝ) ^ 2 * U) (sqrt U) := le_trans (sqrt_nonneg U) (le_max_right _ _)
    linarith
  have hMstar_mu : δ * U ≤ elliottMStar (fun n => (μ n : ℂ)) X :=
    hδU2.trans (hdistPref 0 (1 / 2) _ hu0 hαU (by norm_num) (fun p hp => moebius_mul_bdd'.2.1 p hp.pos)
      (fun p hp _ => hmu_prime p hp))
  have hdist_mu : ElliottIntervalDistanceLower (fun n => (μ n : ℂ)) X (δ * U) :=
    fun q hq hq' χ t ht => hδU1.trans (hdistInt 0 (1 / 2) _ hu0 hαU (by norm_num)
      (fun p hp => moebius_mul_bdd'.2.1 p hp.pos) (fun p hp _ => hmu_prime p hp) q hq hq' χ t ht)
  have hhb_s : (h : ℝ) ≤ (log X) ^ (σ / 100) := hhb.trans (rpow_le_rpow_of_exponent_le hlog1 (min_le_left _ _))
  have hhb_c : (h : ℝ) ≤ (log X) ^ (c / 4) := hhb.trans (rpow_le_rpow_of_exponent_le hlog1 (min_le_right _ _))
  have hlb_s : (l : ℝ) ≤ (log X) ^ (c₀ / 2) := hlb.trans (rpow_le_rpow_of_exponent_le hlog1 (min_le_left _ _))
  have hlb_c : (l : ℝ) ≤ (log X) ^ (c / 4) := hlb.trans (rpow_le_rpow_of_exponent_le hlog1 (min_le_right _ _))
  have hlb_c0 : (l : ℝ) ≤ (log X) ^ c₀ := hlb_s.trans (rpow_le_rpow_of_exponent_le hlog1 (by linarith))
  have hLmu : (log X) ^ σ ≤ elliottScaleL A (1 / 40) (fun n => (μ n : ℂ)) X := by
    apply le_min (rpow_le_rpow_of_exponent_le hlog1 (min_le_left _ _))
    rw [rpow_def_of_pos hlogp, exp_le_exp]
    have hσ2 : σ ≤ δ / 40 := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hσ2 hu0
    have h2 : (1 / 40) * (δ * U) ≤ (1 / 40) * elliottMStar (fun n => (μ n : ℂ)) X :=
      mul_le_mul_of_nonneg_left hMstar_mu (by norm_num)
    change U * σ ≤ (1 / 40) * elliottMStar (fun n => (μ n : ℂ)) X
    linarith only [h1, h2, show U * (δ / 40) = (1 / 40) * (δ * U) by ring]
  have hhL : (h : ℝ) ≤ (elliottScaleL A (1 / 40) (fun n => (μ n : ℂ)) X) ^ (1 / 100 : ℝ) := by
    apply hhb_s.trans; rw [show σ / 100 = σ * (1 / 100) by ring, rpow_mul hlogp.le]
    exact rpow_le_rpow (rpow_nonneg hlogp.le _) hLmu (by norm_num)
  let D : ℕ := ⌊(l : ℝ) * (h : ℝ) * (log X) ^ c⌋₊ + 1
  have hD1 : 1 ≤ D := by omega
  have hDlo : (l : ℝ) * (h : ℝ) * (log X) ^ c ≤ (D : ℝ) := by
    dsimp [D]; push_cast; linarith [Nat.lt_floor_add_one ((l : ℝ) * (h : ℝ) * (log X) ^ c)]
  have hDhi : (D : ℝ) ≤ 2 * (log X) ^ (3 * c / 2) := by
    have hfl : (⌊(l : ℝ) * (h : ℝ) * (log X) ^ c⌋₊ : ℝ) ≤ (l : ℝ) * (h : ℝ) * (log X) ^ c :=
      Nat.floor_le (by positivity)
    have hprod : (l : ℝ) * (h : ℝ) * (log X) ^ c ≤ (log X) ^ (3 * c / 2) := by
      calc (l : ℝ) * (h : ℝ) * (log X) ^ c
          ≤ (log X) ^ (c / 4) * (log X) ^ (c / 4) * (log X) ^ c :=
            mul_le_mul_of_nonneg_right (mul_le_mul hlb_c hhb_c (Nat.cast_nonneg h) (by positivity)) (by positivity)
        _ = (log X) ^ (3 * c / 2) := by rw [← rpow_add hlogp, ← rpow_add hlogp]; congr 1; ring
    have h1pow : (1 : ℝ) ≤ (log X) ^ (3 * c / 2) := one_le_rpow hlog1 (by positivity)
    dsimp [D]; push_cast; linarith
  have hD_err : 26 * (l : ℝ) * (h : ℝ) / (D : ℝ) ≤ 26 * (log X) ^ (-c) := by
    calc 26 * (l : ℝ) * (h : ℝ) / (D : ℝ)
        ≤ 26 * (l : ℝ) * (h : ℝ) / ((l : ℝ) * (h : ℝ) * (log X) ^ c) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDlo
      _ = 26 * (log X) ^ (-c) := by
          rw [rpow_neg hlogp.le]
          have hl0 : (l : ℝ) ≠ 0 := by positivity
          have hh0 : (h : ℝ) ≠ 0 := by positivity
          have hlc0 : (log X) ^ c ≠ 0 := (rpow_pos_of_pos hlogp c).ne'
          field_simp [hl0, hh0, hlc0]
  have hc_le1 : c ≤ 1 / 4 := by
    have hσ1 : σ ≤ 1 := (min_le_left _ _).trans ((div_le_one (by linarith)).mpr (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hσ1 hlam.le
    dsimp [c, c₀]; linarith
  have hsqrtX : 10 * (log X) ^ 4 ≤ sqrt X := (le_div_iff₀ (pow_pos hlogp 4)).mp hsqX
  have hXbig : 10 * (log X) ^ 4 ≤ X := by
    have h1 : 1 ≤ sqrt X := by
      have : (1 : ℝ) ≤ (log X) ^ 4 := one_le_pow₀ hlog1; linarith
    have h2 : sqrt X ≤ X := by
      have hsq := mul_self_sqrt hXpos.le
      calc sqrt X = 1 * sqrt X := (one_mul _).symm
           _ ≤ sqrt X * sqrt X := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg X)
           _ = X := hsq
    linarith
  have hh_le_X : (h : ℝ) ≤ X := by
    have hpow : (log X) ^ (c / 4) ≤ (log X) ^ 4 := by
      rw [show (log X) ^ 4 = (log X) ^ (4 : ℝ) by norm_cast]
      exact rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    linarith [hhb_c, hpow, hXbig, pow_nonneg hlogp.le 4]
  have hpref_corr (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
      (hwhich : f = (fun n => (μ n : ℂ)) ∨ g = (fun n => (μ n : ℂ))) :
      (l / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * (log X) ^ (-c) := by
    have hrate : (1 / X) * ‖elliottProgressionSum f g X h l b‖ ≤ C * (log X) ^ (σ * -lam) := by
      have hdcy := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hlogp _) hLmu (neg_nonpos.mpr hlam.le)
      rw [← rpow_mul hlogp.le] at hdcy
      rcases hwhich with rfl | rfl
      · exact (rateL X hX3 _ _ hf hg h l b hh hhL hl).trans (mul_le_mul_of_nonneg_left hdcy hC.le)
      · exact (rateR X hX3 _ _ hf hg h l b hh hhL hl).trans (mul_le_mul_of_nonneg_left hdcy hC.le)
    calc (l / X) * ‖elliottProgressionSum f g X h l b‖
        = (l : ℝ) * ((1 / X) * ‖elliottProgressionSum f g X h l b‖) := by ring
      _ ≤ (log X) ^ (c₀ / 2) * (C * (log X) ^ (σ * -lam)) := mul_le_mul hlb_s hrate (by positivity) (by positivity)
      _ = C * (log X) ^ (c₀ / 2 + σ * -lam) := by rw [mul_left_comm, ← rpow_add hlogp]
      _ ≤ C * (log X) ^ (-c) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hlog1 (by
          dsimp [c, c₀]; nlinarith [hlam, hσ])) hC.le
  have hcl_corr {H : ℝ} (hHlo : X * (log X) ^ (-c₀ / 2) ≤ H) (hHhi : H ≤ X)
      (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
      (hwhich : f = (fun n => (μ n : ℂ)) ∨ g = (fun n => (μ n : ℂ))) :
      (l / H) * ‖elliottClosedIntervalSum f g X H h l b‖ ≤ (3 * C + 1) * (log X) ^ (-c) := by
    have hstep : (l / H) * ‖elliottClosedIntervalSum f g X H h l b‖ ≤ (3 * C + 1) * (log X) ^ (-c₀ / 2) := by
      rcases hwhich with rfl | rfl
      · exact ((hdecL δ hδ).2 X hX3 _ _ hf hg hdist_mu h l b hh hhb_s hl hlb_c0).2 H hHlo hHhi
      · exact ((hdecR δ hδ).2 X hX3 _ _ hf hg hdist_mu h l b hh hhb_s hl hlb_c0).2 H hHlo hHhi
    exact hstep.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hlog1 (by dsimp [c]; linarith only [hc₀])) (by positivity))
  exact mobius_branches hX hC hc₀ rfl hc_le1 hε₁ hε₂ hh hl hD1 hsqrtX hXbig hh_le_X hlb_c hDhi hD_err hpref_corr hcl_corr

/-- **All-Scales Möbius Sign Patterns Theorem (Prefix & Near-Full Closed Intervals, Moving Shifts & APs).**
For all 4 sign patterns `(ε₁, ε₂) ∈ {-1, 1}²`, uniformly over moving shifts `1 ≤ h ≤ (log X)^{θ_h}`
and moving APs `n ≡ b (mod l)` (`1 ≤ l ≤ (log X)^{θ_l}`), both on `[1, X]` and on every closed
interval `[X, X + H]` with `X (log X)^{-c₀} ≤ H ≤ X`, the pattern density is
`sqfPairDensity h l b / 4 + O((log X)^{-c})`, where `sqfPairDensity h 1 0 ≥ 1 / 100 > 0`
uniformly for all `h ≥ 1`. -/
theorem all_scales_mobius_sign_patterns (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) :
    (∀ {h : ℕ}, 1 ≤ h → (1 : ℝ) / 100 ≤ sqfPairDensity h 1 0) ∧
    ∃ θh > (0 : ℝ), ∃ θl > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ X : ℝ in atTop,
      ∀ (ε₁ ε₂ : ℤ), (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ (log X) ^ θh →
        1 ≤ l → (l : ℝ) ≤ (log X) ^ θl →
        |(l / X) * (mobiusPatternPrefixCount ε₁ ε₂ X h l b : ℝ) - sqfPairDensity h l b / 4| ≤
          B * (log X) ^ (-c) ∧
        ∀ H : ℝ, X * (log X) ^ (-c₀) ≤ H → H ≤ X →
          |(l / H) * (mobiusPatternClosedCount ε₁ ε₂ X H h l b : ℝ) - sqfPairDensity h l b / 4| ≤
            B * (log X) ^ (-c) := by
  refine ⟨fun hh => sqfPairDensity_pos_unrestricted hh, ?_⟩
  have hM := proved_mertens_input
  have hP := classical_pnt_prime_sum_of_mod_five hθ
  obtain ⟨A, hA, lam, hlam, C, hC, hsm, rateL, rateR⟩ := stage2_unnormalized_rate_symmetric hθ hMRT h007
  have hdecL := closed_interval_decay_of_rate hA hlam hsm hC.le rateL
  have hdecR := closed_interval_decay_of_rate_right hA hlam hsm hC.le rateR
  let σ : ℝ := min (1 / A) ((1 / 128 : ℝ) / 40)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := lam * σ / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let c : ℝ := c₀ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min (σ / 100) (c / 4), lt_min (by positivity) (by positivity),
    min (c₀ / 2) (c / 4), lt_min (by positivity) (by positivity),
    c₀ / 2, by positivity, c, hc, 3 * C + 40, by positivity, ?_⟩
  have hut := tendsto_log_atTop.comp tendsto_log_atTop
  have hsqrt_log : Tendsto (fun X : ℝ => sqrt X / (log X) ^ 4) atTop atTop := by
    have h1 : Tendsto (fun u : ℝ => exp (u / 2) / u ^ 4) atTop atTop := by
      have ht := tendsto_exp_mul_div_rpow_atTop (4 : ℝ) (1 / 2) (by norm_num)
      refine ht.congr fun u => ?_; rw [rpow_ofNat]; ring_nf
    refine (h1.comp tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    dsimp [Function.comp_def]
    rw [show sqrt X = exp (log X / 2) by rw [sqrt_eq_rpow, rpow_def_of_pos hX0]; ring_nf]
  filter_upwards [elliottIntervalDistanceLower_of_phase hM hV hP,
    elliott_high_frequency_distance hM hV hP,
    eventually_ge_atTop (16 : ℝ),
    hut.eventually_ge_atTop (16 : ℝ),
    hsqrt_log.eventually_ge_atTop (10 : ℝ)]
    with X hdistInt hdistPref hX hu hsqX ε₁ ε₂ hε₁ hε₂ h l b hh hhb hl hlb
  have hres := mobius_at_scale (b := b) hA hlam hC hsm rateL rateR hdecL hdecR hX hu hsqX hdistInt hdistPref hε₁ hε₂ hh hhb hl hlb
  exact ⟨hres.1, fun H hHlo hHhi => hres.2 H (by rwa [← neg_div] at hHlo) hHhi⟩

end
end AllScalesEPSElliott
