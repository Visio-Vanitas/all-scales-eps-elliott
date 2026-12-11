import AllScalesEPSElliott.Community.AntBridge.ColemanVK_ZeroFree
import AnalyticNumberTheory.DirichletSeries.HalfIntegerPerron
import AnalyticNumberTheory.DirichletSeries.PerronRectangle
import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions
import AllScalesEPSElliott.LiteratureInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Large-Height Twisted Chebyshev Bound via Vinogradov–Korobov Contour Shift

Uses `LFunction_vk_logDeriv_bound`, `perron_halfInteger_log_error_le`, and
`norm_dirichletContourIntegral_le_of_rectangle` to prove:

For every fixed `c₀ > 0`, eventually in `X`, for all `1 ≤ q ≤ (log (2 * X^2))^(1/125)`,
all `χ : DirichletCharacter ℂ q`, all `exp (c₀ * (log X)^(3/8)) ≤ |t| ≤ X^2`, and all
`exp ((log X)^(3/4)) ≤ u ≤ X`:
`‖∑_{1 ≤ n ≤ u} χ(n) Λ(n) n^{i t}‖ ≤ u / (log u)^2`.
-/

namespace AllScalesEPSElliott.AntBridge

open Complex Real Filter Finset Set
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.PrimeDistribution
open AnalyticNumberTheory.DirichletLFunctions

noncomputable section

/-- Twisted Chebyshev function `∑_{1 ≤ n ≤ u} χ(n) Λ(n) exp(i t log n)`. -/
def psiCharTwisted (u : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod q) * (Λ n : ℂ) * archPhase t n

private lemma norm_archPhase (t : ℝ) (n : ℕ) : ‖archPhase t n‖ = 1 := by
  unfold archPhase
  exact Complex.norm_exp_ofReal_mul_I (t * Real.log (n : ℝ))

private lemma cpow_ofReal_mul_I_eq_archPhase (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ) ^ ((t : ℂ) * I) = archPhase t n := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_nn]
  unfold archPhase
  congr 1
  push_cast
  ring

private lemma LSeries_term_twisted_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) s n =
      LSeries.term (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ)) (s - (t : ℂ) * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_sub _ _ hnc, cpow_ofReal_mul_I_eq_archPhase t hn, div_div_eq_mul_div]

private lemma LSeries_twisted_eq_neg_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) s =
      -deriv (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) /
        DirichletCharacter.LFunction χ (s - (t : ℂ) * I) := by
  have hs' : 1 < (s - (t : ℂ) * I).re := by simpa using hs
  have hcongr : LSeries (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) s =
      LSeries (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ)) (s - (t : ℂ) * I) :=
    tsum_congr fun n => LSeries_term_twisted_eq χ t s n
  rw [hcongr]
  exact LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs'

private lemma norm_LSeries_term_twisted_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (c : ℝ)
    (n : ℕ) :
    ‖LSeries.term (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) (c : ℂ) n‖ =
      ‖LSeries.term (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ)) (c : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul,
      norm_archPhase, mul_one]

private lemma LSeriesSummable_twisted {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {c : ℝ} (hc : 1 < c) :
    LSeriesSummable (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) (c : ℂ) :=
  (LSeriesSummable_twist_vonMangoldt χ hc).norm.of_norm_bounded fun n =>
    (norm_LSeries_term_twisted_eq χ t c n).le

private lemma tsum_norm_LSeries_term_twisted_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => χ (k : ZMod q) * (Λ k : ℂ) * archPhase t k) (c : ℂ) n‖ ≤
      4 / (c - 1) ^ 2 := by
  simp_rw [norm_LSeries_term_twisted_eq]
  exact tsum_norm_LSeries_term_twist_le χ hc

private lemma differentiableOn_neg_logDeriv_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {S : Set ℂ}
    (hne1 : ∀ s ∈ S, s - (t : ℂ) * I ≠ 1)
    (hne0 : ∀ s ∈ S, DirichletCharacter.LFunction χ (s - (t : ℂ) * I) ≠ 0) :
    DifferentiableOn ℂ
      (fun s : ℂ => -deriv (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) /
        DirichletCharacter.LFunction χ (s - (t : ℂ) * I)) S := by
  have hdiffL : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | z ≠ 1} :=
    fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | z ≠ 1} :=
    hdiffL.analyticOnNhd isOpen_ne
  intro s hs
  have hshift : HasDerivAt (fun z : ℂ => z - (t : ℂ) * I) 1 s :=
    (hasDerivAt_id s).sub_const _
  have hL_at : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) :=
    hanL _ (hne1 s hs)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ => -deriv (DirichletCharacter.LFunction χ) (z - (t : ℂ) * I)) s :=
    (hL_at.deriv.differentiableAt.comp s hshift.differentiableAt).neg
  have hden : DifferentiableAt ℂ
      (fun z : ℂ => DirichletCharacter.LFunction χ (z - (t : ℂ) * I)) s :=
    hL_at.differentiableAt.comp s hshift.differentiableAt
  exact (hnum.div hden (hne0 s hs)).differentiableWithinAt

private lemma eventually_pow_le_exp_rpow {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L ^ k ≤ Real.exp (a * L ^ b) := by
  have ho := (isLittleO_rpow_exp_pos_mul_atTop ((k : ℝ) / b) ha).bound (by norm_num : (0 : ℝ) < 1)
  have ht : Tendsto (fun L : ℝ => L ^ b) atTop atTop := tendsto_rpow_atTop hb
  filter_upwards [ht.eventually ho, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have hLb : 0 < L ^ b := Real.rpow_pos_of_pos hL0 b
  have h1 : (L ^ b) ^ ((k : ℝ) / b) ≤ Real.exp (a * L ^ b) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLb.le _),
      abs_of_pos (Real.exp_pos _), one_mul] using hL
  have hpow : (L ^ b) ^ ((k : ℝ) / b) = L ^ k := by
    rw [← Real.rpow_mul hL0.le, mul_div_cancel₀ _ hb.ne', Real.rpow_natCast]
  rwa [hpow] at h1

private lemma eventually_const_mul_pow_le_exp_rpow {C a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, C * L ^ k ≤ Real.exp (a * L ^ b) := by
  filter_upwards [eventually_pow_le_exp_rpow (k := k + 1) ha hb,
    eventually_ge_atTop (max 1 C)] with L hL hLC
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLC
  have hC : C ≤ L := (le_max_right _ _).trans hLC
  calc C * L ^ k ≤ L * L ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) k)
    _ = L ^ (k + 1) := by rw [pow_succ']
    _ ≤ Real.exp (a * L ^ b) := hL

/-- Pure algebraic assembly of the 4 shifted-Perron error terms into `u / (log u)^2`. -/
private lemma twisted_perron_four_terms_le
    {K₁ c₁ α C₁ C₂ C₃ C₄ L DX u x T c_line σ₀ B_bound : ℝ}
    (hK₁ : 0 < K₁) (hc₁ : 0 < c₁) (hL0 : 0 < L)
    (hDX_pos : 0 < DX) (hDX_le : DX ≤ (3 * L) ^ (17 / 24 : ℝ))
    (hu0 : 0 < u) (hx0 : 0 < x) (hx_hi : x ≤ 2 * u)
    (hlogu_pos : 0 < Real.log u) (hlogu_le : Real.log u ≤ L)
    (hlogx_lo : (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) ≤ Real.log x)
    (hlogx_pos : 0 < Real.log x) (hlogx_le : Real.log x ≤ 2 * L)
    (hlog2x_le : Real.log (2 * x) ≤ 2 * L) (hlog2x_nn : 0 ≤ Real.log (2 * x))
    (hT_eq : T = L ^ (6 : ℕ)) (hT0 : 0 < T)
    (hc_eq : c_line = 1 + 1 / Real.log x) (hc2 : c_line ≤ 2)
    (hσ0_eq : σ₀ = 1 - c₁ / DX) (hσ0_ge : 1 / 2 ≤ σ₀) (hσ0_pos : 0 < σ₀)
    (hB_le : B_bound ≤ 9 * K₁ * L ^ 2) (hB0 : 0 ≤ B_bound)
    (hα_eq : α = c₁ / (2 * (3 : ℝ) ^ (17 / 24 : ℝ)))
    (hC1_eq : C₁ = 16 * (Real.sqrt 2 / Real.pi) * (9 * K₁))
    (hC2_eq : C₂ = 16 * (18 * K₁ * Real.exp 1 / Real.pi))
    (hC3_eq : C₃ = 16 * (16 * Real.exp 1 / (Real.pi * Real.log 2)))
    (hC4_eq : C₄ = 16 * (256 / Real.pi))
    (hlog_1T : 1 + 2 * L ^ (6 : ℕ) ≤ Real.exp L)
    (hC1_exp : C₁ * L ^ (5 : ℕ) ≤ Real.exp (α * L ^ (1 / 24 : ℝ)))
    (hC2_le : C₂ ≤ L ^ 2) (hC3_le : C₃ ≤ L ^ 2) (hC4_le : C₄ ≤ L ^ 2) :
    ((Real.sqrt 2 / Real.pi) * B_bound * x ^ σ₀ * Real.log (1 + T / σ₀) +
      ((c_line - σ₀) / (Real.pi * T)) * B_bound * x ^ c_line) +
    ((4 / (Real.pi * Real.log 2)) * (x ^ c_line / (T * (c_line - 1) ^ 2)) +
      (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T)) ≤
    u / (Real.log u) ^ 2 := by
  have hxc : x ^ c_line = Real.exp 1 * x := by
    rw [hc_eq, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0,
      mul_div_cancel₀ 1 hlogx_pos.ne']
    ring
  have hxσ : x ^ σ₀ ≤ x * Real.exp (-α * L ^ (1 / 24 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    have heq : Real.log x * σ₀ = Real.log x - (c₁ / DX) * Real.log x := by rw [hσ0_eq]; ring
    rw [heq, Real.exp_sub, Real.exp_log hx0, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx0.le
    have hlow : α * L ^ (1 / 24 : ℝ) ≤ (c₁ / DX) * Real.log x := by
      have hdiv : c₁ / (3 * L) ^ (17 / 24 : ℝ) ≤ c₁ / DX :=
        div_le_div_of_nonneg_left hc₁.le hDX_pos hDX_le
      have hmul : (c₁ / (3 * L) ^ (17 / 24 : ℝ)) * ((1 / 2 : ℝ) * L ^ (3 / 4 : ℝ)) ≤
          (c₁ / DX) * Real.log x :=
        mul_le_mul hdiv hlogx_lo (by positivity) (by positivity)
      refine le_trans (le_of_eq ?_) hmul
      rw [Real.mul_rpow (by norm_num) hL0.le]
      have hpow_eq : L ^ (3 / 4 : ℝ) / L ^ (17 / 24 : ℝ) = L ^ (1 / 24 : ℝ) := by
        rw [← Real.rpow_sub hL0]; norm_num
      rw [hα_eq]
      calc c₁ / (2 * (3 : ℝ) ^ (17 / 24 : ℝ)) * L ^ (1 / 24 : ℝ)
          = c₁ / (2 * (3 : ℝ) ^ (17 / 24 : ℝ)) * (L ^ (3 / 4 : ℝ) / L ^ (17 / 24 : ℝ)) := by
              rw [hpow_eq]
        _ = (c₁ / ((3 : ℝ) ^ (17 / 24 : ℝ) * L ^ (17 / 24 : ℝ))) * ((1 / 2 : ℝ) * L ^ (3 / 4 : ℝ)) := by
              ring
    linarith
  have hlogT_le : Real.log (1 + T / σ₀) ≤ L := by
    have hdiv : T / σ₀ ≤ 2 * T := by
      rw [div_le_iff₀ hσ0_pos]
      nlinarith only [hσ0_ge, hT0]
    exact (Real.log_le_log (by positivity)
      (by rw [hT_eq] at hdiv ⊢; linarith : 1 + T / σ₀ ≤ Real.exp L)).trans_eq (Real.log_exp L)
  have ht1 : (Real.sqrt 2 / Real.pi) * B_bound * x ^ σ₀ * Real.log (1 + T / σ₀) ≤
      (1 / 16 : ℝ) * x / L ^ 2 := by
    have h1 : (Real.sqrt 2 / Real.pi) * B_bound * x ^ σ₀ * Real.log (1 + T / σ₀) ≤
        (Real.sqrt 2 / Real.pi) * (9 * K₁ * L ^ 2) * (x * Real.exp (-α * L ^ (1 / 24 : ℝ))) * L := by
      have hlogT_nn : 0 ≤ Real.log (1 + T / σ₀) :=
        Real.log_nonneg (by linarith [div_pos hT0 hσ0_pos])
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by positivity)) hxσ (by positivity) (by positivity))
        hlogT_le hlogT_nn (by positivity)
    refine h1.trans ?_
    have hexp_inv : C₁ * L ^ (5 : ℕ) * Real.exp (-α * L ^ (1 / 24 : ℝ)) ≤ 1 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hC1_exp
    rw [le_div_iff₀ (sq_pos_of_pos hL0)]
    calc (Real.sqrt 2 / Real.pi) * (9 * K₁ * L ^ 2) *
          (x * Real.exp (-α * L ^ (1 / 24 : ℝ))) * L * L ^ 2
        = ((1 / 16 : ℝ) * x) * (C₁ * L ^ (5 : ℕ) * Real.exp (-α * L ^ (1 / 24 : ℝ))) := by
            rw [hC1_eq]; ring
      _ ≤ ((1 / 16 : ℝ) * x) * 1 := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (1 / 16 : ℝ) * x := mul_one _
  have ht2 : ((c_line - σ₀) / (Real.pi * T)) * B_bound * x ^ c_line ≤
      (1 / 16 : ℝ) * x / L ^ 2 := by
    have hdiff : c_line - σ₀ ≤ 2 := by linarith
    rw [hxc]
    calc ((c_line - σ₀) / (Real.pi * T)) * B_bound * (Real.exp 1 * x)
        ≤ (2 / (Real.pi * T)) * (9 * K₁ * L ^ 2) * (Real.exp 1 * x) := by gcongr
      _ = (1 / 16 : ℝ) * x * (C₂ / L ^ 2) / L ^ 2 := by
            rw [hC2_eq, hT_eq]; field_simp [Real.pi_pos.ne', hL0.ne']; ring
      _ ≤ (1 / 16 : ℝ) * x * 1 / L ^ 2 := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hL0)).mpr hC2_le
      _ = (1 / 16 : ℝ) * x / L ^ 2 := by ring
  have ht3 : (4 / (Real.pi * Real.log 2)) * (x ^ c_line / (T * (c_line - 1) ^ 2)) ≤
      (1 / 16 : ℝ) * x / L ^ 2 := by
    have hlogx_sq : (Real.log x) ^ 2 ≤ 4 * L ^ 2 := by
      calc (Real.log x) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlogx_pos.le hlogx_le 2
        _ = 4 * L ^ 2 := by ring
    have heq : x ^ c_line / (T * (c_line - 1) ^ 2) = Real.exp 1 * x * (Real.log x) ^ 2 / T := by
      rw [hxc, hc_eq, add_sub_cancel_left]
      field_simp [hT0.ne', hlogx_pos.ne']
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [heq]
    calc (4 / (Real.pi * Real.log 2)) * (Real.exp 1 * x * (Real.log x) ^ 2 / T)
        ≤ (4 / (Real.pi * Real.log 2)) * (Real.exp 1 * x * (4 * L ^ 2) / T) := by gcongr
      _ = (1 / 16 : ℝ) * x * (C₃ / L ^ 2) / L ^ 2 := by
            rw [hC3_eq, hT_eq]; field_simp [Real.pi_pos.ne', hlog2_pos.ne', hL0.ne']; ring
      _ ≤ (1 / 16 : ℝ) * x * 1 / L ^ 2 := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hL0)).mpr hC3_le
      _ = (1 / 16 : ℝ) * x / L ^ 2 := by ring
  have ht4 : (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T) ≤
      (1 / 16 : ℝ) * x / L ^ 2 := by
    have hsq : (Real.log (2 * x)) ^ 2 ≤ 4 * L ^ 2 := by
      calc (Real.log (2 * x)) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlog2x_nn hlog2x_le 2
        _ = 4 * L ^ 2 := by ring
    calc (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T)
        ≤ (64 / Real.pi) * (x * (4 * L ^ 2) / T) := by gcongr
      _ = (1 / 16 : ℝ) * x * (C₄ / L ^ 2) / L ^ 2 := by
            rw [hC4_eq, hT_eq]; field_simp [Real.pi_pos.ne', hL0.ne']; ring
      _ ≤ (1 / 16 : ℝ) * x * 1 / L ^ 2 := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hL0)).mpr hC4_le
      _ = (1 / 16 : ℝ) * x / L ^ 2 := by ring
  have hsum4 : ((Real.sqrt 2 / Real.pi) * B_bound * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c_line - σ₀) / (Real.pi * T)) * B_bound * x ^ c_line) +
      ((4 / (Real.pi * Real.log 2)) * (x ^ c_line / (T * (c_line - 1) ^ 2)) +
        (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T)) ≤ (1 / 4 : ℝ) * x / L ^ 2 := by
    calc _ ≤ ((1 / 16 : ℝ) * x / L ^ 2 + (1 / 16 : ℝ) * x / L ^ 2) +
            ((1 / 16 : ℝ) * x / L ^ 2 + (1 / 16 : ℝ) * x / L ^ 2) :=
          add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ = (1 / 4 : ℝ) * x / L ^ 2 := by ring
  calc _ ≤ (1 / 4 : ℝ) * x / L ^ 2 := hsum4
    _ ≤ (1 / 4 : ℝ) * (2 * u) / L ^ 2 := by gcongr
    _ ≤ u / L ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
    _ ≤ u / (Real.log u) ^ 2 :=
        div_le_div_of_nonneg_left hu0.le (sq_pos_of_pos hlogu_pos)
          (pow_le_pow_left₀ hlogu_pos.le hlogu_le 2)

/-- Half-integer Perron contour shift for `psiCharTwisted` across a zero-free rectangle. -/
private lemma norm_psiCharTwisted_halfInteger_of_rect {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {N : ℕ} (hN2 : 2 ≤ N)
    {σ₀ c_line T B_bound : ℝ}
    (hσ0_pos : 0 < σ₀) (hσ0_le_c : σ₀ ≤ c_line) (hc1 : 1 < c_line) (hc2 : c_line ≤ 2)
    (hT2 : 2 ≤ T) (hB0 : 0 ≤ B_bound)
    (hrect : ∀ s ∈ Set.Icc σ₀ c_line ×ℂ Set.Icc (-T) T,
      s - (t : ℂ) * I ≠ 1 ∧
      DirichletCharacter.LFunction χ (s - (t : ℂ) * I) ≠ 0 ∧
      ‖-deriv (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) /
        DirichletCharacter.LFunction χ (s - (t : ℂ) * I)‖ ≤ B_bound) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖psiCharTwisted x χ t‖ ≤
      ((Real.sqrt 2 / Real.pi) * B_bound * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c_line - σ₀) / (Real.pi * T)) * B_bound * x ^ c_line) +
      ((4 / (Real.pi * Real.log 2)) * (x ^ c_line / (T * (c_line - 1) ^ 2)) +
        (64 / Real.pi) * (x * (Real.log (2 * x)) ^ 2 / T)) := by
  intro x
  have hT0 : 0 < T := by linarith
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN2]
  let a : ℕ → ℂ := fun n => χ (n : ZMod q) * (Λ n : ℂ) * archPhase t n
  let F : ℂ → ℂ := fun s =>
    -deriv (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) /
      DirichletCharacter.LFunction χ (s - (t : ℂ) * I)
  have hshift := norm_dirichletContourIntegral_le_of_rectangle (a := a) (F := F)
    hx1 hσ0_pos hσ0_le_c hT0 hB0 hB0
    (differentiableOn_neg_logDeriv_shift χ t
      (fun s hs => (hrect s hs).1) (fun s hs => (hrect s hs).2.1))
    (fun τ => LSeries_twisted_eq_neg_logDeriv χ t (by simpa using hc1))
    (fun τ hτ => (hrect _ ⟨by simp [hσ0_le_c], by simpa using hτ⟩).2.2)
    (fun v hv => (hrect _ ⟨by simpa using hv, by simp; linarith only [hT0]⟩).2.2)
    (fun v hv => (hrect _ ⟨by simpa using hv, by simp; linarith only [hT0]⟩).2.2)
  have hperr := perron_halfInteger_log_error_le (a := a) hN2 hc1 hc2 hT2
    (LSeriesSummable_twisted χ t hc1) (tsum_norm_LSeries_term_twisted_le χ t hc1)
    (fun n hn => by
      have hn' := Finset.mem_Icc.mp hn
      dsimp only [a]
      rw [norm_mul, norm_mul, norm_archPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one (n : ZMod q))).trans ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn'.1
      have hn_le : (n : ℝ) ≤ 2 * ((N : ℝ) + 1 / 2) := by
        have h2N : ((2 * N + 1 : ℕ) : ℝ) = 2 * ((N : ℝ) + 1 / 2) := by push_cast; ring
        rw [← h2N]; exact_mod_cast hn'.2
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le))
  dsimp only at hperr
  have htri : ‖psiCharTwisted x χ t‖ ≤
      ‖dirichletContourIntegral a x c_line T‖ +
        ‖dirichletContourIntegral a x c_line T - psiCharTwisted x χ t‖ := by
    have h := norm_sub_le (dirichletContourIntegral a x c_line T)
      (dirichletContourIntegral a x c_line T - psiCharTwisted x χ t)
    rwa [sub_sub_cancel] at h
  refine htri.trans (add_le_add hshift ?_)
  simpa only [psiCharTwisted, a] using hperr

/-- Rectangle nonvanishing and log-derivative bound for `s ↦ L(s - i t, χ)` at large `|t|`. -/
private lemma vk_rect_bounds_for_large_t {c₀ c₁ K₁ T₁ L X T c_line σ₀ B_bound : ℝ}
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {t : ℝ}
    (hc₁ : 0 < c₁) (hK₁ : 0 < K₁) (hT₁_e2 : Real.exp (Real.exp 2) ≤ T₁)
    (hlog2X2_le : Real.log (2 * X ^ 2) ≤ 3 * L)
    (hlog2X2_ge1 : 1 ≤ Real.log (2 * X ^ 2))
    (hT_small : 2 * T ≤ Real.exp (c₀ * L ^ (3 / 8 : ℝ))) (hT0 : 0 < T)
    (hT1_small : 2 * T₁ ≤ Real.exp (c₀ * L ^ (3 / 8 : ℝ)))
    (hq_le_c0 : 2 * (3 * L) ^ (1 / 125 : ℝ) + Real.log 2 ≤ c₀ * L ^ (3 / 8 : ℝ))
    (hq_bd : (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ))
    (ht_lo : Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ≤ |t|) (ht_hi : |t| ≤ X ^ 2)
    (hc2 : c_line ≤ 2) (hσ0_eq : σ₀ = 1 - c₁ / vkDenom (2 * X ^ 2))
    (hB_eq : B_bound = K₁ * (Real.log (2 * X ^ 2)) ^ 2)
    (hvk : ∀ {w : ℂ}, T₁ ≤ |w.im| → (q : ℝ) ≤ Real.log |w.im| / 2 →
      1 - c₁ / vkDenom |w.im| ≤ w.re → w.re ≤ 2 →
      DirichletCharacter.LFunction χ w ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤ K₁ * (Real.log |w.im|) ^ 2) :
    ∀ s ∈ Set.Icc σ₀ c_line ×ℂ Set.Icc (-T) T,
      s - (t : ℂ) * I ≠ 1 ∧
      DirichletCharacter.LFunction χ (s - (t : ℂ) * I) ≠ 0 ∧
      ‖-deriv (DirichletCharacter.LFunction χ) (s - (t : ℂ) * I) /
        DirichletCharacter.LFunction χ (s - (t : ℂ) * I)‖ ≤ B_bound := by
  intro s hs
  set w : ℂ := s - (t : ℂ) * I
  have hw_re_lo : σ₀ ≤ w.re := by simpa [w] using hs.1.1
  have hw_re_hi : w.re ≤ 2 := by
    have : s.re ≤ c_line := hs.1.2
    simpa [w] using this.trans hc2
  have hs_im : |s.im| ≤ T := abs_le.mpr hs.2
  have hw_im_lo : |t| / 2 ≤ |w.im| := by
    have hsub : w.im = s.im - t := by simp [w]
    have hab := abs_sub_abs_le_abs_sub t s.im
    rw [hsub, abs_sub_comm s.im t]
    linarith
  have hw_im_hi : |w.im| ≤ 2 * X ^ 2 := by
    have hsub : w.im = s.im - t := by simp [w]
    have htri : |s.im - t| ≤ |s.im| + |t| := abs_sub s.im t
    rw [hsub]
    linarith
  have hw_T1 : T₁ ≤ |w.im| := by linarith
  have hw_ne1 : w ≠ 1 := by
    intro h1
    rw [h1, Complex.one_im, abs_zero] at hw_T1
    linarith [Real.exp_pos (Real.exp 2)]
  have hlog_w_lo : (c₀ * L ^ (3 / 8 : ℝ) - Real.log 2) ≤ Real.log |w.im| := by
    have h1 : Real.log (Real.exp (c₀ * L ^ (3 / 8 : ℝ)) / 2) ≤ Real.log |w.im| :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    exact h1
  have hq_w : (q : ℝ) ≤ Real.log |w.im| / 2 := by
    have hq3 : (q : ℝ) ≤ (3 * L) ^ (1 / 125 : ℝ) :=
      hq_bd.trans (Real.rpow_le_rpow (by linarith) hlog2X2_le (by norm_num))
    linarith
  have hDw_le : vkDenom |w.im| ≤ vkDenom (2 * X ^ 2) := by
    refine vkDenom_mono ?_ hw_im_hi
    exact ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans
      hT₁_e2).trans hw_T1
  have hDw_pos : 0 < vkDenom |w.im| := by
    have h1 : Real.exp (Real.exp 2) ≤ |w.im| := hT₁_e2.trans hw_T1
    have h2 : Real.exp 2 ≤ Real.log |w.im| :=
      (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (Real.exp 2)])).mpr h1
    have h3 : 2 ≤ Real.log (Real.log |w.im|) :=
      (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 2])).mpr h2
    dsimp only [vkDenom]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 2]) _)
      (Real.rpow_pos_of_pos (by linarith) _)
  have hw_strip : 1 - c₁ / vkDenom |w.im| ≤ w.re := by
    have h1 : c₁ / vkDenom (2 * X ^ 2) ≤ c₁ / vkDenom |w.im| :=
      div_le_div_of_nonneg_left hc₁.le hDw_pos hDw_le
    rw [hσ0_eq] at hw_re_lo
    linarith
  obtain ⟨hne0, hld⟩ := hvk hw_T1 hq_w hw_strip hw_re_hi
  refine ⟨hw_ne1, hne0, ?_⟩
  have hF_norm : ‖-deriv (DirichletCharacter.LFunction χ) w /
      DirichletCharacter.LFunction χ w‖ = ‖logDeriv (DirichletCharacter.LFunction χ) w‖ := by
    rw [logDeriv_apply, show -deriv (DirichletCharacter.LFunction χ) w /
      DirichletCharacter.LFunction χ w =
      -(deriv (DirichletCharacter.LFunction χ) w /
        DirichletCharacter.LFunction χ w) by ring, norm_neg]
  rw [hF_norm, hB_eq]
  refine hld.trans ?_
  have hlog_le : Real.log |w.im| ≤ Real.log (2 * X ^ 2) :=
    Real.log_le_log (by linarith [Real.exp_pos (Real.exp 2)]) hw_im_hi
  have hlog_nn : 0 ≤ Real.log |w.im| :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) hK₁.le

/-- Large-height twisted Chebyshev bound: for any fixed `c₀ > 0`, eventually in `X`,
all moduli `1 ≤ q ≤ (log (2 * X^2))^(1/125)`, all characters `χ mod q`, all frequencies
`exp (c₀ * (log X)^(3/8)) ≤ |t| ≤ X^2`, and all cutoffs `exp ((log X)^(3/4)) ≤ u ≤ X`
satisfy `‖psiCharTwisted u χ t‖ ≤ u / (log u)^2`. -/
theorem norm_psiCharTwisted_large_t {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        Real.exp (c₀ * (Real.log X) ^ (3 / 8 : ℝ)) ≤ |t| → |t| ≤ X ^ 2 →
        ∀ u : ℝ, Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ u → u ≤ X →
          ‖psiCharTwisted u χ t‖ ≤ u / (Real.log u) ^ 2 := by
  obtain ⟨c₁, hc₁, hc₁_le, K₁, hK₁, T₁, hT₁_e2, hvk⟩ := LFunction_vk_logDeriv_bound
  let α : ℝ := c₁ / (2 * (3 : ℝ) ^ (17 / 24 : ℝ))
  have hα : 0 < α := by dsimp [α]; positivity
  let C₁ : ℝ := 16 * (Real.sqrt 2 / Real.pi) * (9 * K₁)
  let C₂ : ℝ := 16 * (18 * K₁ * Real.exp 1 / Real.pi)
  let C₃ : ℝ := 16 * (16 * Real.exp 1 / (Real.pi * Real.log 2))
  let C₄ : ℝ := 16 * (256 / Real.pi)
  have hlog_vk : ∀ᶠ L : ℝ in atTop,
      (Real.log (3 * L)) ^ (1 / 3 : ℝ) ≤ (3 * L) ^ (1 / 24 : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 24)).bound
      (by norm_num : (0 : ℝ) < 1)
    have h3 : Tendsto (fun L : ℝ => 3 * L) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id
    filter_upwards [h3.eventually ho, eventually_ge_atTop (Real.exp 1)] with L hL hLe
    have h3L : Real.exp 1 ≤ 3 * L := by linarith [Real.exp_pos 1]
    have h3L0 : 0 < 3 * L := (Real.exp_pos 1).trans_le h3L
    have hl1 : 1 ≤ Real.log (3 * L) := (Real.le_log_iff_exp_le h3L0).mpr h3L
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (3 * L)) _),
      abs_of_nonneg (Real.rpow_nonneg h3L0.le _), one_mul] using hL
  have hq_cmp : ∀ᶠ L : ℝ in atTop,
      2 * (3 * L) ^ (1 / 125 : ℝ) + Real.log 2 ≤ c₀ * L ^ (3 / 8 : ℝ) := by
    have ht1 : Tendsto (fun L : ℝ => (c₀ / 2) * L ^ (3 / 8 - 1 / 125 : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by positivity)).mpr
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8 - 1 / 125))
    have ht2 : Tendsto (fun L : ℝ => (c₀ / 2) * L ^ (3 / 8 : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by positivity)).mpr
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8))
    filter_upwards [ht1.eventually_ge_atTop (2 * (3 : ℝ) ^ (1 / 125 : ℝ)),
      ht2.eventually_ge_atTop (Real.log 2), eventually_gt_atTop (0 : ℝ)] with L h1 h2 hL0
    have h3L : 2 * (3 * L) ^ (1 / 125 : ℝ) ≤ (c₀ / 2) * L ^ (3 / 8 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hL0.le]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0.le (1 / 125 : ℝ))
      rw [mul_assoc (c₀ / 2), ← Real.rpow_add hL0, show (3 / 8 - 1 / 125 : ℝ) + 1 / 125 = 3 / 8 by norm_num] at hmul
      linarith
    linarith
  have hL_ev : ∀ᶠ L : ℝ in atTop,
      16 ≤ L ∧
      4 ≤ L ^ (3 / 4 : ℝ) ∧
      2 * L ^ (6 : ℕ) ≤ Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ∧
      2 * T₁ ≤ Real.exp (c₀ * L ^ (3 / 8 : ℝ)) ∧
      2 * (3 * L) ^ (1 / 125 : ℝ) + Real.log 2 ≤ c₀ * L ^ (3 / 8 : ℝ) ∧
      (Real.log (3 * L)) ^ (1 / 3 : ℝ) ≤ (3 * L) ^ (1 / 24 : ℝ) ∧
      1 + 2 * L ^ (6 : ℕ) ≤ Real.exp L ∧
      C₁ * L ^ (5 : ℕ) ≤ Real.exp (α * L ^ (1 / 24 : ℝ)) ∧
      max (max C₂ C₃) C₄ ≤ L ^ (2 : ℕ) := by
    filter_upwards [
      eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop 4,
      eventually_const_mul_pow_le_exp_rpow (C := 2) (k := 6) hc₀ (by norm_num : (0 : ℝ) < 3 / 8),
      (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hc₀).mpr
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)))).eventually_ge_atTop (2 * T₁),
      hq_cmp,
      hlog_vk,
      eventually_const_mul_pow_le_exp_rpow (C := 3) (k := 6) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1),
      eventually_const_mul_pow_le_exp_rpow (C := C₁) (k := 5) hα (by norm_num : (0 : ℝ) < 1 / 24),
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).eventually_ge_atTop (max (max C₂ C₃) C₄)
    ] with L h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
    have hL6 : 1 ≤ L ^ (6 : ℕ) := one_le_pow₀ (by linarith)
    rw [Real.rpow_one, one_mul] at h7
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hL_ev,
    eventually_ge_atTop (max 4 (Real.exp (Real.exp 2)))] with X hL hX_ge
  obtain ⟨hL16, hL34_4, hT_small, hT1_small, hq_le_c0, hlog_vk_L, hlog_1T, hC1_exp, hC234⟩ := hL
  set L : ℝ := Real.log X
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX_ge
  have hXe2 : Real.exp (Real.exp 2) ≤ X := (le_max_right _ _).trans hX_ge
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have h2X2_le_X3 : 2 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX4]
  have hlog2X2_le : Real.log (2 * X ^ 2) ≤ 3 * L := by
    calc Real.log (2 * X ^ 2) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) h2X2_le_X3
      _ = 3 * L := by rw [Real.log_pow]; norm_num; rfl
  have h2X2_ge_e2 : Real.exp (Real.exp 2) ≤ 2 * X ^ 2 := by
    have : X ≤ 2 * X ^ 2 := by nlinarith only [hX4]
    linarith
  have hlog2X2_ge_1 : 1 ≤ Real.log (2 * X ^ 2) := by
    have : Real.exp 1 ≤ 2 * X ^ 2 :=
      (Real.exp_le_exp.mpr (Real.one_le_exp (by norm_num))).trans h2X2_ge_e2
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hDX_le : vkDenom (2 * X ^ 2) ≤ (3 * L) ^ (17 / 24 : ℝ) := by
    dsimp only [vkDenom]
    have h1 : (Real.log (2 * X ^ 2)) ^ (2 / 3 : ℝ) ≤ (3 * L) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlog2X2_le (by norm_num)
    have h2 : (Real.log (Real.log (2 * X ^ 2))) ^ (1 / 3 : ℝ) ≤ (Real.log (3 * L)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg hlog2X2_ge_1)
        (Real.log_le_log (by linarith) hlog2X2_le) (by norm_num)
    calc (Real.log (2 * X ^ 2)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (2 * X ^ 2))) ^ (1 / 3 : ℝ)
        ≤ (3 * L) ^ (2 / 3 : ℝ) * (3 * L) ^ (1 / 24 : ℝ) :=
          mul_le_mul h1 (h2.trans hlog_vk_L)
            (Real.rpow_nonneg (Real.log_nonneg hlog2X2_ge_1) _) (by positivity)
      _ = (3 * L) ^ ((2 / 3 : ℝ) + 1 / 24) := (Real.rpow_add (by linarith) _ _).symm
      _ = (3 * L) ^ (17 / 24 : ℝ) := by norm_num
  have hDX_ge1 : 1 ≤ vkDenom (2 * X ^ 2) := by
    dsimp only [vkDenom]
    have hLe2 : Real.exp 2 ≤ Real.log (2 * X ^ 2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr h2X2_ge_e2
    have hl2 : 2 ≤ Real.log (Real.log (2 * X ^ 2)) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr hLe2
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hlog2X2_ge_1 (by norm_num))
      (Real.one_le_rpow (by linarith) (by norm_num))
  intro q hq hq_bd χ t ht_lo ht_hi u hu_lo hu_hi
  have : NeZero q := ⟨by omega⟩
  have hu_ge4 : Real.exp 4 ≤ u := (Real.exp_le_exp.mpr hL34_4).trans hu_lo
  have hexp4_gt4 : (4 : ℝ) ≤ Real.exp 4 := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact h2.trans (Real.exp_le_exp.mpr (by norm_num))
  have hu4 : 4 ≤ u := hexp4_gt4.trans hu_ge4
  have hu0 : 0 < u := by linarith
  let N : ℕ := ⌊u⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  let x : ℝ := (N : ℝ) + 1 / 2
  have hx_lo : u / 2 ≤ x := by
    have hceil : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
    dsimp only [x]; linarith
  have hx_hi : x ≤ 2 * u := by
    have hfl : (N : ℝ) ≤ u := Nat.floor_le hu0.le
    dsimp only [x]; linarith
  have hx0 : 0 < x := by linarith
  have hfloor_x : ⌊x⌋₊ = N :=
    (Nat.floor_eq_iff hx0.le).mpr ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hpsi_eq : psiCharTwisted u χ t = psiCharTwisted x χ t := by
    simp only [psiCharTwisted, hfloor_x, N]
  rw [hpsi_eq]
  have hlogx_lo : (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) ≤ Real.log x := by
    have h1 : Real.log (u / 2) ≤ Real.log x := Real.log_le_log (by linarith) hx_lo
    have hlu : L ^ (3 / 4 : ℝ) ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_lo
    rw [Real.log_div hu0.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2x_le : Real.log (2 * x) ≤ 2 * L := by
    have h2x : 2 * x ≤ X ^ 2 := by nlinarith only [hx_hi, hu_hi, hX4]
    calc Real.log (2 * x) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h2x
      _ = 2 * L := by rw [Real.log_pow]; norm_num; rfl
  have hlogx_le : Real.log x ≤ 2 * L :=
    (Real.log_le_log hx0 (by linarith : x ≤ 2 * x)).trans hlog2x_le
  let T : ℝ := L ^ (6 : ℕ)
  have hT2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ L := by linarith
    calc (2 : ℝ) ≤ L := this
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hT0 : 0 < T := by linarith
  let c_line : ℝ := 1 + 1 / Real.log x
  have hc1 : 1 < c_line := by dsimp [c_line]; linarith [one_div_pos.mpr hlogx_pos]
  have hc2 : c_line ≤ 2 := by
    dsimp [c_line]
    have : 1 / Real.log x ≤ 1 := div_le_one_of_le₀ (by linarith) hlogx_pos.le
    linarith
  let σ₀ : ℝ := 1 - c₁ / vkDenom (2 * X ^ 2)
  have hσ0_ge : 1 / 2 ≤ σ₀ := by
    have h1 : c₁ / vkDenom (2 * X ^ 2) ≤ 1 / 16 :=
      (div_le_self hc₁.le hDX_ge1).trans hc₁_le
    dsimp only [σ₀]; linarith
  have hσ0_pos : 0 < σ₀ := by linarith
  have hσ0_le_c : σ₀ ≤ c_line := by
    have hσ0_lt1 : σ₀ < 1 := by
      dsimp only [σ₀]; linarith [div_pos hc₁ (by linarith : 0 < vkDenom (2 * X ^ 2))]
    linarith
  let B_bound : ℝ := K₁ * (Real.log (2 * X ^ 2)) ^ 2
  have hB0 : 0 ≤ B_bound := by positivity
  have hrect_vk := vk_rect_bounds_for_large_t (c₀ := c₀) (c₁ := c₁) (K₁ := K₁) (T₁ := T₁)
    (L := L) (X := X) (T := T) (c_line := c_line) (σ₀ := σ₀) (B_bound := B_bound)
    χ hc₁ hK₁ hT₁_e2 hlog2X2_le hlog2X2_ge_1 hT_small hT0 hT1_small hq_le_c0 hq_bd
    ht_lo ht_hi hc2 rfl rfl (fun hw1 hw2 hw3 hw4 => hvk χ hw1 hw2 hw3 hw4)
  have hpsi_bd := norm_psiCharTwisted_halfInteger_of_rect χ t hN2
    hσ0_pos hσ0_le_c hc1 hc2 hT2 hB0 hrect_vk
  dsimp only at hpsi_bd
  have hB_le : B_bound ≤ 9 * K₁ * L ^ 2 := by
    dsimp only [B_bound]
    have hsq : (Real.log (2 * X ^ 2)) ^ 2 ≤ (3 * L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog2X2_le 2
    calc K₁ * (Real.log (2 * X ^ 2)) ^ 2 ≤ K₁ * (3 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hK₁.le
      _ = 9 * K₁ * L ^ 2 := by ring
  exact hpsi_bd.trans (twisted_perron_four_terms_le
    (K₁ := K₁) (c₁ := c₁) (α := α) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (C₄ := C₄)
    (L := L) (DX := vkDenom (2 * X ^ 2)) (u := u) (x := x)
    (T := T) (c_line := c_line) (σ₀ := σ₀) (B_bound := B_bound)
    hK₁ hc₁ hL0
    (by linarith : 0 < vkDenom (2 * X ^ 2)) hDX_le hu0 hx0 hx_hi
    (Real.log_pos (by linarith)) (Real.log_le_log hu0 hu_hi)
    hlogx_lo hlogx_pos hlogx_le hlog2x_le (Real.log_nonneg (by linarith))
    rfl hT0 rfl hc2 rfl hσ0_ge hσ0_pos hB_le hB0 rfl rfl rfl rfl rfl
    hlog_1T hC1_exp
    (((le_max_left _ _).trans (le_max_left _ _)).trans hC234)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hC234)
    ((le_max_right _ _).trans hC234))

end

end AllScalesEPSElliott.AntBridge
