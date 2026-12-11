import AnalyticNumberTheory.DirichletLFunctions.VinogradovStrips
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Conductor-Uniform Vinogradov–Korobov Zero-Free Region and Log-Derivative Bound for `L(s, χ)`

Combines `AnalyticNumberTheory.DirichletLFunctions.LFunction_vinogradov_loglog_strip`,
the 3-4-1 trigonometric inequality (`three_four_one_neg_logDeriv_nonneg`), and Landau's
Borel–Carathéodory lemmas to prove:

1. `LFunction_vk_zeroFree`: for all `q ≥ 1`, all `χ : DirichletCharacter ℂ q` (principal or
   nonprincipal), and all `s : ℂ` with `T₀ ≤ |s.im|`, `(q : ℝ) ≤ Real.log |s.im|`, and
   `1 - c / ((log |s.im|)^(2/3) * (log log |s.im|)^(1/3)) ≤ s.re`, we have `L(s, χ) ≠ 0`.
2. `LFunction_vk_logDeriv_bound`: in a slightly narrower Vinogradov–Korobov region at large
   height with `(q : ℝ) ≤ Real.log |s.im| / 2`, we have `L(s, χ) ≠ 0` and
   `‖logDeriv (LFunction χ) s‖ ≤ K₁ * (Real.log |s.im|)^2`.
-/

namespace AllScalesEPSElliott.AntBridge

open Complex Real Filter Metric Set
open AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable section

/-- Vinogradov–Korobov zero-free denominator `(log u)^(2/3) * (log log u)^(1/3)`. -/
def vkDenom (u : ℝ) : ℝ :=
  (Real.log u) ^ (2 / 3 : ℝ) * (Real.log (Real.log u)) ^ (1 / 3 : ℝ)

lemma tendsto_vkDenom : Tendsto vkDenom atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop).atTop_mul_atTop₀
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

lemma vkDenom_mono {a b : ℝ} (ha : Real.exp (Real.exp 1) ≤ a) (hab : a ≤ b) :
    vkDenom a ≤ vkDenom b := by
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have hlog_ge_e : Real.exp 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have hlog_pos : 0 < Real.log a := (Real.exp_pos 1).trans_le hlog_ge_e
  have hll_ge : 1 ≤ Real.log (Real.log a) := (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge_e
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hll_le : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log hlog_pos hlog_le
  dsimp only [vkDenom]
  exact mul_le_mul
    (Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num))
    (Real.rpow_le_rpow (by linarith) hll_le (by norm_num))
    (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (hlog_pos.le.trans hlog_le) _)

private lemma vk_disk_scale {L l : ℝ} (hL : 0 < L) (hl : 0 < l) :
    (l / L) ^ (2 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) * l ^ (1 / 3 : ℝ)) = l := by
  rw [Real.div_rpow hl.le hL.le, div_mul_eq_mul_div, ← mul_assoc, mul_right_comm,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hL _).ne', ← Real.rpow_add hl]
  norm_num

private lemma vkDenom_le_log {u : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) :
    vkDenom u ≤ Real.log u := by
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hLe : Real.exp 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu
  have hL : 0 < Real.log u := (Real.exp_pos 1).trans_le hLe
  have hl : 0 < Real.log (Real.log u) := Real.log_pos (by linarith [Real.exp_one_gt_d9])
  have hll : Real.log (Real.log u) ≤ Real.log u :=
    (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  dsimp only [vkDenom]
  calc (Real.log u) ^ (2 / 3 : ℝ) * (Real.log (Real.log u)) ^ (1 / 3 : ℝ)
      ≤ (Real.log u) ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hl.le hll (by norm_num))
          (Real.rpow_nonneg hL.le _)
    _ = (Real.log u) ^ ((2 / 3 : ℝ) + 1 / 3) := (Real.rpow_add hL _ _).symm
    _ = Real.log u := by norm_num

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith

/-- Uniform Vinogradov–Korobov growth bound on disks near `Re s = 1` for arbitrary
Dirichlet characters `χ` of modulus `q ≤ log u`. -/
private theorem LFunction_vk_disk_norm_bound :
    ∃ E : ℝ, 0 < E ∧ ∃ U₀ : ℝ, Real.exp (Real.exp 2) ≤ U₀ ∧
      ∀ {u : ℝ}, U₀ ≤ u →
        (Real.log (Real.log u) / Real.log u) ^ (2 / 3 : ℝ) ≤ 1 / 4 ∧
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log u →
        ∀ {y h r : ℝ}, u ≤ |y| → |y| ≤ 2 * u → 0 < h → h ≤ 1 / 4 →
          0 < r → r ≤ (Real.log (Real.log u) / Real.log u) ^ (2 / 3 : ℝ) →
          ∀ w ∈ closedBall (((1 + h : ℝ) : ℂ) + (y : ℂ) * I) r,
            w ≠ 1 ∧ ‖ψ.LFunction w‖ ≤ (Real.log u) ^ (E + 1) := by
  obtain ⟨K, hK, hstrip⟩ := LFunction_vinogradov_loglog_strip
  obtain ⟨D, hD, hbound⟩ := hstrip (R := 4) (by norm_num)
  let E : ℝ := 2 / 3 + K * (4 : ℝ) ^ (3 / 2 : ℝ)
  have hE : 0 < E := by dsimp [E]; positivity
  have hq_small : ∀ᶠ L : ℝ in atTop,
      (Real.log L) ^ (5 / 3 : ℝ) ≤ (1 / 16 : ℝ) * L ^ (2 / 3 : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (5 / 3 : ℝ) (by norm_num : (0 : ℝ) < 2 / 3)).bound
      (by norm_num : (0 : ℝ) < 1 / 16)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 1)] with L hL hLe
    have hL0 : 0 < L := (Real.exp_pos 1).trans_le hLe
    have hlog1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hLe
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log L) _),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using hL
  have hR_small : ∀ᶠ L : ℝ in atTop,
      Real.log L ≤ (1 / 4 : ℝ) ^ (3 / 2 : ℝ) * L := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (3 / 2 : ℝ))
    filter_upwards [ho, eventually_ge_atTop (Real.exp 1)] with L hL hLe
    have hL0 : 0 < L := (Real.exp_pos 1).trans_le hLe
    have hlog1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hLe
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log L),
      abs_of_nonneg hL0.le] using hL
  have hev_u : ∀ᶠ u : ℝ in atTop,
      Real.exp (Real.exp 2) ≤ u ∧ 32 ≤ u ∧
      D * Real.exp 1 * (2 : ℝ) ^ E ≤ Real.log u ∧
      (Real.log (Real.log u)) ^ (5 / 3 : ℝ) ≤ (1 / 16 : ℝ) * (Real.log u) ^ (2 / 3 : ℝ) ∧
      Real.log (Real.log u) ≤ (1 / 4 : ℝ) ^ (3 / 2 : ℝ) * Real.log u := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2)), eventually_ge_atTop (32 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (D * Real.exp 1 * (2 : ℝ) ^ E),
      Real.tendsto_log_atTop.eventually hq_small,
      Real.tendsto_log_atTop.eventually hR_small] with u hu1 hu2 hu3 hu4 hu5
    exact ⟨hu1, hu2, hu3, hu4, hu5⟩
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hev_u
  refine ⟨E, hE, U₀, (hU₀ U₀ le_rfl).1, fun {u} hu => ?_⟩
  obtain ⟨hue2, hu32, hDL, hqL, hRL⟩ := hU₀ u hu
  have hu0 : 0 < u := by linarith
  have hLe2 : Real.exp 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hue2
  have hL4 : 4 ≤ Real.log u := by
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  have hL0 : 0 < Real.log u := by linarith
  have hl2 : 2 ≤ Real.log (Real.log u) := (Real.le_log_iff_exp_le hL0).mpr hLe2
  have hl0 : 0 < Real.log (Real.log u) := by linarith
  have hR_le : (Real.log (Real.log u) / Real.log u) ^ (2 / 3 : ℝ) ≤ 1 / 4 := by
    have hdiv : Real.log (Real.log u) / Real.log u ≤ (1 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
      (div_le_iff₀ hL0).mpr hRL
    refine (Real.rpow_le_rpow (div_nonneg hl0.le hL0.le) hdiv (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  refine ⟨hR_le, ?_⟩
  intro q _ ψ hqL_le y h r hy1 hy2 hh hh4 hr hrR w hw
  have hdist : ‖w - (((1 + h : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ r := by
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hre_dist : |w.re - (1 + h)| ≤ r := by
    have h1 := (Complex.abs_re_le_norm (w - (((1 + h : ℝ) : ℂ) + (y : ℂ) * I))).trans hdist
    simpa using h1
  have him_dist : |w.im - y| ≤ r := by
    have h1 := (Complex.abs_im_le_norm (w - (((1 + h : ℝ) : ℂ) + (y : ℂ) * I))).trans hdist
    simpa using h1
  have hr4 : r ≤ 1 / 4 := hrR.trans hR_le
  have hw_re_ge : 1 - r ≤ w.re := by linarith [(abs_le.mp hre_dist).1]
  have hw_re_pos : 0 < w.re := by linarith
  have hw_im_lo : u / 2 ≤ |w.im| := by
    have hab := abs_sub_abs_le_abs_sub y w.im
    rw [abs_sub_comm y w.im] at hab
    linarith
  have hw_im_hi : |w.im| ≤ 3 * u := by
    have hab := abs_sub_abs_le_abs_sub w.im y
    linarith
  have hw_im_10 : 10 ≤ |w.im| := by linarith
  have hw_ne1 : w ≠ 1 := by
    intro h1
    rw [h1, Complex.one_im, abs_zero] at hw_im_10
    linarith
  refine ⟨hw_ne1, ?_⟩
  let L := Real.log u
  let l := Real.log L
  let Lw := Real.log |w.im|
  let lw := Real.log Lw
  have hLw_lo : L / 2 ≤ Lw := by
    have h1 : Real.log (u / 2) ≤ Lw := Real.log_le_log (by linarith) hw_im_lo
    rw [Real.log_div hu0.ne' (by norm_num)] at h1
    linarith [log_two_le_one]
  have hLw_hi : Lw ≤ 2 * L := by
    have h1 : Lw ≤ Real.log (3 * u) := Real.log_le_log (by linarith) hw_im_hi
    rw [Real.log_mul (by norm_num) hu0.ne'] at h1
    linarith [log_three_le_two]
  have hLw_pos : 0 < Lw := by linarith
  have hlw_lo : l / 2 ≤ lw := by
    have h1 : Real.log (L / 2) ≤ lw := Real.log_le_log (by linarith) hLw_lo
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    linarith [log_two_le_one]
  have hlw_hi : lw ≤ 2 * l := by
    have h1 : lw ≤ Real.log (2 * L) := Real.log_le_log hLw_pos hLw_hi
    rw [Real.log_mul (by norm_num) hL0.ne'] at h1
    linarith [log_two_le_one]
  have hlw_pos : 0 < lw := by linarith
  let δw : ℝ := 4 * lw ^ (2 / 3 : ℝ) / Lw ^ (2 / 3 : ℝ)
  have h4_rpow : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have hr_le_δw : r ≤ δw := by
    have hfrac : l / L ≤ 4 * (lw / Lw) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hL0 hLw_pos]
      nlinarith only [hLw_hi, hlw_lo, hL0, hLw_pos, hl0]
    have hpow := Real.rpow_le_rpow (div_nonneg hl0.le hL0.le) hfrac (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (div_nonneg hlw_pos.le hLw_pos.le),
      Real.div_rpow hlw_pos.le hLw_pos.le] at hpow
    calc r ≤ (l / L) ^ (2 / 3 : ℝ) := hrR
      _ ≤ (4 : ℝ) ^ (2 / 3 : ℝ) * (lw ^ (2 / 3 : ℝ) / Lw ^ (2 / 3 : ℝ)) := hpow
      _ ≤ 4 * (lw ^ (2 / 3 : ℝ) / Lw ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4_rpow (by positivity)
      _ = δw := by dsimp [δw]; ring
  have hstrip_w := hbound ψ hw_re_pos hw_im_10 (show 1 - δw ≤ w.re by linarith)
  have hδw_le : δw ≤ 16 * l ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
    have hfrac : lw / Lw ≤ 4 * (l / L) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hLw_pos hL0]
      nlinarith only [hLw_lo, hlw_hi, hL0, hLw_pos, hl0]
    have hpow := Real.rpow_le_rpow (div_nonneg hlw_pos.le hLw_pos.le) hfrac
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.div_rpow hlw_pos.le hLw_pos.le,
      Real.mul_rpow (by norm_num) (div_nonneg hl0.le hL0.le),
      Real.div_rpow hl0.le hL0.le] at hpow
    dsimp only [δw]
    calc 4 * lw ^ (2 / 3 : ℝ) / Lw ^ (2 / 3 : ℝ)
        = 4 * (lw ^ (2 / 3 : ℝ) / Lw ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 4 * ((4 : ℝ) ^ (2 / 3 : ℝ) * (l ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 4 * (4 * (l ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_rpow (by positivity)) (by norm_num)
      _ = 16 * l ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by ring
  have hq_pow_le : (q : ℝ) ^ δw ≤ Real.exp 1 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq0 : (0 : ℝ) < q := by linarith
    have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogq_le : Real.log q ≤ l := Real.log_le_log hq0 hqL_le
    rw [Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.mpr ?_
    have hl53 : l * l ^ (2 / 3 : ℝ) = l ^ (5 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one l]
      rw [← Real.rpow_add hl0]
      norm_num
      rfl
    have hprod : Real.log q * δw ≤ 16 * l ^ (5 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      calc Real.log q * δw
          ≤ l * (16 * l ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ)) :=
            mul_le_mul hlogq_le hδw_le (by positivity) hl0.le
        _ = 16 * (l * l ^ (2 / 3 : ℝ)) / L ^ (2 / 3 : ℝ) := by ring
        _ = 16 * l ^ (5 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by rw [hl53]
    refine hprod.trans ?_
    rw [div_le_one (Real.rpow_pos_of_pos hL0 _)]
    linarith only [hqL]
  have hLwE : Lw ^ E ≤ (2 : ℝ) ^ E * L ^ E := by
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow hLw_pos.le hLw_hi hE.le
  calc ‖ψ.LFunction w‖
      ≤ D * (q : ℝ) ^ δw * Lw ^ E := hstrip_w
    _ ≤ D * Real.exp 1 * ((2 : ℝ) ^ E * L ^ E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq_pow_le hD.le) hLwE (by positivity) (by positivity)
    _ = (D * Real.exp 1 * (2 : ℝ) ^ E) * L ^ E := by ring
    _ ≤ L * L ^ E := mul_le_mul_of_nonneg_right hDL (by positivity)
    _ = L ^ (E + 1) := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']

/-- Analyticity of `DirichletCharacter.LFunction ψ` on any closed ball avoiding `1`. -/
private lemma analyticOnNhd_LFunction_closedBall {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {z₀ : ℂ} {r : ℝ} (hno1 : ∀ w ∈ closedBall z₀ r, w ≠ 1) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (closedBall z₀ r) := by
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | z ≠ 1} :=
    fun z hz => (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz)).differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ne).mono hno1

/-- Conductor-uniform Vinogradov–Korobov zero-free region for all Dirichlet L-functions
(both principal and nonprincipal) at large height `|s.im| ≥ T₀` with `q ≤ log |s.im|`. -/
theorem LFunction_vk_zeroFree :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ T₀ : ℝ, Real.exp (Real.exp 2) ≤ T₀ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
        T₀ ≤ |s.im| → (q : ℝ) ≤ Real.log |s.im| →
        1 - c / vkDenom |s.im| ≤ s.re →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨E, hE, U₀, hU₀_e2, hdisk⟩ := LFunction_vk_disk_norm_bound
  obtain ⟨C, hC, hpole⟩ := neg_logDeriv_riemannZeta_real_le
  let A : ℝ := E + 3
  let b : ℝ := 1 / (200 * A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hAb : 20 * A * b = 1 / 10 := by dsimp only [b]; field_simp; ring
  have hev : ∀ᶠ u : ℝ in atTop,
      U₀ ≤ u ∧
      2 / b ≤ Real.log u ∧
      4 * b ≤ Real.log (Real.log u) ∧
      max (4 * b) (30 * C * b) ≤ vkDenom u := by
    filter_upwards [eventually_ge_atTop U₀,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 / b),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4 * b),
      tendsto_vkDenom.eventually_ge_atTop (max (4 * b) (30 * C * b))] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  have hT₀_e2 : Real.exp (Real.exp 2) ≤ T₀ := hU₀_e2.trans (hT₀ T₀ le_rfl).1
  refine ⟨b / 10, by positivity, ?_, T₀, hT₀_e2, ?_⟩
  · have hA1 : 3 ≤ A := by dsimp [A]; linarith
    have hb1 : b ≤ 1 / 600 := by
      dsimp only [b]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  intro q _ χ s hsu hqL hre hzero
  set u : ℝ := |s.im|
  obtain ⟨huU, hLb, hlb, hD_ge⟩ := hT₀ u hsu
  have hu_e2 : Real.exp (Real.exp 2) ≤ u := hU₀_e2.trans huU
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu_e2
  have hLe2 : Real.exp 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_e2
  have hL0 : 0 < Real.log u := (Real.exp_pos 2).trans_le hLe2
  have hl2 : 2 ≤ Real.log (Real.log u) := (Real.le_log_iff_exp_le hL0).mpr hLe2
  have hl0 : 0 < Real.log (Real.log u) := by linarith
  have hDb : 4 * b ≤ vkDenom u := (le_max_left _ _).trans hD_ge
  have hDC : 30 * C * b ≤ vkDenom u := (le_max_right _ _).trans hD_ge
  have hD0 : 0 < vkDenom u := by linarith
  by_cases hβ : 1 ≤ s.re
  · have hs_ne1 : s ≠ 1 := by
      intro h1
      have hu_eq : u = 0 := by simp [u, h1]
      linarith [hsu, hT₀_e2, Real.exp_pos (Real.exp 2)]
    exact LFunction_ne_zero_on_re_one χ hβ (Or.inr hs_ne1) hzero
  push Not at hβ
  let L := Real.log u
  let l := Real.log L
  let D := vkDenom u
  let R := (l / L) ^ (2 / 3 : ℝ)
  let h := b / D
  let M := Real.exp (A * l)
  have hR0 : 0 < R := Real.rpow_pos_of_pos (div_pos hl0 hL0) _
  have hh0 : 0 < h := div_pos hb hD0
  have hh4 : h ≤ 1 / 4 := (div_le_iff₀ hD0).mpr (by linarith)
  have hRD : R * D = l := vk_disk_scale hL0 hl0
  have hfrac : h ≤ R / 4 := by
    have h1 : 4 * b ≤ R * D := by linarith [hRD, hlb]
    exact (div_le_iff₀ hD0).mpr (by linarith)
  have hDL : D ≤ L := vkDenom_le_log (by
    exact (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans hu_e2)
  have hinv_bd : 1 + 1 / h ≤ L ^ 2 := by
    have h1 : 1 + 1 / h ≤ 2 / h := by
      have : 1 ≤ 1 / h := (one_le_div hh0).mpr (by linarith)
      have h2eq : 2 / h = 1 / h + 1 / h := by ring
      linarith
    have h2 : 2 / h ≤ L ^ 2 := by
      dsimp only [h]
      rw [div_div_eq_mul_div, div_le_iff₀ hb]
      have hbl : 2 ≤ L * b := (div_le_iff₀ hb).mp hLb
      nlinarith only [hDL, mul_le_mul_of_nonneg_right hbl hL0.le]
    exact h1.trans h2
  have hdisc : ∀ (ψ : DirichletCharacter ℂ q) (y : ℝ), u ≤ |y| → |y| ≤ 2 * u →
      let z₀ : ℂ := ((1 + h : ℝ) : ℂ) + (y : ℂ) * I
      AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (closedBall z₀ R) ∧
      DirichletCharacter.LFunction ψ z₀ ≠ 0 ∧
      (∀ w ∈ sphere z₀ R, ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖ ≤ M) ∧
      (∀ ρ ∈ closedBall z₀ (R / 2), DirichletCharacter.LFunction ψ ρ = 0 → ρ.re ≤ z₀.re) := by
    intro ψ y hy1 hy2 z₀
    have hbd := (hdisk huU).2 ψ hqL hy1 hy2 hh0 hh4 hR0 le_rfl
    have ha := analyticOnNhd_LFunction_closedBall ψ (fun w hw => (hbd w hw).1)
    have hz₀_re : 1 < z₀.re := by simp [z₀]; linarith
    have hne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
      LFunction_ne_zero_on_re_one ψ hz₀_re.le (Or.inr fun h1 => by rw [h1] at hz₀_re; simp at hz₀_re)
    have hinv_z₀ : ‖(DirichletCharacter.LFunction ψ z₀)⁻¹‖ ≤ L ^ 2 := by
      have hi := norm_inv_LFunction_le_one_add_inv ψ hz₀_re
      have hre_sub : z₀.re - 1 = h := by simp [z₀]
      rw [hre_sub] at hi
      exact hi.trans hinv_bd
    refine ⟨ha, hne, ?_, ?_⟩
    · intro w hw
      have hw_cb := Metric.sphere_subset_closedBall hw
      have hw_norm := (hbd w hw_cb).2
      rw [div_eq_mul_inv, norm_mul]
      calc ‖ψ.LFunction w‖ * ‖(ψ.LFunction z₀)⁻¹‖
          ≤ L ^ (E + 1) * L ^ 2 := mul_le_mul hw_norm hinv_z₀ (norm_nonneg _) (by positivity)
        _ = L ^ A := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
            congr 1; dsimp [A]; ring
        _ = M := by
            dsimp only [M, l]
            rw [Real.rpow_def_of_pos hL0, mul_comm]
    · intro ρ hρ hρ0
      by_contra hgt
      push Not at hgt
      have hρ_cb : ρ ∈ closedBall z₀ R :=
        Metric.closedBall_subset_closedBall (by linarith) hρ
      have hρ_ne1 : ρ ≠ 1 := (hbd ρ hρ_cb).1
      exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inr hρ_ne1) hρ0
  have h1 := hdisc χ s.im (le_refl u) (by linarith)
  have h2 := hdisc (χ ^ 2) (2 * s.im)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  let z₁ : ℂ := ((1 + h : ℝ) : ℂ) + (s.im : ℂ) * I
  let z₂ : ℂ := ((1 + h : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I
  have hgap : (b / 10) / D = h / 10 := by dsimp [h]; ring
  have hre' : 1 - h / 10 ≤ s.re := by simpa only [D, hgap] using hre
  have hdif : 1 + h - s.re ≤ R / 2 := by linarith
  have hs_mem : s ∈ closedBall z₁ (R / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - z₁ = ((s.re - (1 + h) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₁]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hL1 := landau_neg_re_logDeriv_center_le_sub_zero hR0 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hs_mem hzero
  have hL2 := landau_neg_re_logDeriv_center_le hR0 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have hinv_re : ((z₁ - s)⁻¹).re = 1 / (1 + h - s.re) := by
    have hsub : z₁ - s = ((1 + h - s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₁]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hld (ψ : DirichletCharacter ℂ q) (z : ℂ) :
      -(logDeriv (DirichletCharacter.LFunction ψ) z).re =
        (-deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z).re := by
    rw [logDeriv_apply, neg_div, Complex.neg_re]
  rw [hld, hinv_re] at hL1
  rw [hld] at hL2
  have h341 := three_four_one_neg_logDeriv_nonneg χ (σ := 1 + h) (by linarith) s.im
  have hζ := hpole (1 + h) ⟨by linarith, by linarith⟩
  rw [show (1 + h) - 1 = h by ring] at hζ
  have hineq : 4 / (1 + h - s.re) ≤ 3 / h + 3 * C + 20 / R * Real.log M := by
    have hz1 : ((1 + h : ℝ) : ℂ) + (s.im : ℂ) * I = z₁ := rfl
    have hz2 : ((1 + h : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I = z₂ := rfl
    rw [hz1, hz2] at h341
    rw [hz1] at hL1
    rw [hz2] at hL2
    calc 4 / (1 + h - s.re) = 4 * (1 / (1 + h - s.re)) := by ring
      _ ≤ 3 * (1 / h + C) + 5 * (4 / R * Real.log M) := by linarith only [h341, hζ, hL1, hL2]
      _ = 3 / h + 3 * C + 20 / R * Real.log M := by ring
  have hp : 3 * C * h ≤ 1 / 10 := by
    dsimp only [h]
    rw [← mul_div_assoc, div_le_iff₀ hD0]
    linarith
  have hk : (20 / R * Real.log M) * h = 1 / 10 := by
    dsimp only [M, h]
    rw [Real.log_exp]
    calc (20 / R * (A * l)) * (b / D)
        = (20 * A * b) * (l / (R * D)) := by ring
      _ = (1 / 10) * (l / l) := by rw [hAb, hRD]
      _ = 1 / 10 := by rw [div_self hl0.ne', mul_one]
  have hpos : 0 < 1 + h - s.re := by linarith
  have hden : 1 + h - s.re ≤ 11 * h / 10 := by linarith
  have hsmall : (40 / 11 : ℝ) / h ≤ 4 / (1 + h - s.re) := by
    refine (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 4) le_rfl hpos hden).trans_eq' ?_
    ring
  have hfinal := mul_le_mul_of_nonneg_right (hsmall.trans hineq) hh0.le
  rw [add_mul, add_mul, hk, div_mul_cancel₀ _ hh0.ne', div_mul_cancel₀ _ hh0.ne'] at hfinal
  linarith

/-- Near-one Borel–Carathéodory branch of `LFunction_vk_logDeriv_bound`. -/
private lemma vk_logDeriv_near_one_branch {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} {c c₁ E T₀ K₁ L l D η : ℝ}
    (hc : 0 < c) (hc₁ : 0 < c₁) (hE : 0 < E) (hL0 : 0 < L) (hl0 : 0 < l)
    (hD0 : 0 < D) (hη : 0 < η) (hη_le : 4 * η ≤ 1 / 4)
    (hη_eq : η = c₁ / D) (hc₁_eq : c₁ = c / 8)
    (hL_eq : L = Real.log |s.im|) (hl_eq : l = Real.log L) (hD_eq : D = vkDenom |s.im|)
    (hL4 : 4 ≤ L) (hl2 : 2 ≤ l) (hu4 : 4 ≤ |s.im|) (hu_2T₀ : 2 * T₀ ≤ |s.im|)
    (hLc : 2 / c₁ ≤ L) (hDL : D ≤ L)
    (hqL : (q : ℝ) ≤ L / 2)
    (hre : 1 - η ≤ s.re) (hσ : s.re < 1 + η)
    (hK₁ : (3 / c₁) * (E + 3) ≤ K₁)
    (hzfr : ∀ {w : ℂ}, T₀ ≤ |w.im| → (q : ℝ) ≤ Real.log |w.im| →
      1 - c / vkDenom |w.im| ≤ w.re → DirichletCharacter.LFunction χ w ≠ 0)
    (hbd : ∀ w ∈ closedBall (((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I) (4 * η),
      w ≠ 1 ∧ ‖χ.LFunction w‖ ≤ L ^ (E + 1)) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ K₁ * L ^ 2 := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I
  have hu0 : 0 < |s.im| := by linarith
  have hball_ne0 : ∀ w ∈ ball z₀ (4 * η), DirichletCharacter.LFunction χ w ≠ 0 := by
    intro w hw
    have hdist : ‖w - z₀‖ < 4 * η := by simpa [mem_ball, dist_eq_norm] using hw
    have hre_d : |w.re - (1 + η)| ≤ 4 * η := by
      have h1 := (Complex.abs_re_le_norm (w - z₀)).trans hdist.le
      simpa [z₀] using h1
    have him_d : |w.im - s.im| ≤ 4 * η := by
      have h1 := (Complex.abs_im_le_norm (w - z₀)).trans hdist.le
      simpa [z₀] using h1
    have hw_re : 1 - 3 * η ≤ w.re := by linarith [(abs_le.mp hre_d).1]
    have hw_im_lo : |s.im| / 2 ≤ |w.im| := by
      have hab := abs_sub_abs_le_abs_sub s.im w.im
      rw [abs_sub_comm s.im w.im] at hab
      linarith
    have hw_im_hi : |w.im| ≤ 2 * |s.im| := by
      have hab := abs_sub_abs_le_abs_sub w.im s.im
      linarith
    have hw_T₀ : T₀ ≤ |w.im| := by linarith
    have hLw_lo : L / 2 ≤ Real.log |w.im| := by
      have h1 : Real.log (|s.im| / 2) ≤ Real.log |w.im| := Real.log_le_log (by linarith) hw_im_lo
      rw [Real.log_div hu0.ne' (by norm_num), ← hL_eq] at h1
      linarith [log_two_le_one]
    have hLw_hi : Real.log |w.im| ≤ 2 * L := by
      have h1 : Real.log |w.im| ≤ Real.log (2 * |s.im|) := Real.log_le_log (by linarith) hw_im_hi
      rw [Real.log_mul (by norm_num) hu0.ne', ← hL_eq] at h1
      linarith [log_two_le_one]
    have hlw_hi : Real.log (Real.log |w.im|) ≤ 2 * l := by
      have h1 : Real.log (Real.log |w.im|) ≤ Real.log (2 * L) :=
        Real.log_le_log (by linarith) hLw_hi
      rw [Real.log_mul (by norm_num) hL0.ne', ← hl_eq] at h1
      linarith [log_two_le_one]
    have hDw_le : vkDenom |w.im| ≤ 2 * D := by
      rw [hD_eq]
      dsimp only [vkDenom]
      rw [← hL_eq, ← hl_eq]
      have h1 : (Real.log |w.im|) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hL0.le]
        exact Real.rpow_le_rpow (by linarith) hLw_hi (by norm_num)
      have h2 : (Real.log (Real.log |w.im|)) ^ (1 / 3 : ℝ) ≤
          (2 : ℝ) ^ (1 / 3 : ℝ) * l ^ (1 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hl0.le]
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlw_hi (by norm_num)
      calc (Real.log |w.im|) ^ (2 / 3 : ℝ) * (Real.log (Real.log |w.im|)) ^ (1 / 3 : ℝ)
          ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) *
              ((2 : ℝ) ^ (1 / 3 : ℝ) * l ^ (1 / 3 : ℝ)) :=
            mul_le_mul h1 h2
              (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
        _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) * (L ^ (2 / 3 : ℝ) * l ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * (L ^ (2 / 3 : ℝ) * l ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            norm_num
    have hDw_pos : 0 < vkDenom |w.im| := by
      dsimp only [vkDenom]
      have hLw1 : 1 < Real.log |w.im| := by linarith
      exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (Real.log_pos hLw1) _)
    have hwidth : 3 * η ≤ c / vkDenom |w.im| := by
      have h1 : 3 * η ≤ c / (2 * D) := by
        rw [hη_eq, hc₁_eq]
        rw [show 3 * (c / 8 / D) = (3 / 8) * (c / D) by ring,
          show c / (2 * D) = (1 / 2) * (c / D) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2) (by positivity)
      exact h1.trans (div_le_div_of_nonneg_left hc.le hDw_pos hDw_le)
    exact hzfr hw_T₀ (hqL.trans hLw_lo) (by linarith)
  have hdiff_ball : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (ball z₀ (4 * η)) :=
    fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl (hbd w (Metric.ball_subset_closedBall hw)).1)).differentiableWithinAt
  have hz₀_re : 1 < z₀.re := by simp [z₀]; linarith
  have hinv_z₀ : ‖(DirichletCharacter.LFunction χ z₀)⁻¹‖ ≤ L ^ 2 := by
    have hi := norm_inv_LFunction_le_one_add_inv χ hz₀_re
    have hre_sub : z₀.re - 1 = η := by simp [z₀]
    rw [hre_sub] at hi
    have h1 : 1 + 1 / η ≤ 2 / η := by
      have : 1 ≤ 1 / η := (one_le_div hη).mpr (by linarith)
      have h2eq : 2 / η = 1 / η + 1 / η := by ring
      linarith
    have h2 : 2 / η ≤ L ^ 2 := by
      rw [hη_eq, div_div_eq_mul_div, div_le_iff₀ hc₁]
      have hcl : 2 ≤ L * c₁ := (div_le_iff₀ hc₁).mp hLc
      nlinarith only [hDL, mul_le_mul_of_nonneg_right hcl hL0.le]
    exact hi.trans (h1.trans h2)
  have hball_bd : ∀ w ∈ ball z₀ (4 * η),
      ‖DirichletCharacter.LFunction χ w / DirichletCharacter.LFunction χ z₀‖ ≤ L ^ (E + 3) := by
    intro w hw
    have hw_norm := (hbd w (Metric.ball_subset_closedBall hw)).2
    rw [div_eq_mul_inv, norm_mul]
    calc ‖χ.LFunction w‖ * ‖(χ.LFunction z₀)⁻¹‖
        ≤ L ^ (E + 1) * L ^ 2 := mul_le_mul hw_norm hinv_z₀ (norm_nonneg _) (by positivity)
      _ = L ^ (E + 3) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
          congr 1; push_cast; ring
  have hs_mem : s ∈ closedBall z₀ (2 * η) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - z₀ = ((s.re - (1 + η) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hre], by linarith only [hσ, hη]⟩
  have hbc := landau_logDeriv_le_of_ne_zero
    (f := DirichletCharacter.LFunction χ) (z₀ := z₀) (z := s) (r := 2 * η) (R := 4 * η)
    (M := L ^ (E + 3))
    (mul_nonneg zero_le_two hη.le)
    (mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) < 4) hη)
    hdiff_ball hball_ne0 hball_bd hs_mem
  have hcoeff : 2 * (4 * η + 2 * η) / (4 * η - 2 * η) ^ 2 = 3 / η := by
    field_simp [hη.ne']
    ring
  rw [hcoeff, Real.log_rpow hL0, ← hl_eq] at hbc
  have hl_le_L : l ≤ L := by
    rw [hl_eq]
    exact (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
      ≤ (3 / η) * ((E + 3) * l) := hbc
    _ = (3 / c₁) * (E + 3) * (D * l) := by rw [hη_eq]; field_simp [hc₁.ne', hD0.ne']
    _ ≤ (3 / c₁) * (E + 3) * (L * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hDL hl_le_L hl0.le hL0.le) (by positivity)
    _ = ((3 / c₁) * (E + 3)) * L ^ 2 := by ring
    _ ≤ K₁ * L ^ 2 := mul_le_mul_of_nonneg_right hK₁ (sq_nonneg _)

/-- Conductor-uniform Vinogradov–Korobov logarithmic-derivative bound for all Dirichlet
L-functions (both principal and nonprincipal) at large height `|s.im| ≥ T₁` with
`q ≤ (log |s.im|) / 2`. -/
theorem LFunction_vk_logDeriv_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 16 ∧ ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ T₁ : ℝ, Real.exp (Real.exp 2) ≤ T₁ ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
        T₁ ≤ |s.im| → (q : ℝ) ≤ Real.log |s.im| / 2 →
        1 - c₁ / vkDenom |s.im| ≤ s.re → s.re ≤ 2 →
        DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ K₁ * (Real.log |s.im|) ^ 2 := by
  obtain ⟨c, hc, hc4, T₀, hT₀_e2, hzfr⟩ := LFunction_vk_zeroFree
  obtain ⟨E, hE, U₀, hU₀_e2, hdisk⟩ := LFunction_vk_disk_norm_bound
  obtain ⟨Cz, hCz, hright⟩ := norm_logDeriv_LFunction_re_gt_one_le
  let c₁ : ℝ := c / 8
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_le : c₁ ≤ 1 / 16 := by dsimp [c₁]; linarith
  let K₁ : ℝ := max (1 / c₁ + Cz) ((3 / c₁) * (E + 3))
  have hK₁ : 0 < K₁ := lt_of_lt_of_le (by positivity : 0 < 1 / c₁ + Cz) (le_max_left _ _)
  have hev : ∀ᶠ u : ℝ in atTop,
      max (2 * T₀) (max U₀ (Real.exp (Real.exp 2))) ≤ u ∧
      2 / c₁ ≤ Real.log u ∧
      1 ≤ vkDenom u ∧
      2 * (vkDenom u) ≤ (Real.log u) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max (2 * T₀) (max U₀ (Real.exp (Real.exp 2)))),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 / c₁)),
      tendsto_vkDenom.eventually_ge_atTop 1] with u hu hL hD1
    have hL2 : 2 ≤ Real.log u := (le_max_left _ _).trans hL
    have hLc : 2 / c₁ ≤ Real.log u := (le_max_right _ _).trans hL
    have hue : Real.exp (Real.exp 1) ≤ u :=
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans hu
    have hDL := vkDenom_le_log hue
    refine ⟨hu, hLc, hD1, ?_⟩
    nlinarith only [hDL, hL2]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  have hT₁_e2 : Real.exp (Real.exp 2) ≤ T₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hT₁ T₁ le_rfl).1
  refine ⟨c₁, hc₁, hc₁_le, K₁, hK₁, T₁, hT₁_e2, ?_⟩
  intro q _ χ s hsu hqL hre hs2
  set u : ℝ := |s.im|
  obtain ⟨hu_max, hLc, hD1, _⟩ := hT₁ u hsu
  have hu_2T₀ : 2 * T₀ ≤ u := (le_max_left _ _).trans hu_max
  have hu_U₀ : U₀ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_max
  have hu_e2 : Real.exp (Real.exp 2) ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu_max
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu_e2
  have hLe2 : Real.exp 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hu_e2
  have hexp2_4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hL4 : 4 ≤ Real.log u := by linarith
  have hu4 : 4 ≤ u := by linarith [Real.add_one_le_exp (Real.exp 2)]
  have hL0 : 0 < Real.log u := by linarith
  have hl2 : 2 ≤ Real.log (Real.log u) := (Real.le_log_iff_exp_le hL0).mpr hLe2
  have hl0 : 0 < Real.log (Real.log u) := by linarith
  let L := Real.log u
  let l := Real.log L
  let D := vkDenom u
  let η : ℝ := c₁ / D
  have hD0 : 0 < D := by linarith
  have hη : 0 < η := div_pos hc₁ hD0
  have hη_le : 4 * η ≤ 1 / 4 := by
    have h1 : 4 * c₁ ≤ 1 / 4 := by dsimp [c₁]; linarith
    calc 4 * η = (4 * c₁) / D := by dsimp [η]; ring
      _ ≤ (4 * c₁) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hD1
      _ ≤ 1 / 4 := by linarith
  have hDL : D ≤ L := vkDenom_le_log
    ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans hu_e2)
  have hT₀_le : T₀ ≤ u := by linarith [Real.exp_pos (Real.exp 2)]
  have hqL_full : (q : ℝ) ≤ L := by linarith
  have hs_ne0 : DirichletCharacter.LFunction χ s ≠ 0 := by
    refine hzfr χ hT₀_le hqL_full ?_
    have hc_le : c₁ / D ≤ c / D := div_le_div_of_nonneg_right (by dsimp [c₁]; linarith) hD0.le
    linarith
  refine ⟨hs_ne0, ?_⟩
  by_cases hσ : 1 + η ≤ s.re
  · have h1 : 1 < s.re := by linarith
    have hr := hright χ s h1 hs2
    have hinv : 1 / (s.re - 1) ≤ 1 / η := one_div_le_one_div_of_le hη (by linarith)
    have hinv_eq : 1 / η = (1 / c₁) * D := by dsimp [η]; field_simp [hc₁.ne', hD0.ne']
    have hD_sq : D ≤ L ^ 2 := by nlinarith only [hDL, hL4]
    have h1_sq : 1 ≤ L ^ 2 := by nlinarith only [hL4]
    calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
        ≤ 1 / (s.re - 1) + Cz := hr
      _ ≤ (1 / c₁) * D + Cz := by linarith [hinv, hinv_eq]
      _ ≤ (1 / c₁) * L ^ 2 + Cz * L ^ 2 := by
          gcongr
          exact le_mul_of_one_le_right hCz.le h1_sq
      _ = (1 / c₁ + Cz) * L ^ 2 := by ring
      _ ≤ K₁ * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hσ
    have h4η_le_R : 4 * η ≤ (l / L) ^ (2 / 3 : ℝ) := by
      have hRD : (l / L) ^ (2 / 3 : ℝ) * D = l := vk_disk_scale hL0 hl0
      have h4c : 4 * c₁ ≤ l := by linarith
      calc 4 * η = (4 * c₁) / D := by dsimp [η]; ring
        _ ≤ l / D := div_le_div_of_nonneg_right h4c hD0.le
        _ = (l / L) ^ (2 / 3 : ℝ) := by
            conv_lhs => rw [← hRD]
            rw [mul_div_cancel_right₀ _ hD0.ne']
    have hbd := (hdisk hu_U₀).2 χ hqL_full (le_refl u) (by linarith) hη (by linarith)
      (by positivity : 0 < 4 * η) h4η_le_R
    exact vk_logDeriv_near_one_branch χ hc hc₁ hE hL0 hl0 hD0 hη hη_le rfl rfl rfl rfl rfl
      hL4 hl2 hu4 hu_2T₀ hLc hDL hqL hre hσ (le_max_right _ _)
      (fun hwT hwq hwre => hzfr χ hwT hwq hwre) hbd

end

end AllScalesEPSElliott.AntBridge
