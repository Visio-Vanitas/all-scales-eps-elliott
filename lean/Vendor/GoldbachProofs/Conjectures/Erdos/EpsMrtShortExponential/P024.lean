import Conjectures.Erdos.EpsMrtShortExponential.P018
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P023

namespace Erdos970
lemma lem_sum_m_rho_zeta :
    ∃ C_2 > 1, ∀ (t : ℝ) (_ht : |t| > 3),
    let c := (3/2 : ℂ) + I * t;
    ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
      ∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C_2 * Real.log |t| := by
  classical

  obtain ⟨b, hb_gt1, hb_bound⟩ := zeta32upper
  obtain ⟨a, ha_pos, ha_bound⟩ := zeta_low_332

  let R1 : ℝ := 5 / 6
  let R : ℝ := 8 / 9
  let logRatio : ℝ := Real.log (R / R1)

  let u : ℝ := Real.log (b / a)
  let C2 : ℝ := max 2 ((1 + |u|) / logRatio)
  have hC2_gt_one : 1 < C2 := by
    have htwo_lt : (1 : ℝ) < 2 := by norm_num
    have hle : (2 : ℝ) ≤ C2 := by
      have := le_max_left (2 : ℝ) ((1 + |u|) / logRatio)
      simp [C2]
    exact lt_of_lt_of_le htwo_lt hle
  refine ⟨C2, hC2_gt_one, ?_⟩
  intro t ht c hfin

  have hR1_pos : 0 < R1 := by dsimp [R1]; norm_num
  have hR1_lt_R : R1 < R := by dsimp [R1, R]; norm_num
  have hR_lt_1 : R < 1 := by dsimp [R]; norm_num
  have hR_le_one : R ≤ (1 : ℝ) := by dsimp [R]; norm_num

  have ht1 : |t| > 1 := lt_trans (by norm_num) ht
  have h_f_analytic : ∀ z ∈ Metric.closedBall c 1, AnalyticAt ℂ riemannZeta z := by
    intro z hz
    have hz_ne_one : z ≠ (1 : ℂ) := (D1cinTt_pre t ht1) z (by simpa [c] using hz)
    exact zetaanalOnnot1 z hz_ne_one

  have h_nonzero : riemannZeta c ≠ 0 := by simpa [c] using zetacnot0 t

  have ht2 : |t| > 2 := by linarith
  have h_upper_on_ball1 : ∀ z ∈ Metric.closedBall c 1, ‖riemannZeta z‖ < b * |t| := by
    have h := hb_bound t ht2
    intro z hz; simpa [c] using h z (by simpa [c] using hz)
  have hf_le_B : ∀ z ∈ Metric.closedBall c R, ‖riemannZeta z‖ ≤ b * |t| := by
    intro z hz
    have hz1 : z ∈ Metric.closedBall c 1 :=
      (Metric.closedBall_subset_closedBall hR_le_one) hz
    exact le_of_lt (h_upper_on_ball1 z hz1)

  have hb_pos : 0 < b := lt_trans (by norm_num) hb_gt1
  have htabove1 : (1 : ℝ) ≤ |t| := le_of_lt ht1
  have hb_le_B : b ≤ b * |t| := by
    have := mul_le_mul_of_nonneg_left htabove1 (le_of_lt hb_pos)
    simpa [one_mul] using this
  have hBpos : 1 < b * |t| := lt_of_lt_of_le hb_gt1 hb_le_B

  have h_sum_bound :=
    lem_sum_m_rho_bound_c (B := b * |t|) (R := R) (R1 := R1)
      (hB := hBpos)
      (hR1_pos := hR1_pos)
      (hR1_lt_R := hR1_lt_R)
      (hR_lt_1 := hR_lt_1)
      (f := riemannZeta) (c := c)
      (h_f_analytic := h_f_analytic)
      (h_f_nonzero_at_zero := h_nonzero)
      (hf_le_B := hf_le_B)
      (hfin := hfin)

  have hlogRatio_pos : 0 < logRatio := by
    have : 1 < R / R1 := by dsimp [R, R1]; norm_num
    exact Real.log_pos this

  have h_zeta_ge_a : a ≤ ‖riemannZeta c‖ := by
    simpa [c, mul_comm] using! ha_bound t

  have ht_abs_pos : 0 < |t| := lt_trans (by norm_num) ht
  have hζ_norm_pos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr h_nonzero
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have ht_abs_ne : (|t| : ℝ) ≠ 0 := ne_of_gt ht_abs_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hlog_split1 :
      Real.log ((b * |t|) / ‖riemannZeta c‖)
        = (Real.log b + Real.log |t|) - Real.log ‖riemannZeta c‖ := by
    have : Real.log (b * |t|) = Real.log b + Real.log |t| :=
      Real.log_mul hb_ne ht_abs_ne
    have :
        Real.log ((b * |t|) / ‖riemannZeta c‖)
          = Real.log (b * |t|) - Real.log ‖riemannZeta c‖ :=
      Real.log_div (by exact mul_ne_zero hb_ne ht_abs_ne) (ne_of_gt hζ_norm_pos)
    simp [this, Real.log_mul hb_ne ht_abs_ne]
  have hlog_div_eq : Real.log (b / a) = Real.log b - Real.log a :=
    Real.log_div hb_ne ha_ne
  have hlog_a_le : Real.log a ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log (by exact ha_pos) (by exact h_zeta_ge_a)
  have hneg : -(Real.log ‖riemannZeta c‖) ≤ -Real.log a := by
    simpa using (neg_le_neg hlog_a_le)
  have hRHS_le_const :
      Real.log ((b * |t|) / ‖riemannZeta c‖)
        ≤ Real.log |t| + Real.log (b / a) := by

    have :
        (Real.log b + Real.log |t|) - Real.log ‖riemannZeta c‖
          ≤ (Real.log b + Real.log |t|) - Real.log a := by
      simpa [sub_eq_add_neg] using! add_le_add_right hneg (Real.log b + Real.log |t|)
    simpa [hlog_split1, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, hlog_div_eq]
      using this

  have hRHS1 :
      Real.log ((b * |t|) / ‖riemannZeta c‖) / logRatio
        ≤ (Real.log |t| + Real.log (b / a)) / logRatio := by
    exact div_le_div_of_nonneg_right hRHS_le_const (le_of_lt hlogRatio_pos)

  have hlogt_ge_one : (1 : ℝ) ≤ Real.log |t| := by

    have h3le : (3 : ℝ) ≤ |t| := le_of_lt ht
    have hlog3_le : Real.log 3 ≤ Real.log |t| := Real.log_le_log (by norm_num) h3le
    have h_exp_le : Real.exp (1 : ℝ) ≤ 3 := le_of_lt lem_three_gt_e
    have hlog3_ge_one : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num : 0 < (3 : ℝ))).mpr h_exp_le
    exact le_trans hlog3_ge_one hlog3_le
  have hadd_le : Real.log |t| + Real.log (b / a) ≤ (1 + |u|) * Real.log |t| := by
    have haux1 : Real.log (b / a) ≤ |u| := by simpa [u] using le_abs_self (Real.log (b / a))
    have haux2 : |u| ≤ |u| * Real.log |t| := by
      have hnonneg : 0 ≤ |u| := abs_nonneg _
      have h1le : (1 : ℝ) ≤ Real.log |t| := hlogt_ge_one
      simpa [one_mul] using (mul_le_mul_of_nonneg_left h1le hnonneg)
    calc
      Real.log |t| + Real.log (b / a)
          ≤ Real.log |t| + |u| := by exact add_le_add_right haux1 _
      _ ≤ Real.log |t| + (|u| * Real.log |t|) := by exact add_le_add_right haux2 _
      _ = (1 + |u|) * Real.log |t| := by ring
  have hRHS2 :
      (Real.log |t| + Real.log (b / a)) / logRatio
        ≤ ((1 + |u|) / logRatio) * Real.log |t| := by
    have := div_le_div_of_nonneg_right hadd_le (le_of_lt hlogRatio_pos)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hfinal :
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ))
        ≤ ((1 + |u|) / logRatio) * Real.log |t| := by
    have := le_trans h_sum_bound hRHS1
    exact le_trans this hRHS2

  have hC2_ge : ((1 + |u|) / logRatio) ≤ C2 := by
    have := le_max_right (2 : ℝ) ((1 + |u|) / logRatio)
    simp [C2]
  have hlogt_nonneg : 0 ≤ Real.log |t| := le_trans (by norm_num) hlogt_ge_one
  have hscale := mul_le_mul_of_nonneg_right hC2_ge hlogt_nonneg
  exact le_trans hfinal hscale

lemma lem_sumKdeltatlogt :
  ∃ C_3 > 1, ∀ (t : ℝ) (_ht : |t| > 3),
  let c := (3/2 : ℂ) + I * t;
  ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    ∀ z : ℂ, 1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) ≤
      (C_3 / (deltaz_t t)) * Real.log |t| := by

  obtain ⟨C_2, hC_2_pos, hC_2_bound⟩ := lem_sum_m_rho_zeta

  use C_2

  constructor
  ·
    exact hC_2_pos

  ·
    intro t ht c hfin z hz

    have h1 := lem_sumK1abs t ht z hfin hz

    have h2 := hC_2_bound t ht hfin

    have ht2 : |t| > 2 := by linarith [ht]
    have h_delta_pos : 0 < deltaz_t t := (lem_delta19.2 t ht2).1

    have h_t_ge_one : (1 : ℝ) ≤ |t| := by linarith [ht]

    calc
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖)
        ≤ (1 / (2 * deltaz_t t)) * (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) := h1
      _ ≤ (1 / (2 * deltaz_t t)) * (C_2 * Real.log |t|) := by
          apply mul_le_mul_of_nonneg_left h2
          apply div_nonneg (by norm_num)
          apply mul_nonneg (by norm_num) (le_of_lt h_delta_pos)
      _ = (C_2 / (2 * deltaz_t t)) * Real.log |t| := by ring
      _ ≤ (C_2 / deltaz_t t) * Real.log |t| := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg h_t_ge_one)

          apply div_le_div_of_nonneg_left (le_of_lt (lt_trans zero_lt_one hC_2_pos))
          · exact h_delta_pos
          ·
            calc deltaz_t t
              = 1 * deltaz_t t := by rw [one_mul]
            _ ≤ 2 * deltaz_t t := by
              apply mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt h_delta_pos)

lemma lem_sumKlogt2 :
  ∃ C_4 > 1, ∀ (t : ℝ) (_ht : |t| > 3),
  let c := (3/2 : ℂ) + I * t
  ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    ∀ z : ℂ, 1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) ≤
      C_4 * Real.log |t|^2 := by

  obtain ⟨C_3, hC_3_gt, hC_3⟩ := lem_sumKdeltatlogt

  use max (100 * C_3 / zerofree_constant) 2

  constructor
  · exact lt_max_of_lt_right (by norm_num : (2 : ℝ) > 1)

  · intro t ht c hfin z hz

    have h_bound := hC_3 t ht hfin z hz

    have h_t_pos : 0 < |t| := by linarith [ht, abs_nonneg t]
    have h_log_t_pos : 0 < Real.log |t| := Real.log_pos (by linarith [ht] : (1 : ℝ) < |t|)
    have hC_3_pos : 0 < C_3 := lt_trans zero_lt_one hC_3_gt
    have h_zerofree_pos : 0 < zerofree_constant := zerofree_constant_pos

    have h_log_bound : Real.log (|t| + 2) ≤ 2 * Real.log |t| := by
      have h_ineq : |t| + 2 ≤ 2 * |t| := by linarith [ht]
      have h_log_ineq := Real.log_le_log (by linarith [abs_nonneg t] : 0 < |t| + 2) h_ineq
      rw [Real.log_mul (by norm_num) (ne_of_gt h_t_pos)] at h_log_ineq
      have h_log2_bound : Real.log 2 ≤ Real.log |t| :=
        Real.log_le_log (by norm_num) (by linarith [ht] : (2 : ℝ) ≤ |t|)
      linarith [h_log_ineq]

    have h_deltaz_eq : deltaz_t t = (zerofree_constant / 20) / Real.log (|t| + 2) := by
      simp [deltaz_t, deltaz]

    have h_main_bound : C_3 / deltaz_t t * Real.log |t| ≤
                        40 * C_3 / zerofree_constant * (Real.log |t|)^2 := by

      rw [h_deltaz_eq]

      have h_div_rewrite : C_3 / ((zerofree_constant / 20) / Real.log (|t| + 2)) =
                          C_3 * Real.log (|t| + 2) * 20 / zerofree_constant := by
        field_simp [ne_of_gt h_zerofree_pos, ne_of_gt (Real.log_pos (by linarith [abs_nonneg t] : (1 : ℝ) < |t| + 2))]

      rw [h_div_rewrite]

      have h_pos_factor : 0 ≤ C_3 * 20 / zerofree_constant :=
        div_nonneg (mul_nonneg (le_of_lt hC_3_pos) (by norm_num)) (le_of_lt h_zerofree_pos)

      calc C_3 * Real.log (|t| + 2) * 20 / zerofree_constant * Real.log |t|
          = C_3 * 20 / zerofree_constant * Real.log (|t| + 2) * Real.log |t| := by ring
      _ ≤ C_3 * 20 / zerofree_constant * (2 * Real.log |t|) * Real.log |t| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_log_bound h_pos_factor)
                (le_of_lt h_log_t_pos)
      _ = 40 * C_3 / zerofree_constant * (Real.log |t|)^2 := by simp [pow_two]; ring

    calc (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖)
        ≤ C_3 / deltaz_t t * Real.log |t| := h_bound
    _ ≤ 40 * C_3 / zerofree_constant * (Real.log |t|)^2 := h_main_bound
    _ ≤ max (100 * C_3 / zerofree_constant) 2 * (Real.log |t|)^2 := by
        have h_factor_bound : 40 * C_3 / zerofree_constant ≤ max (100 * C_3 / zerofree_constant) 2 := by
          have h_coeff_ineq : 40 * C_3 ≤ 100 * C_3 := by

            have h_coeff : (40 : ℝ) ≤ 100 := by norm_num
            exact mul_le_mul_of_nonneg_right h_coeff (le_of_lt hC_3_pos)
          have h_div_ineq : 40 * C_3 / zerofree_constant ≤ 100 * C_3 / zerofree_constant := by

            exact div_le_div_of_nonneg_right h_coeff_ineq (le_of_lt h_zerofree_pos)
          exact le_trans h_div_ineq (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right h_factor_bound (sq_nonneg _)

lemma lem_logDerivZetalogt0 :
  ∃ C > 1,
  ∀ (t : ℝ) (_ht : |t| > 3),
    ∀ s : ℂ, (1 - deltaz_t t) ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |t|^2 := by

  obtain ⟨C_1, hC_1_gt, hC_1⟩ := lem_Zeta_Triangle_ZFR
  obtain ⟨C_4, hC_4_gt, hC_4⟩ := lem_sumKlogt2

  use C_1 + C_4

  constructor
  ·
    linarith [hC_1_gt, hC_4_gt]

  ·
    intro t ht s hs

    let c := (3/2 : ℂ) + I * t
    have hfin := lem_finiteKzeta t ht

    have h_triangle := hC_1 t ht hfin s hs

    have h_triangle_ineq := lem_triangle_ZFR t ht s hfin hs

    have h_sum_bound := hC_4 t ht hfin s hs

    have h_log_sq_ge : Real.log |t| ≤ Real.log |t|^2 := by
      have h_log_ge_one : (1 : ℝ) ≤ Real.log |t| := by

        have h_t_gt_e : Real.exp 1 < |t| := by
          have h_e_bound : Real.exp 1 < 3 := by

            simpa using lem_three_gt_e
          linarith [ht]

        have h_t_pos : 0 < |t| := by linarith [ht, abs_nonneg t]
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (le_of_lt h_t_gt_e)
      have h_log_pos : 0 < Real.log |t| := Real.log_pos (by linarith [ht] : (1 : ℝ) < |t|)
      rw [pow_two]
      exact le_mul_of_one_le_right (le_of_lt h_log_pos) h_log_ge_one

    calc ‖deriv riemannZeta s / riemannZeta s‖
        ≤ ‖(∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (s - ρ))‖ + C_1 * Real.log |t| := h_triangle
      _ ≤ (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖s - ρ‖) + C_1 * Real.log |t| := by
          apply add_le_add_left h_triangle_ineq
      _ ≤ C_4 * Real.log |t|^2 + C_1 * Real.log |t| := by
          apply add_le_add_left h_sum_bound
      _ ≤ C_4 * Real.log |t|^2 + C_1 * Real.log |t|^2 := by

          have h_c1_nonneg : 0 ≤ C_1 := le_of_lt (lt_trans zero_lt_one hC_1_gt)
          exact add_le_add_right (mul_le_mul_of_nonneg_left h_log_sq_ge h_c1_nonneg) _
      _ = (C_4 + C_1) * Real.log |t|^2 := by ring
      _ = (C_1 + C_4) * Real.log |t|^2 := by ring

lemma lem_logDerivZetalogt2 :
  ∃ A: ℝ, A > 0 ∧ A < 1 ∧
  ∃ C > 1,
  ∀ (t : ℝ) (_ht : |t| > 3),
    ∀ s : ℂ, (1 - A / Real.log (abs t + 2) ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t) →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |t|^2 := by
  obtain ⟨C, hC_gt, hC_bound⟩ := lem_logDerivZetalogt0
  refine ⟨zerofree_constant / 20, ?Apos, ?Alt1, ⟨C, hC_gt, ?_⟩⟩
  ·
    exact div_pos zerofree_constant_pos (by norm_num)
  ·
    have hlt : zerofree_constant / 20 < (1 : ℝ) / 20 :=
      div_lt_div_of_pos_right zerofree_constant_lt_one (by norm_num)
    have : (1 : ℝ) / 20 < 1 := by norm_num
    exact lt_trans hlt this
  ·
    intro t ht s hs
    have hδ : 1 - deltaz_t t ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t := by
      simpa [deltaz_t, deltaz, Complex.mul_I_im] using hs
    exact hC_bound t ht s hδ

lemma lem_rhoDRe4 :
  ∀ t : ℝ, ∀ z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t),
    z.re > 1 - 4 * deltaz_t t := by
  intro t z hz

  have h_pos : 0 < deltaz_t t := by

    have h_log_pos : 0 < Real.log (|t| + 2) := by
      have h1 : (1 : ℝ) < |t| + 2 := by
        have : (0 : ℝ) ≤ |t| := abs_nonneg _
        linarith
      exact Real.log_pos h1
    have h_num_pos : 0 < zerofree_constant / 20 := by
      have h20 : 0 < (20 : ℝ) := by norm_num
      exact div_pos zerofree_constant_pos h20
    have : 0 < (zerofree_constant / 20) / Real.log (|t| + 2) := by
      exact div_pos h_num_pos h_log_pos
    simpa [deltaz_t, deltaz, Complex.mul_I_im] using this

  have h_norm : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz

  have re_bound : |(z - (1 - deltaz_t t + t * Complex.I)).re| ≤ 2 * deltaz_t t :=
    (Complex.abs_re_le_norm _).trans h_norm

  have center_re : (1 - deltaz_t t + t * Complex.I).re = 1 - deltaz_t t := by
    calc (1 - deltaz_t t + t * Complex.I).re
      = (1 - deltaz_t t : ℂ).re + (t * Complex.I).re := by rw [Complex.add_re]
      _ = (1 - deltaz_t t) + (t * Complex.I).re := by simp [Complex.ofReal_re]
      _ = (1 - deltaz_t t) + 0 := by simp [Complex.mul_re, Complex.I_re]
      _ = 1 - deltaz_t t := by simp

  have re_simp : (z - (1 - deltaz_t t + t * Complex.I)).re = z.re - (1 - deltaz_t t) := by
    rw [Complex.sub_re, center_re]

  have re_bound' : |z.re - (1 - deltaz_t t)| ≤ 2 * deltaz_t t := by
    simpa [re_simp] using re_bound

  have lower_bound : z.re - (1 - deltaz_t t) ≥ -(2 * deltaz_t t) := by
    have h := (abs_le).1 re_bound'
    exact h.1

  have : z.re ≥ 1 - deltaz_t t - 2 * deltaz_t t := by linarith [lower_bound]
  have : z.re ≥ 1 - 3 * deltaz_t t := by linarith
  linarith [h_pos]

lemma helper_absIm_le_add_smallball (t : ℝ) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  |z.im| ≤ |t| + 2 * deltaz_t t := by

  have hnorm : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz

  have h_im_diff : |(z - (1 - deltaz_t t + t * Complex.I)).im| ≤ 2 * deltaz_t t :=
    le_trans (Complex.abs_im_le_norm _) hnorm

  have center_im : (1 - deltaz_t t + t * Complex.I).im = t := by
    simp [Complex.add_im, Complex.mul_im]

  have diff_im : (z - (1 - deltaz_t t + t * Complex.I)).im = z.im - t := by
    simp [Complex.sub_im, center_im]

  have h_im_sub : |z.im - t| ≤ 2 * deltaz_t t := by
    simpa [diff_im] using h_im_diff

  have tri : |z.im| ≤ |z.im - t| + |t| := by
    simpa [sub_eq_add_neg] using! (abs_add_le (z.im - t) t)

  have : |z.im - t| + |t| ≤ 2 * deltaz_t t + |t| := add_le_add_left h_im_sub _
  have hfinal : |z.im| ≤ 2 * deltaz_t t + |t| := le_trans tri this
  simpa [add_comm] using hfinal

lemma helper_log_le_two_log_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  Real.log (|z.im| + 2) ≤ 2 * Real.log (|t| + 2) := by

  have h_abs : |z.im| ≤ |t| + 2 * deltaz_t t :=
    helper_absIm_le_add_smallball t z hz

  set a : ℝ := |t| + 2
  have h1 : |z.im| + 2 ≤ a + 2 * deltaz_t t := by
    have := add_le_add_left h_abs (2 : ℝ)
    simpa [a, add_comm, add_left_comm, add_assoc] using this

  have ht2 : |t| > 2 := by linarith
  have hδ : 0 < deltaz_t t ∧ deltaz_t t < 1 / 9 := (lem_delta19).2 t ht2
  have hδlt : deltaz_t t < 1 / 9 := hδ.2

  have h_two_delta_le_one : 2 * deltaz_t t ≤ 1 := by
    have hle : deltaz_t t ≤ 1 / 9 := le_of_lt hδlt
    have hmul : 2 * deltaz_t t ≤ 2 * (1 / 9 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    have : 2 * (1 / 9 : ℝ) ≤ 1 := by norm_num
    exact le_trans hmul this
  have h2 : a + 2 * deltaz_t t ≤ a + 1 := add_le_add_right h_two_delta_le_one a

  have ha_ge_two : (2 : ℝ) ≤ a := by
    have : 0 ≤ |t| := abs_nonneg t
    linarith [this]
  have ha_ge_one : (1 : ℝ) ≤ a := le_trans (by norm_num) ha_ge_two
  have h_a_plus_one_le_two_a : a + 1 ≤ a + a := by
    simpa using add_le_add_right ha_ge_one a
  have h_nonneg_a : 0 ≤ a := le_trans (by norm_num) ha_ge_two
  have h_2a_le_a2 : (2 : ℝ) * a ≤ a ^ 2 := by
    have : (2 : ℝ) * a ≤ a * a := mul_le_mul_of_nonneg_right ha_ge_two h_nonneg_a
    simpa [pow_two] using this
  have h_a1_le_a2 : a + 1 ≤ a ^ 2 :=
    le_trans h_a_plus_one_le_two_a (by simpa [two_mul] using h_2a_le_a2)

  have h_total : |z.im| + 2 ≤ a ^ 2 := le_trans (le_trans h1 h2) h_a1_le_a2

  have hxpos : 0 < |z.im| + 2 := by
    have : 0 ≤ |z.im| := abs_nonneg _
    linarith
  have hlog := Real.log_le_log hxpos h_total
  calc
    Real.log (|z.im| + 2) ≤ Real.log (a ^ 2) := hlog
    _ = (2 : ℝ) * Real.log a := by simp
    _ = 2 * Real.log (|t| + 2) := by simp [a]

lemma helper_one_div_log_le_two_div_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  (1 : ℝ) / Real.log (|t| + 2) ≤ 2 / Real.log (|z.im| + 2) := by

  have ht_pos1 : 1 < |t| + 2 := by linarith [abs_nonneg t]
  have hz_pos1 : 1 < |z.im| + 2 := by linarith [abs_nonneg z.im]
  have log_t_pos : 0 < Real.log (|t| + 2) := Real.log_pos ht_pos1
  have log_z_pos : 0 < Real.log (|z.im| + 2) := Real.log_pos hz_pos1

  have h_norm : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
  have center_im : (1 - deltaz_t t + t * Complex.I).im = t := by
    simp [Complex.add_im]
  have diff_im : (z - (1 - deltaz_t t + t * Complex.I)).im = z.im - t := by
    simp [Complex.sub_im, center_im]
  have h1 : |z.im - t| ≤ ‖z - (1 - deltaz_t t + t * Complex.I)‖ := by
    simpa [diff_im] using Complex.abs_im_le_norm (z - (1 - deltaz_t t + t * Complex.I))
  have h2 : |z.im - t| ≤ 2 * deltaz_t t := h1.trans h_norm
  have hz_im_le : |z.im| ≤ |z.im - t| + |t| := by

    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! abs_add_le (z.im - t) t
  have hz_im_le2 : |z.im| ≤ 2 * deltaz_t t + |t| := hz_im_le.trans (add_le_add_left h2 _)
  have hz_add2_le1 : |z.im| + 2 ≤ (2 * deltaz_t t + |t|) + 2 := add_le_add_left hz_im_le2 2

  have hdelta_lt_one : deltaz_t t < 1 := by
    have hlt19 : deltaz_t t < 1 / 9 :=
      ((lem_delta19).2 t (by linarith : |t| > 2)).2
    exact lt_trans hlt19 (by norm_num)
  have h2delta_le_two : 2 * deltaz_t t ≤ 2 := by
    have hle : deltaz_t t ≤ 1 := le_of_lt hdelta_lt_one
    have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
    simpa using this
  have htwo_le : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have h2delta_le_tplus2 : 2 * deltaz_t t ≤ |t| + 2 := le_trans h2delta_le_two htwo_le
  have step_mid : (2 * deltaz_t t + |t|) + 2 ≤ ((|t| + 2) + |t|) + 2 := by
    have := add_le_add_left (add_le_add_left h2delta_le_tplus2 |t|) 2
    simpa [add_comm, add_left_comm, add_assoc] using this
  have hz_plus2_le : |z.im| + 2 ≤ (|t| + 2) + |t| + 2 := le_trans hz_add2_le1 step_mid
  have hz_im_bound_final : |z.im| + 2 ≤ 2 * (|t| + 2) := by

    simpa [two_mul, add_comm, add_left_comm, add_assoc] using hz_plus2_le

  have hxpos : 0 < |z.im| + 2 := by linarith [abs_nonneg z.im]
  have hlog_step : Real.log (|z.im| + 2) ≤ Real.log (2 * (|t| + 2)) :=
    Real.log_le_log hxpos hz_im_bound_final
  have hlog_mul : Real.log (2 * (|t| + 2)) = Real.log 2 + Real.log (|t| + 2) := by
    have hneet : (|t| + 2) ≠ 0 := ne_of_gt (lt_trans (by norm_num) ht_pos1)
    simpa using Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hneet
  have hlog2_le_logt : Real.log 2 ≤ Real.log (|t| + 2) := by
    have h2lt : 0 < (2 : ℝ) := by norm_num
    have h2le : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    exact Real.log_le_log h2lt h2le
  have hlog_le_two : Real.log (|z.im| + 2) ≤ 2 * Real.log (|t| + 2) := by
    have : Real.log (|z.im| + 2) ≤ Real.log 2 + Real.log (|t| + 2) := by
      simpa [hlog_mul] using hlog_step
    have : Real.log (|z.im| + 2) ≤ Real.log (|t| + 2) + Real.log (|t| + 2) :=
      this.trans (add_le_add_left hlog2_le_logt _)
    simpa [two_mul] using this

  have h' : 1 * Real.log (|z.im| + 2) ≤ 2 * Real.log (|t| + 2) := by
    simpa [one_mul] using hlog_le_two
  simpa [one_mul] using (div_le_div_iff₀ log_t_pos log_z_pos).mpr h'

lemma helper_deltaz_t_le_two_deltaz_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  deltaz_t t ≤ 2 * deltaz z := by

  have h_recip := helper_one_div_log_le_two_div_smallball t ht z hz

  have hpos_const : 0 ≤ zerofree_constant / 20 := by
    have hpos : 0 < zerofree_constant := zerofree_constant_pos
    have h20 : 0 < (20 : ℝ) := by norm_num
    exact div_nonneg (le_of_lt hpos) (le_of_lt h20)

  have h_mul := mul_le_mul_of_nonneg_left h_recip hpos_const

  calc
    deltaz_t t
        = (zerofree_constant / 20) / Real.log (|t| + 2) := by
              simp [deltaz_t, deltaz]
    _ = (zerofree_constant / 20) * (1 / Real.log (|t| + 2)) := by
              simp [div_eq_mul_inv]
    _ ≤ (zerofree_constant / 20) * (2 / Real.log (|z.im| + 2)) := by
              simpa [one_div, div_eq_mul_inv] using h_mul
    _ = 2 * ((zerofree_constant / 20) * (1 / Real.log (|z.im| + 2))) := by
              ring
    _ = 2 * deltaz z := by
              simp [deltaz, div_eq_mul_inv]

lemma lem_DRez6dz :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t),
    z.re ≥ 1 - 6 * deltaz z := by
  intro t ht z hz

  have h_ball : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz

  have h_re_absle : |(z - (1 - deltaz_t t + t * Complex.I)).re| ≤ 2 * deltaz_t t :=
    (Complex.abs_re_le_norm _).trans h_ball
  have h_re_absle' : |z.re - (1 - deltaz_t t)| ≤ 2 * deltaz_t t := by
    simpa [Complex.sub_re] using h_re_absle

  have h_lower : z.re - (1 - deltaz_t t) ≥ -(2 * deltaz_t t) := by
    have := (abs_le).1 h_re_absle'
    exact this.1

  have h3 : z.re ≥ 1 - 3 * deltaz_t t := by
    linarith

  have h_dt_le : deltaz_t t ≤ 2 * deltaz z :=
    helper_deltaz_t_le_two_deltaz_smallball t ht z hz

  have h_mult : 3 * deltaz_t t ≤ 6 * deltaz z := by
    have h := mul_le_mul_of_nonneg_left h_dt_le (by norm_num : (0 : ℝ) ≤ 3)
    calc
      3 * deltaz_t t ≤ 3 * (2 * deltaz z) := h
      _ = 6 * deltaz z := by ring

  have h_final : 1 - 3 * deltaz_t t ≥ 1 - 6 * deltaz z := by
    linarith [h_mult]

  exact le_trans h_final h3

lemma lem_YinD :
  ∀ t : ℝ, |t| > 3 →
    Yt t (deltaz_t t) ⊆ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t) := by
  intro t ht z hz
  rcases hz with ⟨hzero, habs⟩
  have hdist : dist z (1 - deltaz_t t + t * Complex.I) ≤ 2 * deltaz_t t := by
    simpa [Complex.dist_eq] using habs
  exact Metric.mem_closedBall.mpr hdist

theorem lem_rhoYzero (t : ℝ) (δ : ℝ) (ρ_1 : ℂ) (h_rho_1_in_Yt : ρ_1 ∈ Yt t δ) :
    riemannZeta ρ_1 = 0 := by

  unfold Yt at h_rho_1_in_Yt

  exact h_rho_1_in_Yt.1

theorem lem_absReabs (w : ℂ) : |w.re| ≤ ‖w‖ := by
  exact Complex.abs_re_le_norm w

theorem lem_zRe (t : ℝ) (δ : ℝ) (z : ℂ) : |(z - (1 - δ + t * Complex.I)).re| ≤ ‖(z - (1 - δ + t * Complex.I))‖ := by
  apply lem_absReabs

theorem lem_zRe2 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |(z - (1 - δ + t * Complex.I)).re| ≤ 2 * δ := by
  have h1 : |(z - (1 - δ + t * Complex.I)).re| ≤ ‖(z - (1 - δ + t * Complex.I))‖ := lem_zRe t δ z
  exact le_trans h1 h_le

theorem lem_Rezit (t : ℝ) (δ : ℝ) (z : ℂ) :
    (z - (1 - δ + t * Complex.I)).re = z.re - (1 - δ) := by
  rw [Complex.sub_re]

  rw [Complex.add_re]

  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]

  rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]

  simp

theorem lem_zRe3 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |z.re - (1 - δ)| ≤ 2 * δ := by

  have h1 : |(z - (1 - δ + t * Complex.I)).re| ≤ 2 * δ :=
    lem_zRe2 t δ z h_le

  have hRe : (z - (1 - δ + t * Complex.I)).re = z.re - (1 - δ) :=
    lem_Rezit t δ z
  simpa [hRe] using h1

theorem lem_negleabs (a : ℝ) (b : ℝ) (h_abs : |a| ≤ b) : a ≥ -b := by
  rw [abs_le] at h_abs
  exact h_abs.1

theorem lem_absrez1d (δ : ℝ) (z : ℂ)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re - (1 - δ) ≥ - (2 * δ) := by
  exact lem_negleabs (z.re - (1 - δ)) (2 * δ) h_le

theorem lem_absrez1d2 (δ : ℝ) (z : ℂ)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re ≥ 1 - 3 * δ := by

  have hneg : z.re - (1 - δ) ≥ - (2 * δ) :=
    lem_absrez1d δ z h_le

  have : z.re ≥ 1 - δ - 2 * δ := by linarith

  convert this using 1
  ring
theorem lem_absrez1d3 (δ : ℝ) (z : ℂ) (hδ : δ > 0)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re > 1 - 4 * δ := by
  have h1 : z.re ≥ 1 - 3 * δ := lem_absrez1d2 δ z h_le
  linarith [h1, hδ]

theorem lem_zRe4 (t : ℝ) (δ : ℝ) (hδ : δ > 0) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    z.re > 1 - 4 * δ := by
  have h1 : |z.re - (1 - δ)| ≤ 2 * δ := lem_zRe3 t δ z h_le
  exact lem_absrez1d3 δ z hδ h1

lemma riemannZeta_no_zeros_left_halfplane_off_real_axis (s : ℂ) (h_re : s.re ≤ 0) (h_im : s.im ≠ 0) : riemannZeta s ≠ 0 := by

  intro h_zero

  have hs_not_neg_nat : ∀ n : ℕ, s ≠ -n := by
    intro n h_eq

    have : s.im = 0 := by
      rw [h_eq]
      rw [Complex.neg_im]
      simp
    exact h_im this

  have hs_not_one : s ≠ 1 := by
    intro h_eq

    have : s.re = 1 := by
      rw [h_eq]
      exact Complex.one_re
    linarith [h_re, this]

  have functional_eq := riemannZeta_one_sub hs_not_neg_nat hs_not_one

  rw [h_zero] at functional_eq
  simp at functional_eq

  have h1s_re_ge_1 : (1 - s).re ≥ 1 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [h_re]

  have h1s_nonzero : riemannZeta (1 - s) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    exact h1s_re_ge_1

  exact h1s_nonzero functional_eq

lemma lem_Imzit (t : ℝ) (δ : ℝ) (z : ℂ) :
    (z - (1 - δ + t * Complex.I)).im = z.im - t := by
  have him : (1 - δ + t * Complex.I).im = t := by
    simp [Complex.add_im, Complex.mul_im]
  simp [Complex.sub_im, him]

lemma lem_zIm2 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |(z - (1 - δ + t * Complex.I)).im| ≤ 2 * δ := by
  have : |(z - (1 - δ + t * Complex.I)).im| ≤ ‖(z - (1 - δ + t * Complex.I))‖ :=
    Complex.abs_im_le_norm (z - (1 - δ + t * Complex.I))
  exact le_trans this h_le

lemma lem_zIm3 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |z.im - t| ≤ 2 * δ := by
  have h1 : |(z - (1 - δ + t * Complex.I)).im| ≤ 2 * δ :=
    lem_zIm2 t δ z h_le
  have him : (z - (1 - δ + t * Complex.I)).im = z.im - t :=
    lem_Imzit t δ z
  simpa [him] using h1

lemma abs_le_add_of_abs_sub_le {a b ε : ℝ} (h : |a - b| ≤ ε) :
  |a| ≤ |b| + ε := by
  calc
    |a| = |b + (a - b)| := by
      simp [sub_eq_add_neg, add_left_comm]
    _ ≤ |b| + |a - b| := by
      simpa [sub_eq_add_neg] using! abs_add_le b (a - b)
    _ ≤ |b| + ε := by
      exact add_le_add_right h _

lemma log_add_lt_log_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  Real.log (x + y) < Real.log x + y / x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hxy_pos : 0 < x + y := add_pos hx hy
  have hxy_ne : x + y ≠ 0 := ne_of_gt hxy_pos
  have hy_div_pos : 0 < y / x := div_pos hy hx
  have hdiv_eq : (x + y) / x = 1 + y / x := by
    have : (x + y) / x = x / x + y / x := by simp [add_div]
    simpa [div_self hxne] using this
  have hgt1 : 1 < (x + y) / x := by
    have : 1 < 1 + y / x := by linarith [hy_div_pos]
    simpa [hdiv_eq] using this
  have hposu : 0 < (x + y) / x := lt_trans zero_lt_one hgt1
  have hne1 : (x + y) / x ≠ 1 := ne_of_gt hgt1
  have hloglt : Real.log ((x + y) / x) < (x + y) / x - 1 :=
    Real.log_lt_sub_one_of_pos hposu hne1
  have hrhs : (x + y) / x - 1 = y / x := by
    have : (1 + y / x) - 1 = y / x := by
      simp
    simp [hdiv_eq]
  have hldiv : Real.log ((x + y) / x) = Real.log (x + y) - Real.log x :=
    Real.log_div hxy_ne hxne
  have hcore : Real.log (x + y) - Real.log x < y / x := by
    simpa [hldiv, hrhs] using hloglt
  have := add_lt_add_left hcore (Real.log x)
  simpa [sub_add_cancel, add_comm, add_left_comm, add_assoc] using this

lemma abs_le_add_of_abs_sub_le' {a b ε : ℝ} (h : |a - b| ≤ ε) :
  |a| ≤ |b| + ε := by
  calc
    |a| = |b + (a - b)| := by
      simp [sub_eq_add_neg, add_left_comm]
    _ ≤ |b| + |a - b| := by
      simpa [sub_eq_add_neg] using! abs_add_le b (a - b)
    _ ≤ |b| + ε := by
      exact add_le_add_right h _

lemma delta_half_eq (c t : ℝ) :
  ((c / 2) / Real.log (|t| + 2)) / 2 = (c / 4) / Real.log (|t| + 2) := by

  have hx :
      ((c * (1 / 2)) * ((Real.log (|t| + 2))⁻¹)) * (1 / 2)
        = (c * (1 / 4)) * ((Real.log (|t| + 2))⁻¹) := by
    ring
  simpa [div_eq_mul_inv] using hx

lemma log_abs_im_le (t t1 δ : ℝ) (h : |t1 - t| ≤ δ) :
  Real.log (|t1| + 2) ≤ Real.log (|t| + 2) + δ / (|t| + 2) := by

  have hx1pos : 0 < |t1| + 2 := by
    have : (0 : ℝ) ≤ |t1| := abs_nonneg t1
    linarith
  have hxpos : 0 < |t| + 2 := by
    have : (0 : ℝ) ≤ |t| := abs_nonneg t
    linarith
  have hxnonneg : 0 ≤ |t| + 2 := le_of_lt hxpos

  have habs : |t1| ≤ |t| + |t1 - t| := by
    have htri : |(t1 - t) + t| ≤ |t1 - t| + |t| := abs_add_le (t1 - t) t
    simpa [sub_add_cancel, add_comm] using htri

  have hxy : |t1| + 2 ≤ (|t| + 2) + |t1 - t| := by
    have := add_le_add_left habs 2
    simpa [add_comm, add_left_comm, add_assoc] using this

  have hlog1 : Real.log (|t1| + 2) ≤ Real.log ((|t| + 2) + |t1 - t|) :=
    Real.log_le_log hx1pos hxy

  have hy_nonneg : 0 ≤ |t1 - t| := abs_nonneg (t1 - t)
  have hlog2 : Real.log ((|t| + 2) + |t1 - t|)
      ≤ Real.log (|t| + 2) + |t1 - t| / (|t| + 2) := by
    by_cases hpos :  0 < |t1 - t|
    · exact le_of_lt (log_add_lt_log_add_div hxpos hpos)
    · have heq : |t1 - t| = 0 := le_antisymm (le_of_not_gt hpos) hy_nonneg
      have : Real.log (|t| + 2) ≤ Real.log (|t| + 2) := le_rfl
      simp [heq]

  have hdiv : |t1 - t| / (|t| + 2) ≤ δ / (|t| + 2) :=
    div_le_div_of_nonneg_right h hxnonneg
  have hadd := add_le_add_right hdiv (Real.log (|t| + 2))
  exact le_trans (le_trans hlog1 hlog2) hadd

lemma combine_re_bounds_to_c_over_log_le {ρre c δ L1 : ℝ}
  (h_ge : ρre ≥ 1 - (3 / 2) * δ) (h_le : ρre ≤ 1 - c / L1) :
  c / L1 ≤ (3 / 2) * δ := by

  have h : 1 - (3 / 2) * δ ≤ 1 - c / L1 := le_trans h_ge h_le

  have h' := sub_le_sub_right h (1 : ℝ)

  have h'' : -((3 / 2) * δ) ≤ -(c / L1) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'

  simpa using (neg_le_neg_iff.mp h'')

lemma core_contradiction2 {L t c δ : ℝ}
  (hLpos : 0 < L) (hpos : 0 < |t| + 2)
  (hδ : δ = (c / 2) / L)
  (h : L ≤ (3 / 2) * δ / (|t| + 2)) :
  L ^ 2 * (|t| + 2) ≤ 3 * c / 4 := by

  have h1' := (mul_le_mul_of_nonneg_right h (le_of_lt hpos))

  have hbne : (|t| + 2) ≠ 0 := ne_of_gt hpos
  have rhs_eq : ((3 / 2) * δ / (|t| + 2)) * (|t| + 2) = (3 / 2) * δ := by
    calc
      ((3 / 2) * δ / (|t| + 2)) * (|t| + 2)
          = ((3 / 2) * δ) * ((1 / (|t| + 2)) * (|t| + 2)) := by
            simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      _ = ((3 / 2) * δ) * 1 := by
            simp [hbne]
      _ = (3 / 2) * δ := by
            ring
  have h1 : L * (|t| + 2) ≤ (3 / 2) * δ := by
    simpa [rhs_eq] using h1'

  have h2 := (mul_le_mul_of_nonneg_left h1 (le_of_lt hLpos))
  have h3 : L ^ 2 * (|t| + 2) ≤ (3 / 2) * (δ * L) := by
    simpa [pow_two, mul_left_comm, mul_assoc, mul_comm] using h2

  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hδL : δ * L = c / 2 := by
    calc
      δ * L = ((c / 2) / L) * L := by simp [hδ]
      _ = (c / 2) * ((L⁻¹) * L) := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      _ = (c / 2) * 1 := by
        simp [hLne]
      _ = c / 2 := by simp
  have h4 : L ^ 2 * (|t| + 2) ≤ (3 / 2) * (c / 2) := by
    simpa [hδL] using h3

  have h5 : (3 / 2 : ℝ) * (c / 2) = 3 * c / 4 := by
    ring
  simpa [h5] using h4

lemma abs_lower_bound_sub (x y : ℝ) : |x| ≥ |y| - |x - y| := by

  have h' : |y| ≤ |x| + |y - x| := by
    have htriv : |y - x| ≤ |y - x| := le_rfl
    simpa [sub_eq_add_neg] using
      (abs_le_add_of_abs_sub_le' (a := y) (b := x) (ε := |y - x|) htriv)

  have h1 : |y| ≤ |x| + |x - y| := by simpa [abs_sub_comm] using h'

  simpa [ge_iff_le] using (sub_le_iff_le_add).2 h1

lemma abs_im_ge_T0_from_close {t : ℝ} {ρ : ℂ} {δ T0 : ℝ}
  (hclose : |ρ.im - t| ≤ 2 * δ) (hineq : |t| - 2 * δ ≥ T0) :
  T0 ≤ |ρ.im| := by
  have h1 : |ρ.im| ≥ |t| - |ρ.im - t| := by
    simpa [sub_eq_add_neg, abs_sub_comm] using (abs_lower_bound_sub ρ.im t)
  have : |ρ.im| ≥ |t| - 2 * δ := by
    exact ge_trans h1 (by

      gcongr)
  exact le_trans hineq this

lemma lem_Kzetaempty :
  ∀ t : ℝ, |t| > 3 →
    Yt t (deltaz_t t) = ∅ := by
  intro t ht

  rw [Set.eq_empty_iff_forall_notMem]
  intro ρ_1 h_mem

  have h_zero : riemannZeta ρ_1 = 0 := lem_rhoYzero t (deltaz_t t) ρ_1 h_mem

  have h_norm : ‖ρ_1 - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    exact h_mem.2

  have h_im_bound : |ρ_1.im - t| ≤ 2 * deltaz_t t := by
    exact lem_zIm3 t (deltaz_t t) ρ_1 h_norm

  have h_delta_small : deltaz_t t < 1/9 := by
    have h_bounds := lem_delta19
    exact (h_bounds.2 t (by linarith [ht])).2

  have h_im_large : 2 < |ρ_1.im| := by

    have h_tri : |ρ_1.im| ≥ |t| - |ρ_1.im - t| := by
      exact abs_lower_bound_sub ρ_1.im t
    have h_bound : |ρ_1.im| ≥ |t| - 2 * deltaz_t t := by
      exact ge_trans h_tri (by gcongr)
    have h_small_delta : 2 * deltaz_t t < 2/9 := by
      linarith [h_delta_small]
    have h_final : |t| - 2 * deltaz_t t > 3 - 2/9 := by
      linarith [ht, h_small_delta]
    have h_gt_2 : 3 - 2/9 > 2 := by norm_num
    linarith [h_bound, h_final, h_gt_2]

  have h_in_ball : ρ_1 ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t) := by
    exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using! h_norm)

  have h_re_bound : ρ_1.re ≥ 1 - 6 * deltaz ρ_1 := by
    exact lem_DRez6dz t ht ρ_1 h_in_ball

  have h_delta_pos : 0 < deltaz ρ_1 := by
    have h_bounds := lem_delta19
    exact (h_bounds.1 ρ_1 (by linarith [h_im_large])).1

  have h_re_strict : ρ_1.re > 1 - 9 * deltaz ρ_1 := by
    linarith [h_re_bound, h_delta_pos]

  have h_nonzero : riemannZeta ρ_1 ≠ 0 := by
    exact lem_ZFRdelta ρ_1 h_im_large h_re_strict

  exact h_nonzero h_zero

lemma Yt_subset_closedBall (t : ℝ) (δ : ℝ) :
    Yt t δ ⊆ Metric.closedBall (1 - δ + t * Complex.I) (2 * δ) := by

  intro ρ_1 hρ_1

  unfold Yt at hρ_1

  obtain ⟨_, h_abs⟩ := hρ_1

  rw [Metric.mem_closedBall]

  rw [Complex.dist_eq]

  exact h_abs

lemma Yt_finite (t : ℝ) (δ : ℝ) : (Yt t δ).Finite := by

  have h_subset := Yt_subset_closedBall t δ

  let K := Metric.closedBall (1 - δ + t * Complex.I) (2 * δ)
  have h_compact : IsCompact K := closedBall_compact_complex (1 - δ + t * Complex.I) (2 * δ)

  have h_zeros_finite := riemannZeta_zeros_finite_of_compact K h_compact

  have h_sub : Yt t δ ⊆ {z ∈ K | riemannZeta z = 0} := by
    intro ρ hρ

    constructor
    ·
      exact h_subset hρ
    ·
      unfold Yt at hρ
      exact hρ.1

  exact Set.Finite.subset h_zeros_finite h_sub

lemma lem_sumempty (g : ℂ → ℂ) : (∑ s ∈ (∅ : Finset ℂ), g s) = 0 := by
  rfl

lemma lem_Ksumempty :
  ∀ t : ℝ, |t| > 3 →
    (∑ ρ_1 ∈ (Yt_finite t (deltaz_t t)).toFinset, ((analyticOrderAt riemannZeta ρ_1).toNat : ℂ) / (1 - (deltaz_t t) + t * Complex.I - ρ_1)) = 0 := by
  intro t ht

  have h_empty : Yt t (deltaz_t t) = ∅ := lem_Kzetaempty t ht

  have h_finset_empty : (Yt_finite t (deltaz_t t)).toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]
    exact h_empty

  rw [h_finset_empty]
  exact lem_sumempty _

lemma norm_div_cast_vonMangoldt (s : ℂ) :
  (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
  = (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
  funext n
  simp [Complex.norm_real, Real.norm_eq_abs]

lemma arith_summable_vonMangoldt_norm_rw {s : ℂ} :
  Summable (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
  ↔ Summable (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
  classical
  have hfun :
      (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
        = (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
    funext n
    simp [Complex.norm_real, div_eq_mul_inv]
  simp

lemma lem_norm_cpow_nat (n : ℕ) (s : ℂ) (hn : 1 ≤ n) : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hpos : 0 < (n : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hn)
  simpa using (Complex.norm_cpow_eq_rpow_re_of_pos (x := (n : ℝ)) hpos s)

lemma lem_vonMangoldt_nonneg (n : ℕ) : 0 ≤ (ArithmeticFunction.vonMangoldt n) := by
  simp

lemma lem_term_real_nonneg (n : ℕ) (σ : ℝ) (_hσ : 1 < σ) : ∃ r ≥ (0:ℝ), ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r : ℂ) := by

  let r : ℝ := (ArithmeticFunction.vonMangoldt n) / ((n : ℝ) ^ σ)
  refine ⟨r, ?_, ?_⟩
  ·
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_nonneg : 0 ≤ (n : ℝ) ^ σ := by
      simpa using (Real.rpow_nonneg hbase_nonneg σ)

    have hv_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt n) := by
      simp
    have : 0 ≤ (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ σ)⁻¹ :=
      mul_nonneg hv_nonneg (inv_nonneg.mpr hden_nonneg)
    simpa [r, div_eq_mul_inv] using this
  ·
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_eq : (((n : ℝ) ^ σ : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      simpa using (Complex.ofReal_cpow (x := (n : ℝ)) (hx := hbase_nonneg) (y := σ))
    calc
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ)))
          = ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
              simp [hden_eq.symm]
      _ = (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) : ℝ) := by
              simp
      _ = (r : ℂ) := by rfl

lemma lem_tsum_norm_vonMangoldt_depends_on_Re (s : ℂ) (σ : ℝ) (hσ : σ = s.re) (_hs : 1 < s.re) :
  (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖) =
  (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  classical

  have hfun : (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
            = (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
    funext n
    by_cases h0 : n = 0
    ·
      subst h0
      simp [ArithmeticFunction.vonMangoldt]
      simp only [ite_eq_right (not_isPrimePow_zero (R := ℕ)), abs_zero, zero_div]
    ·
      have hn0C : (n : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.cast_ne_zero.mpr h0)
      have harg : Complex.arg (n : ℂ) = 0 := by
        have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        simp

      have hden_s : ‖(n : ℂ) ^ s‖ = ‖(n : ℂ)‖ ^ s.re := by

        simpa [harg, Real.exp_zero, div_one] using
          (Complex.norm_cpow_of_ne_zero (z := (n : ℂ)) (w := s) hn0C)
      have hden_σ : ‖(n : ℂ) ^ (σ : ℂ)‖ = ‖(n : ℂ)‖ ^ σ := by
        simp

      simp [hden_s, hσ]

  have htsum := congrArg (fun f : ℕ → ℝ => (∑' n, f n)) hfun
  simpa using htsum

lemma helper_LSeries_vonMangoldt_tsum (σ : ℝ) (hσ : 1 < σ) :
  (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) =
  - deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have h0 : ((fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) 0) = 0 := by simp
  simpa [LSeries, LSeries.term_def₀ (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) h0,
        Complex.cpow_neg, div_eq_mul_inv] using
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (σ : ℂ)) hs)

lemma summable_ofReal_iff {f : ℕ → ℝ} : Summable (fun n => (f n : ℂ)) ↔ Summable f := by
  simp

lemma helper_summable_of_summable_norm {u : ℕ → ℂ}
  (h : Summable (fun n => ‖u n‖)) : Summable u := by
  simpa using (Summable.of_norm (f := u) h)

lemma helper_norm_tsum_eq_tsum_norm_of_nonneg_real {u : ℕ → ℂ} {r : ℕ → ℝ}
  (h : ∀ n, u n = (r n : ℂ)) (hr : ∀ n, 0 ≤ r n) (_hu : Summable u) :
  ‖(∑' n, u n)‖ = ∑' n, ‖u n‖ := by
  classical

  have hsum_eq_ofReal : (∑' n, (r n : ℂ)) = ((∑' n, r n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_tsum r).symm
  have hrewrite_u : ‖∑' n, u n‖ = ‖∑' n, (r n : ℂ)‖ := by
    have hfun : u = (fun n => (r n : ℂ)) := funext h
    simp [hfun]
  have hnorm_abs : ‖((∑' n, r n : ℝ) : ℂ)‖ = |∑' n, r n| := by
    simp [Real.norm_eq_abs]

  have hLHS : ‖∑' n, u n‖ = |∑' n, r n| := by
    simp [hrewrite_u, hsum_eq_ofReal]

  have hsum_nonneg : 0 ≤ ∑' n, r n := tsum_nonneg hr
  have habs_sum : |∑' n, r n| = ∑' n, r n := abs_of_nonneg hsum_nonneg

  have hfunEq : (fun n => ‖u n‖) = (fun n => ‖(r n : ℂ)‖) := by
    funext n; simp [h n]
  have hfunEq2 : (fun n => ‖(r n : ℂ)‖) = (fun n => r n) := by
    funext n
    have : ‖(r n : ℂ)‖ = ‖r n‖ := by simp
    have : ‖r n‖ = |r n| := by simp
    have : |r n| = r n := abs_of_nonneg (hr n)
    simp [this]
  have hsum_norms1 : (∑' n, ‖u n‖) = ∑' n, ‖(r n : ℂ)‖ :=
    congrArg (fun f : ℕ → ℝ => ∑' n, f n) hfunEq
  have hsum_norms2 : (∑' n, ‖(r n : ℂ)‖) = ∑' n, r n :=
    congrArg (fun f : ℕ → ℝ => ∑' n, f n) hfunEq2
  have hRHS : (∑' n, ‖u n‖) = ∑' n, r n := hsum_norms1.trans hsum_norms2

  calc
    ‖(∑' n, u n)‖ = |∑' n, r n| := hLHS
    _ = ∑' n, r n := habs_sum
    _ = ∑' n, ‖u n‖ := by simp [hRHS]

lemma lem_norm_logDeriv_le_tsum (s : ℂ) (hs : 1 < s.re) :
  ‖deriv riemannZeta s / riemannZeta s‖ ≤ ∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)‖ := by
  classical

  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

  have hsum_term : Summable (fun n : ℕ => LSeries.term f s n) := by
    simpa [f] using! (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs)

  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term f s n‖) :=
    (summable_norm_iff).mpr hsum_term

  have hEq : (∑' n : ℕ, LSeries.term f s n) = - deriv riemannZeta s / riemannZeta s := by
    simpa [f] using! (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs)

  have hpoint : (fun n : ℕ => ‖LSeries.term f s n‖)
                = (fun n : ℕ => ‖f n / ((n : ℂ) ^ s)‖) := by
    funext n
    by_cases h0 : n = 0
    ·
      subst h0

      have hf0r : ArithmeticFunction.vonMangoldt 0 = 0 := by
        simp
      have hf0 : f 0 = 0 := by simp [f, hf0r]
      simp [LSeries.term, f, hf0]
    ·
      simp [LSeries.term, f, h0]

  calc
    ‖deriv riemannZeta s / riemannZeta s‖
        = ‖- deriv riemannZeta s / riemannZeta s‖ := by simp [norm_neg]
    _ = ‖∑' n : ℕ, LSeries.term f s n‖ := by simp [hEq]
    _ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ :=
          norm_tsum_le_tsum_norm (f := fun n : ℕ => LSeries.term f s n) hsum_norm
    _ = ∑' n : ℕ, ‖f n / ((n : ℂ) ^ s)‖ := by simp [hpoint]
    _ = ∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)‖ := rfl

lemma lem_tsum_norm_vonMangoldt_depends_on_Re_cast (s : ℂ) (σ : ℝ)
  (hσ : σ = s.re) (hs : 1 < s.re) :
  (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ s)‖)
    = (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖) := by

  have hre_ne_zero : s.re ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hσ_ne_zero : σ ≠ 0 := by
    have : 0 < σ := by simpa [hσ] using (lt_trans zero_lt_one hs)
    exact ne_of_gt this

  have hterm : (fun n : ℕ => ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ s)‖)
      = (fun n : ℕ => ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖) := by
    funext n

    have hden_s : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
      Complex.norm_natCast_cpow_of_re_ne_zero n hre_ne_zero
    have hden_σ : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ (σ : ℂ).re :=
      Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa [Complex.ofReal_re] using hσ_ne_zero)
    calc
      ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ s)‖
          = ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ / ‖(n : ℂ) ^ s‖ := by simp
      _ = |ArithmeticFunction.vonMangoldt n| / ((n : ℝ) ^ s.re) := by
            simp [hden_s, Complex.norm_real]
      _ = |ArithmeticFunction.vonMangoldt n| / ((n : ℝ) ^ σ) := by simp [hσ]
      _ = ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ / ‖(n : ℂ) ^ (σ : ℂ)‖ := by
            simp [hden_σ, Complex.ofReal_re, Complex.norm_real]
      _ = ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖ := by simp
  simpa using congrArg (fun f : ℕ → ℝ => ∑' n, f n) hterm

lemma helper_norm_neg_logDeriv_eq_tsum_norm (σ : ℝ) (hσ : 1 < σ) :
  ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ =
    (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  classical

  let s : ℂ := (σ : ℂ)

  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

  let u : ℕ → ℂ := fun n => LSeries.term f s n

  have hs_re : 1 < s.re := by simpa using! hσ
  have hsum_term : Summable (fun n : ℕ => LSeries.term f s n) := by
    simpa [f] using! (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs_re)

  have hsum_u : Summable u := hsum_term

  have hL_eq : (∑' n : ℕ, LSeries.term f s n) = - deriv riemannZeta s / riemannZeta s :=
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs_re)
  have hsum_eq : (∑' n, u n) = - deriv riemannZeta s / riemannZeta s := by
    simpa [u] using hL_eq

  have hterm_as_div : ∀ n,
      u n = ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) := by
    intro n; by_cases h0 : n = 0
    ·
      subst h0; simp [u, LSeries.term, f, s]
    ·
      simp [u, LSeries.term, f, s, h0]

  let r : ℕ → ℝ := fun n => Classical.choose (lem_term_real_nonneg n σ hσ)
  have hr_nonneg : ∀ n, 0 ≤ r n := by
    intro n; exact (Classical.choose_spec (lem_term_real_nonneg n σ hσ)).1
  have hr_cast : ∀ n,
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r n : ℂ) := by
    intro n; exact (Classical.choose_spec (lem_term_real_nonneg n σ hσ)).2
  have hr_eq' : ∀ n, u n = (r n : ℂ) := by
    intro n; simpa [hterm_as_div n] using (hr_cast n)

  have hsum_rc : Summable (fun n => (r n : ℂ)) := by
    simpa [u, hr_eq'] using hsum_u
  have hsum_r : Summable r := (Complex.summable_ofReal).1 hsum_rc

  have hsum_u_as_real : (∑' n, u n) = ((∑' n, r n) : ℝ) := by
    have hru : (fun n => (r n : ℂ)) = u := by
      funext n; symm; exact hr_eq' n
    have := (Complex.ofReal_tsum (L := SummationFilter.unconditional ℕ) (f := r))

    simpa [hru] using this.symm

  have hpoint_norm : (fun n : ℕ => ‖u n‖)
        = (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
    funext n; by_cases h0 : n = 0
    · subst h0; simp [u, LSeries.term, f, s]
    · simp [u, LSeries.term, f, s, h0]
  have hnorm_fun : (fun n : ℕ => ‖u n‖) = r := by
    funext n; simp [hr_eq' n, Complex.norm_real, abs_of_nonneg (hr_nonneg n)]
  have hsum_norm : Summable (fun n : ℕ => ‖u n‖) := by
    simpa [hnorm_fun] using hsum_r

  have hineq : ‖∑' n, u n‖ ≤ ∑' n, ‖u n‖ :=
    norm_tsum_le_tsum_norm (f := u) hsum_norm

  set S : ℝ := ∑' n, r n
  have hS_le : ‖((S : ℝ) : ℂ)‖ ≤ S := by
    simpa [S, hsum_u_as_real, hnorm_fun] using hineq

  have hS_nonneg : 0 ≤ S := by
    have habs_le : |S| ≤ S := by simpa [Complex.norm_real] using hS_le
    exact (abs_nonneg S).trans habs_le

  have h_left : ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖
      = ‖∑' n, u n‖ := by
    have : - deriv riemannZeta s / riemannZeta s = ∑' n, u n := by simpa [hsum_u_as_real] using hsum_eq.symm
    simp [s, this]
  have h_mid : ‖∑' n, u n‖ = S := by

    have : ‖((S : ℝ) : ℂ)‖ = S := by simp [Complex.norm_real, abs_of_nonneg hS_nonneg]
    simpa [S, hsum_u_as_real] using this
  have h_right : (∑' n : ℕ, ‖u n‖) = S := by simp [S, hnorm_fun]

  calc
    ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖
        = ‖∑' n, u n‖ := h_left
    _ = S := h_mid
    _ = (∑' n : ℕ, ‖u n‖) := h_right.symm
    _ = (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
          simp [hpoint_norm]

theorem lem_zetacenterbd :
  ∀ t : ℝ,
    ∀ σ : ℝ,
      σ ≥ 3/2 →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤
      ‖deriv riemannZeta σ / riemannZeta σ‖ := by
  intro t σ hσge

  set s : ℂ := Complex.mk σ t

  have hs : 1 < s.re := by
    have : (1 : ℝ) < (3 / 2 : ℝ) := by norm_num
    exact lt_of_lt_of_le this hσge
  have hσgt1 : 1 < σ := by
    have : (1 : ℝ) < (3 / 2 : ℝ) := by norm_num
    exact lt_of_lt_of_le this hσge

  have h_le_sum := lem_norm_logDeriv_le_tsum s hs
  have h1 : ‖deriv riemannZeta s / riemannZeta s‖ ≤
      (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ s‖) := by
    simpa [norm_div, Complex.norm_real] using h_le_sum

  have h_dep :
      (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ s)‖)
        = (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖) := by

    have hre : σ = s.re := by simp [s]
    simpa using (lem_tsum_norm_vonMangoldt_depends_on_Re_cast s σ hre hs)
  have h_dep_ratio :
      (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ s‖)
        = (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ (σ : ℂ)‖) := by
    simpa [norm_div, Complex.norm_real] using h_dep

  have h_sum_eq_norm :
      ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖
        = (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖) :=
    helper_norm_neg_logDeriv_eq_tsum_norm σ hσgt1
  have h_sum_eq_norm_ratio :
      (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ (σ : ℂ)‖)
        = ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    simpa [norm_div, Complex.norm_real] using h_sum_eq_norm.symm

  have h_main : ‖deriv riemannZeta s / riemannZeta s‖ ≤ ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    calc
      ‖deriv riemannZeta s / riemannZeta s‖
          ≤ (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ s‖) := h1
      _ = (∑' n : ℕ, |ArithmeticFunction.vonMangoldt n| / ‖(n : ℂ) ^ (σ : ℂ)‖) := h_dep_ratio
      _ = ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := h_sum_eq_norm_ratio

  simpa [s, norm_neg] using h_main

lemma lem_logDerivZetalogt32 :
  ∃ C : ℝ, C > 1 ∧
  ∀ t : ℝ, |t| > 3 →
    ∀ σ : ℝ,
      σ ≥ 3/2 →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤ C := by

  obtain ⟨C0, hC0_gt1, hC0_bound⟩ := Z0bound_const

  refine ⟨C0 + 2, by linarith, ?_⟩
  intro t ht σ hσ

  have h_center := lem_zetacenterbd t σ hσ

  set δ : ℝ := σ - 1
  have hδ_pos : 0 < δ := by linarith [hσ]
  have hδ_ge_half : (1 / 2 : ℝ) ≤ δ := by linarith [hσ]

  have hZ0 := hC0_bound δ hδ_pos

  have h_tri : ‖-logDerivZeta ((1 : ℂ) + δ)‖ ≤
      ‖-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ + ‖(1 / (δ : ℂ))‖ := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (norm_add_le (-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))) (1 / (δ : ℂ)))

  have h_norm_div_le_two : ‖(1 / (δ : ℂ))‖ ≤ 2 := by

    have hnorm_div : ‖(1 : ℂ) / (δ : ℂ)‖ = ‖(1 : ℂ)‖ / ‖(δ : ℂ)‖ := by
      simp
    have hnorm_ofReal : ‖(δ : ℂ)‖ = |δ| := by
      simp

    have h_abs_ge : (1 / 2 : ℝ) ≤ |δ| := by
      have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
      simpa [abs_of_nonneg hδ_nonneg] using hδ_ge_half
    have hhalfpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hone_div_abs_le_two : 1 / |δ| ≤ 2 := by
      simpa using (one_div_le_one_div_of_le hhalfpos h_abs_ge)

    have : 1 / ‖(δ : ℂ)‖ ≤ 2 := by simpa [hnorm_ofReal] using hone_div_abs_le_two

    have hnorm_div' : ‖(1 / (δ : ℂ))‖ = 1 / ‖(δ : ℂ)‖ := by
      simp
    simpa [hnorm_div'] using this

  have h_real_axis_bound : ‖logDerivZeta ((1 : ℂ) + δ)‖ ≤ C0 + 2 := by
    have h1 : ‖-logDerivZeta ((1 : ℂ) + δ)‖ ≤ C0 + ‖(1 / (δ : ℂ))‖ :=
      le_trans h_tri (add_le_add_left hZ0 _)
    have h2 : ‖-logDerivZeta ((1 : ℂ) + δ)‖ ≤ C0 + 2 :=
      le_trans h1 (add_le_add_right h_norm_div_le_two _)
    simpa [norm_neg] using h2

  have hσ_real : (1 : ℝ) + δ = σ := by
    simp [δ, sub_eq_add_neg, add_left_comm]
  have hσ_eq : (1 : ℂ) + δ = (σ : ℂ) := by
    have : ((1 + δ : ℝ) : ℂ) = (σ : ℂ) := by simpa using congrArg Complex.ofReal hσ_real
    simpa [Complex.ofReal_add] using this
  have hR_bound : ‖deriv riemannZeta σ / riemannZeta σ‖ ≤ C0 + 2 := by

    simpa [logDerivZeta, hσ_eq] using h_real_axis_bound

  exact le_trans h_center hR_bound

theorem thm_final_result :
  ∃ A : ℝ, A > 0 ∧ A < 1 ∧
  ∃ C : ℝ, C > 1 ∧
  ∀ t : ℝ, |t| > 3 →
    ∀ σ : ℝ,
      σ ≥ 1 - A / Real.log (abs t + 2) →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤ C * (Real.log (abs t)) ^ 2 := by

  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem_logDerivZetalogt0
  obtain ⟨C₃₂, hC₃₂_pos, hC₃₂⟩ := lem_logDerivZetalogt32

  use zerofree_constant / 20

  constructor
  ·
    apply div_pos zerofree_constant_pos
    norm_num

  constructor
  ·
    rw [div_lt_one (by norm_num : (0 : ℝ) < 20)]

    have h1 : zerofree_constant < 1 := zerofree_constant_lt_one
    linarith

  use max C₀ C₃₂

  constructor
  ·
    exact lt_max_of_lt_left hC₀_pos

  ·
    intro t ht σ hσ

    have h_eq : zerofree_constant / 20 / Real.log (abs t + 2) = deltaz_t t := by
      unfold deltaz_t deltaz
      simp

    have hσ' : σ ≥ 1 - deltaz_t t := by
      rw [← h_eq]
      exact hσ

    by_cases h : σ ≥ 3/2
    ·
      have bound := hC₃₂ t ht σ h
      have hC_le : C₃₂ ≤ max C₀ C₃₂ := le_max_right _ _

      have hlog_ge_one : 1 ≤ Real.log (abs t) := by
        have h_ge : Real.exp 1 ≤ abs t := by

          have he_lt_3 : Real.exp 1 < 3 := lem_three_gt_e
          linarith [ht, abs_nonneg t]
        exact (Real.le_log_iff_exp_le (by linarith [abs_nonneg t])).2 h_ge
      have h_one_le_sq : 1 ≤ (Real.log (abs t)) ^ 2 := by
        have h_sq : (Real.log (abs t)) ^ 2 = Real.log (abs t) * Real.log (abs t) := by
          rw [pow_two]
        rw [h_sq]
        have h_mul : 1 * 1 ≤ Real.log (abs t) * Real.log (abs t) :=
          mul_self_le_mul_self (zero_le_one) hlog_ge_one
        simpa using h_mul
      have h_pos : 0 < C₃₂ := lt_trans zero_lt_one hC₃₂_pos
      calc ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖
        ≤ C₃₂ := bound
        _ = C₃₂ * 1 := by rw [mul_one]
        _ ≤ C₃₂ * (Real.log (abs t)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left h_one_le_sq (le_of_lt h_pos)
        _ ≤ max C₀ C₃₂ * (Real.log (abs t)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)

    ·
      push Not at h
      have h_conditions : 1 - deltaz_t t ≤ σ ∧ σ ≤ 3/2 ∧ t = t := by
        exact ⟨hσ', le_of_lt h, rfl⟩
      have bound := hC₀ t ht ⟨σ, t⟩ h_conditions
      have hC_le : C₀ ≤ max C₀ C₃₂ := le_max_left _ _
      calc ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖
        ≤ C₀ * Real.log |t| ^ 2 := bound
        _ ≤ max C₀ C₃₂ * Real.log |t| ^ 2 := by
          apply mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)

lemma ZetaZeroFree_p :
    ∃ (A : ℝ) (_ : A ∈ Set.Ioc 0 (1 / 2)),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Set.Ico (1 - A / Real.log |t| ^ 1) 1),
    riemannZeta (σ + t * Complex.I) ≠ 0 := by

  obtain ⟨c, hc_pos, hc_lt_one, hbound⟩ := zerofree

  let A0 : ℝ := min (1 / 2 : ℝ) (c / 2)
  let A : ℝ := min A0 ((1 / 4 : ℝ) * Real.log 3)
  have hA_pos : 0 < A := by
    have h1 : 0 < (1 / 2 : ℝ) := by norm_num
    have h2 : 0 < c / 2 := by
      have : 0 < (2 : ℝ) := by norm_num
      exact div_pos hc_pos this
    have hA0pos : 0 < A0 := lt_min_iff.mpr ⟨h1, h2⟩
    have hlog3pos : 0 < Real.log (3 : ℝ) :=
      (Real.log_pos_iff (by norm_num : (0 : ℝ) ≤ 3)).2 (by norm_num)
    have h3 : 0 < (1 / 4 : ℝ) * Real.log 3 := by
      exact mul_pos (by norm_num) hlog3pos
    exact lt_min_iff.mpr ⟨hA0pos, h3⟩
  have hA_le_half : A ≤ 1/2 := by
    have : A ≤ A0 := min_le_left _ _
    exact this.trans (min_le_left _ _)
  have hA_le_c2 : A ≤ c / 2 := by
    have : A ≤ A0 := min_le_left _ _
    exact this.trans (min_le_right _ _)
  have hA_le_log3quarter : A ≤ (1 / 4 : ℝ) * Real.log 3 := min_le_right _ _
  refine ⟨A, ?_, ?_⟩
  · exact ⟨hA_pos, hA_le_half⟩
  · intro σ t htgt3 hσI hzero

    set L := Real.log |t| with hLdef
    set Lp := Real.log (|t| + 2) with hLpdef
    have hpos_abs : 0 ≤ |t| := abs_nonneg t
    have hLpos : 0 < L := (Real.log_pos_iff hpos_abs).2 (lt_trans (by norm_num) htgt3)
    have hLp_pos_arg : 0 < |t| + 2 := by linarith
    have hLp_pos : 0 < Lp := (Real.log_pos_iff (le_of_lt hLp_pos_arg)).2 (by linarith)

    have hlog3_le_L : Real.log 3 ≤ L := by
      have h3pos : 0 < (3 : ℝ) := by norm_num
      have : (3 : ℝ) ≤ |t| := le_of_lt htgt3
      simpa [hLdef] using Real.log_le_log h3pos this

    have hquarter_ratio_le : ((1 / 4 : ℝ) * Real.log 3) / L ≤ (1 / 4 : ℝ) := by
      have h := div_le_div_of_nonneg_right hlog3_le_L (le_of_lt hLpos)
      have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/4)
      have hne : L ≠ 0 := ne_of_gt hLpos
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hne] using h'

    have hA_over_le_quarter : A / L ≤ (1 / 4 : ℝ) := by
      have := div_le_div_of_nonneg_right hA_le_log3quarter (le_of_lt hLpos)
      exact this.trans hquarter_ratio_le

    have hlow : 1 - A / L ≤ σ := by simpa [hLdef, pow_one] using hσI.1
    have hσ_ge_34 : (3 / 4 : ℝ) ≤ σ := by
      have : (3 / 4 : ℝ) ≤ 1 - A / L := by linarith
      exact this.trans hlow
    have hσ_pos : 0 < σ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < (3/4 : ℝ)) hσ_ge_34
    have hσ_lt_one : σ < 1 := hσI.2

    have hlog_lt : Lp < 2 * L := by
      have h1 : 0 < |t| - 2 := by linarith
      have h2 : 0 < |t| + 1 := by linarith
      have hprod_pos : 0 < (|t| - 2) * (|t| + 1) := mul_pos h1 h2
      have hpoly : |t| * |t| - (|t| + 2) = (|t| - 2) * (|t| + 1) := by ring
      have hlt : |t| + 2 < |t| * |t| := by
        calc
          |t| + 2 < |t| + 2 + (|t| - 2) * (|t| + 1) := by linarith [hprod_pos]
          _ = |t| * |t| := by rw [← hpoly]; ring
      have hposb : 0 < |t| + 2 := by linarith
      have hlog_lt' : Real.log (|t| + 2) < Real.log (|t| * |t|) := Real.log_lt_log hposb hlt
      have hlogmul : Real.log (|t| ^ 2) = 2 * Real.log |t| := Real.log_pow |t| 2
      calc
        Lp = Real.log (|t| + 2) := by simp [hLpdef]
        _ < Real.log (|t| * |t|) := hlog_lt'
        _ = Real.log (|t| ^ 2) := by simp [pow_two]
        _ = 2 * Real.log |t| := by simp
        _ = 2 * L := by simp [hLdef]

    have h_inv_comp : 1 / (2 * L) < 1 / Lp := one_div_lt_one_div_of_lt hLp_pos hlog_lt
    have hstep2 : (c / 2) / L < c / Lp := by
      have hcpos' : 0 < c := hc_pos
      have : c * (1 / (2 * L)) < c * (1 / Lp) := mul_lt_mul_of_pos_left h_inv_comp hcpos'
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this

    have hstep1 : A / L ≤ (c / 2) / L := by
      have := div_le_div_of_nonneg_right hA_le_c2 (le_of_lt hLpos)
      simpa [div_eq_mul_inv] using this
    have hstrict_div : A / L < c / Lp := lt_of_le_of_lt hstep1 hstep2

    have hσ_gt : 1 - c / Lp < σ := by
      have hneg' : - (c / Lp) < - (A / L) := by simpa [neg_div] using neg_lt_neg hstrict_div
      have : 1 - c / Lp < 1 - A / L := by simpa [sub_eq_add_neg] using! add_lt_add_right hneg' 1
      exact this.trans_le hlow

    let s : ℂ := Complex.mk σ t
    have hs_zero : riemannZeta s = 0 := by simpa [s, Complex.mk_eq_add_mul_I] using hzero
    have hs_in_zeroZ : s ∈ zeroZ := by simpa [zeroZ] using hs_zero
    have hpre : s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1 := by
      refine ⟨hs_in_zeroZ, ?_, ?_⟩
      · simpa [s] using hσ_pos
      · simpa [s] using hσ_lt_one
    have him_bound : 2 < |s.im| := by
      have : 2 < |t| := lt_trans (by norm_num) htgt3
      simpa [s] using this
    have hbound_applied : s.re ≤ 1 - c / Real.log (abs s.im + 2) := hbound s hpre him_bound
    have hle : σ ≤ 1 - c / Lp := by simpa [s, hLpdef] using hbound_applied
    have hcontr : σ < σ := lt_of_le_of_lt hle hσ_gt
    exact (lt_irrefl _ : ¬ σ < σ) hcontr

open Set Function Filter Complex Real
lemma LogDerivZetaBndUnif2 :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ 1)), ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ ≤
      C * Real.log |t| ^ 2 := by
  classical
  obtain ⟨c, hc, hc2, K, hK, hfinal⟩ := thm_final_result

  let A : ℝ := min (1/2 : ℝ) (c / 2)
  have hApos : 0 < A := by
    have h1 : 0 < (1/2 : ℝ) := by norm_num
    have h2 : 0 < c / 2 := by
      have : 0 < (2 : ℝ) := by norm_num
      exact div_pos hc this
    exact (lt_min_iff).2 ⟨h1, h2⟩
  have hAle : A ≤ (1/2 : ℝ) := min_le_left _ _
  have hA_in : A ∈ Ioc 0 (1/2) := ⟨hApos, hAle⟩
  let C : ℝ := K
  have hCpos : 0 < C := by
    have hKpos : 0 < K := lt_trans (by norm_num : (0 : ℝ) < 1) hK
    exact hKpos
  refine ⟨A, hA_in, C, hCpos, ?_⟩
  intro σ t htgt3 hσI

  let x := |t|
  have hxpos : 0 ≤ x := abs_nonneg t
  have hxgt3 : 3 < x := htgt3
  let L := Real.log x
  let L' := Real.log (x + 2)
  have hLpos : 0 < L := (Real.log_pos_iff hxpos).2 (lt_trans (by norm_num) hxgt3)
  have hL'pos : 0 < L' :=
    (Real.log_pos_iff (by linarith : 0 ≤ x + 2)).2 (by linarith [hxpos, hxgt3])

  have hσ_ge : 1 - A / L ≤ σ := by simpa [pow_one, L, x] using hσI

  have hprod_pos : 0 < (x - 2) * (x + 1) := by
    have hxgt2 : (2 : ℝ) < x := lt_trans (by norm_num) hxgt3
    exact mul_pos (sub_pos.mpr hxgt2) (add_pos_of_nonneg_of_pos hxpos (by norm_num))
  have hdiff_pos : 0 < x ^ 2 - (x + 2) := by
    have hpoly : x ^ 2 - (x + 2) = (x - 2) * (x + 1) := by ring
    simpa [hpoly] using hprod_pos
  have hlt_sq : x + 2 < x ^ 2 := by linarith
  have hlog_lt : L' < Real.log (x ^ 2) :=
    Real.log_lt_log (by linarith : 0 < x + 2) hlt_sq
  have hlog_pow : Real.log (x ^ 2) = 2 * L := by
    simp [L]
  have hL'_lt_2L : L' < 2 * L := by simpa [L', hlog_pow]
    using hlog_lt

  have hA_le_c2 : A ≤ c / 2 := min_le_right _ _
  have hstep0 : A / L ≤ (c / 2) / L :=
    div_le_div_of_nonneg_right hA_le_c2 (le_of_lt hLpos)
  have hrecip : 1 / (2 * L) < 1 / L' :=
    one_div_lt_one_div_of_lt hL'pos hL'_lt_2L
  have hmul : c * (1 / (2 * L)) < c * (1 / L') :=
    mul_lt_mul_of_pos_left hrecip hc
  have hstep2 : (c / 2) / L < c / L' := by
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hmul
  have hineq : A / L < c / L' := lt_of_le_of_lt hstep0 hstep2
  have hσ_gt : σ > 1 - c / L' := by
    have : 1 - c / L' < 1 - A / L := by linarith [hineq]
    exact lt_of_lt_of_le this hσ_ge

  have hmain' : ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ ≤
      K * (Real.log |t|) ^ 2 := by
    have h_eq : σ + t * Complex.I = Complex.mk σ t := by
      rw [Complex.mk_eq_add_mul_I]
    rw [h_eq]
    have hσ_ge_required : σ ≥ 1 - c / Real.log (abs t + 2) := by
      have h_abs_eq : abs t = |t| := by simp
      rw [h_abs_eq]
      exact le_of_lt hσ_gt
    exact hfinal t htgt3 σ hσ_ge_required

  simpa [C, L, x] using hmain'

end Erdos970
