import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.EpsMrtShortExponential.P044
import Conjectures.Erdos.EpsMrtShortExponential.P046
import Conjectures.Erdos.EpsMrtShortExponential.P047
import Conjectures.Erdos.EpsMrtShortExponential.P048
import Conjectures.Erdos.EpsMrtShortExponential.P050
import Conjectures.Erdos.EpsMrtShortExponential.P055

section U56_0
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical

theorem MRTWeakHurwitzGrowthInput.power_prime_tail (h : MRTWeakHurwitzGrowthInput)
    {a : ℝ} (ha : (2 / 3 : ℝ) < a) (ha1 : a ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), T ≤ |t| → |t| ≤ 6 * X →
          |(∑ p ∈ mrtPrimePowerTail a X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, ht⟩ := h.prime_tail
  refine ⟨C, max T (Real.exp 1), hC, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  filter_upwards [mrt_VK_power_tail_parameters ha ha1,
    mrt_prime_power_cutoff_eventually (lt_trans (by norm_num) ha) ha1] with X hp hc
  intro q _ hq χ t hheight htX
  have hTt : T ≤ |t| := (le_max_left _ _).trans hheight
  have hH : 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    have hh := (le_max_right T (Real.exp 1)).trans hheight
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨hw, hb⟩ := hp q hq t htX hH
  rw [mrt_prime_power_tail_cutoff]
  exact ht q χ t _ X hc.1 hc.2 hTt hw hb

theorem MRTWeakHurwitzGrowthInput.liouville_distance (h : MRTWeakHurwitzGrowthInput) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X →
        (1 / 10 : ℝ) * Real.log (Real.log (X : ℝ)) - K ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C, T, hC, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 3 / 4)
    (by norm_num)
  obtain ⟨D, hD, hlo⟩ := mrt_liouville_all_characters_small_height
  apply mrt_liouville_distance_from_prime_tail (C + D)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hlog)).eventually
      (eventually_ge_atTop T)
  filter_upwards [ht, hlo, he] with X ht hlo he
  intro q hq hqX χ t htX
  have hcast (p : ℕ) : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
  simp only [hcast]
  by_cases hs : |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ))
  · have hh := hlo q hq hqX χ t hs
    linarith
  · let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have hTt : T ≤ |t| := he.trans (le_of_not_ge hs)
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have h6 : |t| ≤ 6 * (X : ℝ) := htX.trans (by linarith)
    have hh := (abs_le.mp (ht q hqX χ t hTt h6)).1
    change -(C + D) ≤ (∑ p ∈ mrtPrimePowerTail (3 / 4) X,
      characterTwist χ t p / (p : ℂ)).re
    linarith

theorem MRTWeakHurwitzGrowthInput.high_prime (h : MRTWeakHurwitzGrowthInput) :
    HalaszHighPrimeInput := by
  obtain ⟨C, T, _, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 27 / 40)
    (by norm_num)
  apply halasz_high_prime_of_three_phases
  refine ⟨C, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_atTop (show (0 : ℝ) < 20 by norm_num)).comp hlog).eventually
    (eventually_ge_atTop T)
  filter_upwards [ht, he, hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X ht he hL
  simp only [Function.comp_apply, Real.rpow_ofNat] at he
  intro u hu hux k hk hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hktu : T ≤ |(k : ℝ) * u| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact he.trans (hu.trans (le_mul_of_one_le_left hu0 hkR))
  have hktX : |(k : ℝ) * u| ≤ 6 * (X : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hh := mul_le_mul_of_nonneg_left hux hk0
    have hh' := mul_le_mul_of_nonneg_right hk3R (show (0 : ℝ) ≤ 2 * X by positivity)
    linarith
  have hq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hh := ht 1 (by simpa using hq) (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) hktu hktX
  have hid : (∑ p ∈ mrtPrimePowerTail (27 / 40) X,
      characterTwist (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) p / (p : ℂ)).re =
      ∑ p ∈ mrtPrimePowerTail (27 / 40) X,
        Real.cos ((k : ℝ) * u * Real.log (p : ℝ)) / (p : ℝ) := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [mrt_principal_twist_re (by norm_num) (mrtPrimeBand_prime hp)
      (mrtPrimeBand_prime hp).one_lt]
  rwa [hid] at hh

end TwoPointCorrelations

end OAI
end U56_0

section U56_1
namespace OAI

namespace TwoPointCorrelations

open Filter
open scoped Topology

lemma mrt_sparse_right_abscissa {x : ℝ} (hx : 8 ≤ x) :
    1 < 1 + 1 / Real.log x ∧ 1 + 1 / Real.log x ≤ 2 ∧
      x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hx0).mpr
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 < Real.log x := by linarith
  refine ⟨by have hp := one_div_pos.mpr hl0; linarith, ?_, ?_⟩
  · have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlog
    norm_num at hh
    rw [one_div]
    linarith
  · rw [Real.rpow_def_of_pos hx0]
    have he : Real.log x * (1 + 1 / Real.log x) = 1 + Real.log x := by
      field_simp
      ring
    rw [he, Real.exp_add, Real.exp_log hx0]

lemma mrt_sparse_left_power {L Y : ℝ} (hL : 0 < L) (hY : 2 ≤ Y) :
    (4 * Y) ^ (1 - L ^ (-(3 / 4 : ℝ))) ≤
      4 * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hx0 : 0 < 4 * Y := by positivity
  have hlogs : Real.log Y ≤ Real.log (4 * Y) :=
    Real.log_le_log hY0 (by linarith)
  rw [Real.rpow_def_of_pos hx0]
  have he : Real.log (4 * Y) * (1 - L ^ (-(3 / 4 : ℝ))) =
      Real.log (4 * Y) - L ^ (-(3 / 4 : ℝ)) * Real.log (4 * Y) := by ring
  rw [he, Real.exp_sub, Real.exp_log hx0]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  apply Real.exp_le_exp.mpr
  rw [Real.rpow_neg hL.le]
  have hp := mul_le_mul_of_nonneg_left hlogs
    (inv_nonneg.mpr (Real.rpow_nonneg hL.le (3 / 4 : ℝ)))
  simp only [div_eq_mul_inv] at hp ⊢
  nlinarith only [hp]

lemma mrt_sparse_height_choices (T₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 ∧
      T₀ ≤ Real.exp (2 * L) ∧ 2 * Real.exp L ≤ Real.exp (2 * L) / 2 ∧
      (5 * Real.exp (2 * L)) * (Real.exp (2 * L)) ^ (-(3 / 2 : ℝ)) ≤ 1 ∧
      (5 * Real.exp (2 * L)) * L ^ 2 / (Real.exp (2 * L)) ^ 3 ≤ 1 := by
  have hd := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have he := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))).eventually (eventually_ge_atTop T₀)
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    2 4 (by norm_num)).const_mul 5
  simp only [mul_zero] at hp
  filter_upwards [hd, he, hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 5)] with L hd he hp hL hL5
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hE : 5 ≤ Real.exp L := (Real.log_le_iff_le_exp (by norm_num)).mp hL5
  have hprod : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
  refine ⟨hL, hd.le, he, ?_, ?_, ?_⟩
  · rw [hprod]
    nlinarith [Real.exp_pos L]
  · rw [← Real.exp_mul, show 2 * L * (-(3 / 2 : ℝ)) = -3 * L by ring]
    rw [show 5 * Real.exp (2 * L) * Real.exp (-3 * L) =
      5 * Real.exp (-L) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    rw [Real.exp_neg]
    exact (div_le_one (Real.exp_pos L)).mpr hE
  · have hid : 5 * Real.exp (2 * L) * L ^ 2 / Real.exp (2 * L) ^ 3 =
        5 * (L ^ (2 : ℝ) * Real.exp (-4 * L)) := by
      rw [Real.rpow_two, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      norm_num only [Nat.cast_ofNat]
      rw [show 5 * Real.exp (2 * L) * L ^ 2 * Real.exp (-(3 * (2 * L))) =
        5 * L ^ 2 * (Real.exp (2 * L) * Real.exp (-(3 * (2 * L)))) by ring,
        ← Real.exp_add]
      rw [show 2 * L + -(3 * (2 * L)) = -4 * L by ring]
      ring
    rw [hid]
    exact hp.le

lemma mrt_sparse_frequency_height {L u : ℝ} (hL : 0 ≤ L)
    (hu : |u| ≤ 2 * Real.exp L) : 1 + u ^ 2 ≤ 5 * Real.exp (2 * L) := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : u ^ 2 ≤ 4 * Real.exp (2 * L) := by
    have hs := sq_le_sq₀ (abs_nonneg u) (by positivity : 0 ≤ 2 * Real.exp L)
    have hp := hs.mpr hu
    rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.exp_nat_mul] at hp
    simpa only [Nat.cast_ofNat] using hp
  linarith

end TwoPointCorrelations

end OAI
end U56_1

section U56_2
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped Topology

theorem MRTWeakHurwitzGrowthInput.zeta_sparse_rectangle (h : MRTWeakHurwitzGrowthInput) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ s : ℂ,
      1 - L ^ (-(3 / 4 : ℝ)) ≤ s.re → s.re ≤ 2 →
      |s.im| ≤ 4 * Real.exp (2 * L) → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖mrtZetaPoleCorrection s‖ ≤ C * L ^ 2 := by
  obtain ⟨c, C₀, T₀, hc, hC₀, hT₀, hstrip⟩ := h.strip_logderiv
  obtain ⟨C₁, T₁, hC₁, hT₁, hright⟩ := h.zeta_right_growth
  let T := max 2 (max T₀ T₁)
  obtain ⟨a, B, ha, _, hB, hcompact⟩ := mrt_zeta_compact_strip (T + 2)
  have hdecay := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (gt_mem_nhds (lt_min ha (by norm_num : (0 : ℝ) < 1 / 2)))
  have he := (mrt_sparse_contour_budget hc).and
    (hdecay.and ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (Real.log 11))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp he
  refine ⟨C₀ + 9 * C₁ + B + 1, L₀, by positivity, ?_⟩
  intro L hL s hσ hσ2 ht hs1
  obtain ⟨hbudget, hδ, hL1, hL11⟩ := hL₀ L hL
  have hLa : L ^ (-(3 / 4 : ℝ)) ≤ a := hδ.le.trans (min_le_left _ _)
  have hLh : L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := hδ.le.trans (min_le_right _ _)
  have hσh : 1 / 2 ≤ s.re := by linarith
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  by_cases hheight : T ≤ |s.im|
  · have ht₀ : T₀ ≤ |s.im| := (le_max_left _ _).trans ((le_max_right _ _).trans hheight)
    have ht₁ : T₁ ≤ |s.im| := (le_max_right _ _).trans ((le_max_right _ _).trans hheight)
    have ht₂ : 2 ≤ |s.im| := (le_max_left _ _).trans hheight
    have hpar := hbudget s.im ht
    have hH := mrt_sparse_contour_height hL11 (by linarith) ht
    have hsrep : ((s.re : ℂ) + Complex.I * (s.im : ℂ)) = s := by
      rw [mul_comm]
      exact Complex.re_add_im s
    have hg : riemannZeta s ≠ 0 ∧
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ (C₀ + 9 * C₁) * L ^ 2 := by
      by_cases hsupper : s.re ≤ 1 + mrtVKRadius (2 * s.im) / 16
      · have hh := hstrip 1 (1 : DirichletCharacter ℂ 1) s.im s.re ht₀
          (by linarith [hpar.1]) hsupper
        simp only [DirichletCharacter.LFunction_modOne_eq, hsrep] at hh
        exact ⟨hh.1, hh.2.trans (by
          have hh' := mul_le_mul_of_nonneg_left hpar.2 hC₀.le
          nlinarith [mul_nonneg hC₁.le (sq_nonneg L)])⟩
      · have hσ1 : 1 < s.re := by
          have hr := Real.rpow_pos_of_pos (mrt_VKLog_pos (2 * s.im)) (-(2 / 3 : ℝ))
          change 0 < mrtVKRadius (2 * s.im) at hr
          linarith
        have hh := hright s.re s.im ht₁ hσ1
        rw [Complex.re_add_im] at hh
        refine ⟨riemannZeta_ne_zero_of_one_le_re hσ1.le, hh.trans ?_⟩
        have hH0 := (mrt_VKLog_pos (2 * s.im)).le
        have hh' : (mrtVKLog (2 * s.im)) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
        have hh'' := mul_le_mul_of_nonneg_left hh' hC₁.le
        nlinarith [mul_nonneg hC₀.le (sq_nonneg L)]
    have hi : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hn : 1 ≤ ‖s - 1‖ := by
        have hh := Complex.abs_im_le_norm (s - 1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at hh
        linarith
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    refine ⟨hg.1, ?_⟩
    unfold mrtZetaPoleCorrection
    have hh := norm_sub_le (-deriv riemannZeta s / riemannZeta s) ((s - 1)⁻¹)
    rw [neg_div, norm_neg] at hh
    rw [neg_div]
    nlinarith [mul_nonneg hB (sq_nonneg L)]
  · have hn : ‖s‖ ≤ T + 2 := by
      have hh := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
      linarith
    have hh := hcompact s (by linarith) hn hs1
    refine ⟨hh.1, hh.2.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hLsq hB,
      mul_nonneg hC₀.le (sq_nonneg L), mul_nonneg hC₁.le (sq_nonneg L)]

end TwoPointCorrelations

end OAI
end U56_2

section U56_3
namespace OAI

namespace TwoPointCorrelations

theorem MRTWeakHurwitzGrowthInput.short_exponential (h : MRTWeakHurwitzGrowthInput)
    (hprime : HalaszPrimeSparseInput) : MRTShortExponentialInput :=
  mrt_short_exponential_of_prime_estimates hprime h.high_prime

theorem MRTWeakHurwitzGrowthInput.liouville_short (h : MRTWeakHurwitzGrowthInput)
    (hprime : HalaszPrimeSparseInput) : MRTLiouvilleShortInput :=
  mrt_liouville_short_of_distance (h.short_exponential hprime) h.liouville_distance

end TwoPointCorrelations

end OAI
end U56_3

section U56_4
namespace OAI

namespace TwoPointCorrelations

open Complex Filter Set
open scoped Topology

lemma mrt_zeta_logderiv_of_correction {s : ℂ} {B D : ℝ}
    (hc : ‖mrtZetaPoleCorrection s‖ ≤ B) (hi : ‖(s - 1)⁻¹‖ ≤ D) :
    ‖-deriv riemannZeta s / riemannZeta s‖ ≤ B + D := by
  have hh := norm_add_le (mrtZetaPoleCorrection s) ((s - 1)⁻¹)
  have he : mrtZetaPoleCorrection s + (s - 1)⁻¹ =
      -deriv riemannZeta s / riemannZeta s := by
    unfold mrtZetaPoleCorrection
    ring
  rw [he] at hh
  exact hh.trans (add_le_add hc hi)

theorem MRTWeakHurwitzGrowthInput.riesz_boundary (h : MRTWeakHurwitzGrowthInput) :
    ∃ K L₀ : ℝ, 0 < K ∧ ∀ L : ℝ, L₀ ≤ L → 1 ≤ L →
      L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 → ∀ b T u : ℝ,
      1 < b → b ≤ 2 → 2 ≤ T → T ≤ 2 * Real.exp (2 * L) → |u| ≤ T / 2 →
      (∀ s ∈ Rectangle
        (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
        s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0) ∧
      (∀ t ∈ Icc (-T) T,
        ‖-deriv riemannZeta
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
          riemannZeta
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤
          K * L ^ 2) ∧
      (∀ σ ∈ Icc (1 - L ^ (-(3 / 4 : ℝ))) b, ∀ t : ℝ, |t| = T →
        ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ K * L ^ 2) := by
  obtain ⟨C, L₀, hC, hr⟩ := h.zeta_sparse_rectangle
  refine ⟨C + 1, L₀, by positivity, ?_⟩
  intro L hL₀ hL hδ b T u hb hb2 hT hTup hu
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hδ0 : 0 < L ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hheight {t : ℝ} (ht : |t| ≤ T) :
      |t + u| ≤ 4 * Real.exp (2 * L) := by
    have hh := abs_add_le t u
    linarith [Real.exp_pos (2 * L)]
  have happ {σ t : ℝ} (hσ : 1 - L ^ (-(3 / 4 : ℝ)) ≤ σ)
      (hσ2 : σ ≤ 2) (ht : |t| ≤ T)
      (hne : (σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I ≠ 1) :=
    hr L hL₀ ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
      (by simpa using hσ) (by simpa using hσ2) (by simpa using hheight ht) hne
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hs1
    have hab : 1 - L ^ (-(3 / 4 : ℝ)) ≤ b := by linarith
    have hm : s.re ∈ Icc (1 - L ^ (-(3 / 4 : ℝ))) b ∧ s.im ∈ Icc (-T) T := by
      simpa [Rectangle, Complex.mem_reProdIm, uIcc_of_le hab,
        uIcc_of_le (show -T ≤ T by linarith)] using hs
    exact (hr L hL₀ (s + (u : ℂ) * Complex.I) (by simpa using hm.1.1)
      (by simpa using hm.1.2.trans hb2)
      (by simpa using hheight (abs_le.mpr hm.2)) hs1).1
  · intro t ht
    let s : ℂ := ((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) +
      (t : ℂ) * Complex.I + (u : ℂ) * Complex.I
    have hn : L ^ (-(3 / 4 : ℝ)) ≤ ‖s - 1‖ := by
      have hh := Complex.abs_re_le_norm (s - 1)
      have he : (s - 1).re = -L ^ (-(3 / 4 : ℝ)) := by simp [s]
      rw [he, abs_neg, abs_of_nonneg hδ0.le] at hh
      exact hh
    have hs1 : s ≠ 1 := by intro he; simp [he] at hn; linarith
    have hi : ‖(s - 1)⁻¹‖ ≤ L ^ 2 := by
      rw [norm_inv]
      have hi := one_div_le_one_div_of_le hδ0 hn
      simp only [one_div] at hi
      apply hi.trans
      rw [← Real.rpow_neg hL0.le, neg_neg, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hc := (happ le_rfl (by linarith) (abs_le.mpr ht) hs1).2
    exact (mrt_zeta_logderiv_of_correction hc hi).trans_eq (by ring)
  · intro σ hσ t ht
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I
    have hn : 1 ≤ ‖s - 1‖ := by
      have hh := Complex.abs_im_le_norm (s - 1)
      have ha := abs_add_le (t + u) (-u)
      rw [add_neg_cancel_right, abs_neg, ht] at ha
      have he : (s - 1).im = t + u := by simp [s]
      rw [he] at hh
      linarith
    have hs1 : s ≠ 1 := by intro he; norm_num [he] at hn
    have hi : ‖(s - 1)⁻¹‖ ≤ L ^ 2 := by
      rw [norm_inv]
      have hi : ‖s - 1‖⁻¹ ≤ 1 := by
        simpa only [one_div, inv_one] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
      exact hi.trans hLsq
    have hc := (happ hσ.1 (hσ.2.trans hb2) ht.le hs1).2
    exact (mrt_zeta_logderiv_of_correction hc hi).trans_eq (by ring)

end TwoPointCorrelations

end OAI
end U56_4

section U56_5
namespace OAI

namespace TwoPointCorrelations

open Complex Filter Set Erdos970 OAI.J970
open scoped Topology

lemma mrt_riesz_finite_shift_simple {x a b T u B : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hb2 : b ≤ 2)
    (hu : |u| < T) (hB : 0 ≤ B)
    (hz : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0)
    (hl : ∀ t ∈ Icc (-T) T,
      ‖-deriv riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B)
    (hs : ∀ σ ∈ Icc a b, ∀ t : ℝ, |t| = T →
      ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (mrtZetaRieszIntegrand x u) b (-T) T‖ ≤
        4 * x / (1 + u ^ 2) + 2 * B * x ^ a + 4 * B * x ^ b / T ^ 3 := by
  have hh := mrt_zeta_riesz_finite_shift hx ha ha1 hb hu hB hz hl hs
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  have hD : 0 ≤ 4 * B * x ^ b / T ^ 3 := by positivity
  have hside : (4 * B * x ^ b / T ^ 3 * (b - a)) / (2 * Real.pi) ≤
      4 * B * x ^ b / T ^ 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hD
  have he : (4 * B * x ^ a * Real.pi) / (2 * Real.pi) = 2 * B * x ^ a := by
    field_simp
    ring
  apply hh.trans
  rw [add_div, he]
  linarith only [hside]

theorem MRTWeakHurwitzGrowthInput.riesz_sparse_kernel (h : MRTWeakHurwitzGrowthInput) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
      ∀ u : ℝ, |u| ≤ 2 * Real.exp L →
      ‖mrtExponentialPolynomial (mrtRieszPrimeSupport Y)
        (fun n => (mrtRieszPrimeWeight Y n * ArithmeticFunction.vonMangoldt n : ℝ))
        (fun n => -Real.log (n : ℝ)) u‖ ≤
          C * Y / (1 + u ^ 2) + C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 := by
  obtain ⟨K, Lr, hK, hb⟩ := h.riesz_boundary
  obtain ⟨D, Tr, hD, hTr, ht⟩ := h.riesz_far_tail
  have he := (mrt_sparse_height_choices (max 2 Tr)).and (eventually_ge_atTop Lr)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp he
  let C := 1000 * (K + D + 1) * (Real.exp 1 + 1)
  refine ⟨C, L₀, by dsimp [C]; positivity, ?_⟩
  intro L Y hL₀' hL hY u hu
  obtain ⟨⟨_, hδ, hT, hU, htail, hside⟩, hLr⟩ := hL₀ L hL₀'
  let x := 4 * Y
  let a := 1 - L ^ (-(3 / 4 : ℝ))
  let b := 1 + 1 / Real.log x
  let T := Real.exp (2 * L)
  let Z := Y / (1 + u ^ 2)
  let E := Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 8 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hb1, hb2, hxb⟩ := mrt_sparse_right_abscissa hx
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith [Real.rpow_pos_of_pos hL0 (-(3 / 4 : ℝ))]
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by positivity
  have huT : |u| ≤ T / 2 := hu.trans hU
  have huT' : |u| < T := by linarith
  obtain ⟨hz, hl, hs⟩ := hb L hLr hL hδ b T u hb1 hb2 hT2
    (by dsimp [T]; linarith [Real.exp_pos (2 * L)]) huT
  have hf := mrt_riesz_finite_shift_simple (by linarith : 1 ≤ x) ha ha1 hb1 hb2 huT'
    (by positivity : 0 ≤ K * L ^ 2) hz hl hs
  have hfar := ht x b T u hx0 hb1 ((le_max_right _ _).trans hT) huT
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I) : ℂ)‖ ≤ 1 := by
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    apply (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Real.pi_gt_three]
  have hv : ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤
      4 * x / (1 + u ^ 2) + 2 * (K * L ^ 2) * x ^ a +
        4 * (K * L ^ 2) * x ^ b / T ^ 3 + D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
    have hi := norm_add_le
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (mrtZetaRieszIntegrand x u) b (-T) T)
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (VerticalIntegral (mrtZetaRieszIntegrand x u) b - VIntegral (mrtZetaRieszIntegrand x u) b (-T) T))
    have hid : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (mrtZetaRieszIntegrand x u) b (-T) T +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (VerticalIntegral (mrtZetaRieszIntegrand x u) b - VIntegral (mrtZetaRieszIntegrand x u) b (-T) T) =
        VerticalIntegral' (mrtZetaRieszIntegrand x u) b := by
      simp only [VerticalIntegral', smul_eq_mul]
      ring
    rw [hid] at hi
    have hn := mul_le_mul hnorm hfar (norm_nonneg _) (by positivity)
    have hn' : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (VerticalIntegral (mrtZetaRieszIntegrand x u) b -
          VIntegral (mrtZetaRieszIntegrand x u) b (-T) T)‖ ≤
        D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul]
      simpa only [one_mul] using hn
    exact hi.trans (add_le_add hf hn')
  have hfreq := mrt_sparse_frequency_height hL0.le hu
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hleft : 2 * (K * L ^ 2) * x ^ a ≤ 8 * K * E := by
    have hh := mul_le_mul_of_nonneg_left (mrt_sparse_left_power hL0 hY)
      (show 0 ≤ 2 * (K * L ^ 2) by positivity)
    exact hh.trans_eq (by dsimp [E]; ring)
  have hhor : 4 * (K * L ^ 2) * x ^ b / T ^ 3 ≤ 16 * K * Real.exp 1 * Z := by
    dsimp only [Z]
    rw [← mul_div_assoc]
    rw [hxb]
    apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
    have hh := (mul_le_mul_of_nonneg_left hfreq (show 0 ≤ L ^ 2 / T ^ 3 by positivity)).trans
      (by simpa [T, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hside)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * K * Real.exp 1 * Y by positivity)
    dsimp [x]
    convert hh' using 1 <;> ring
  have hfar' : D * x ^ b * T ^ (-(3 / 2 : ℝ)) ≤ 4 * D * Real.exp 1 * Z := by
    dsimp only [Z]
    rw [← mul_div_assoc]
    rw [hxb]
    apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
    have hh := (mul_le_mul_of_nonneg_right hfreq (Real.rpow_nonneg hT0.le (-(3 / 2 : ℝ)))).trans htail
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * D * Real.exp 1 * Y by positivity)
    dsimp [x]
    nlinarith only [hh']
  rw [mrt_riesz_prime_kernel_integral (by linarith : 0 < Y) hb1 u, norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hp : 4 * x / (1 + u ^ 2) = 16 * Z := by dsimp [x, Z]; ring
  have hv' : ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤
      16 * Z + 8 * K * E + 16 * K * Real.exp 1 * Z + 4 * D * Real.exp 1 * Z :=
    hv.trans (by linarith only [hleft, hhor, hfar', hp])
  have hC1 : 64 + 64 * K * Real.exp 1 + 16 * D * Real.exp 1 ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos 1, mul_nonneg hK.le (Real.exp_pos 1).le,
      mul_nonneg hD.le (Real.exp_pos 1).le]
  have hC2 : 32 * K ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos 1, mul_nonneg hK.le (Real.exp_pos 1).le,
      mul_nonneg hD.le (Real.exp_pos 1).le]
  have hh := add_le_add (mul_le_mul_of_nonneg_right hC1 hZ)
    (mul_le_mul_of_nonneg_right hC2 hE)
  change 4 * ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤ _
  calc
    _ ≤ 4 * (16 * Z + 8 * K * E + 16 * K * Real.exp 1 * Z +
        4 * D * Real.exp 1 * Z) :=
      mul_le_mul_of_nonneg_left hv' (by norm_num : (0 : ℝ) ≤ 4)
    _ = (64 + 64 * K * Real.exp 1 + 16 * D * Real.exp 1) * Z + 32 * K * E := by ring
    _ ≤ C * Z + C * E := hh
    _ = _ := by dsimp [Z, E]; ring

theorem MRTWeakHurwitzGrowthInput.prime_sparse (h : MRTWeakHurwitzGrowthInput) :
    HalaszPrimeSparseInput := by
  obtain ⟨C, L₀, hC, hb⟩ := h.riesz_sparse_kernel
  exact mrt_sparse_prime_of_riesz_kernel ⟨C, L₀, hC, fun L Y hL₀ hL hY _ u hu =>
    hb L Y hL₀ hL hY u hu⟩

end TwoPointCorrelations

end OAI
end U56_5

section U56_6
namespace OAI

namespace TwoPointCorrelations

theorem mrtShortExponentialInput : MRTShortExponentialInput :=
  mrt_weak_hurwitz_growth.short_exponential mrt_weak_hurwitz_growth.prime_sparse

theorem mrtLiouvilleShortInput : MRTLiouvilleShortInput :=
  mrt_weak_hurwitz_growth.liouville_short mrt_weak_hurwitz_growth.prime_sparse

end TwoPointCorrelations

end OAI
end U56_6
