import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P012
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P037
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P042
import Conjectures.Erdos.EpsMrtShortExponential.P045
import Conjectures.Erdos.EpsMrtShortExponential.P046

section U47_0
namespace OAI

namespace TwoPointCorrelations

open Complex Set MeasureTheory Erdos970 OAI.J970

lemma mrt_zeta_riesz_integrable {x b : ℝ} (hx : 0 < x) (hb : 1 < b) (u : ℝ) :
    Integrable (fun t : ℝ => mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hr⟩ := mrt_zeta_logderiv_right_bound
  have hB : 0 ≤ 1 / (b - 1) + C := by positivity
  have hc : Continuous (fun t : ℝ => mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let s : ℂ := (b : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := s + (u : ℂ) * Complex.I
    have hzr : 1 < z.re := by simpa [z, s] using hb
    have hz1 : z ≠ 1 := by intro he; rw [he] at hzr; norm_num at hzr
    have hline : ContinuousAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I) t := by fun_prop
    have hadd : ContinuousAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I +
        (u : ℂ) * Complex.I) t := by fun_prop
    have hg := (((analyticOn_riemannZeta z hz1).deriv.continuousAt.neg.div
      (differentiableAt_riemannZeta hz1).continuousAt
      (riemannZeta_ne_zero_of_one_le_re hzr.le)).comp
        (f := fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) hadd)
    have hk := (mrt_riesz_kernel_differentiableAt hx (s := s)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)).continuousAt.comp
        (f := fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I) hline
    exact hg.mul hk
  have hm : Integrable (fun t : ℝ =>
      ((1 / (b - 1) + C) * (4 * x ^ b)) / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      integrable_inv_one_add_sq.const_mul ((1 / (b - 1) + C) * (4 * x ^ b))
  apply hm.mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hh := hr (b - 1) (t + u) (by linarith)
  have heq : (((1 + (b - 1) : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) =
      (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hh
  rw [mrtZetaRieszIntegrand, norm_mul, neg_div, norm_neg]
  exact (mul_le_mul hh (mrt_riesz_kernel_vertical hx (by linarith) t)
    (norm_nonneg _) hB).trans_eq (by ring)

lemma mrt_vertical_power_tails {f : ℂ → ℂ} {b T D a : ℝ}
    (hT : 0 < T) (ha : 1 < a)
    (hf : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, T ≤ |t| →
      ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D * |t| ^ (-a)) :
    ‖VerticalIntegral f b - VIntegral f b (-T) T‖ ≤
      2 * D * T ^ (1 - a) / (a - 1) := by
  have hu : ‖∫ t in Ioi T, f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    apply mrt_power_integral_tail hT ha
    intro t ht
    simpa only [abs_of_pos (hT.trans ht)] using hbound t
      (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  have hd : ‖∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    rw [← integral_comp_neg_Ioi T]
    apply mrt_power_integral_tail hT ha
    intro t ht
    simpa only [abs_neg, abs_of_pos (hT.trans ht)] using hbound (-t)
      (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht.le)
  rw [verticalIntegral_split_three (-T) T hf]
  have he (x y z : ℂ) : x + y + z - y = x + z := by ring
  rw [he]
  calc
    _ ≤ ‖Complex.I • (∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ t in Ici T, f ((b : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in Ioi T, f ((b : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul, integral_Ici_eq_integral_Ioi]
    _ ≤ D * T ^ (1 - a) / (a - 1) + D * T ^ (1 - a) / (a - 1) := add_le_add hd hu
    _ = _ := by ring

lemma mrt_shifted_log_height {t u : ℝ} (ht : Real.exp 1 ≤ |t|) (hu : |u| ≤ |t| / 2) :
    mrtVKLog (2 * (t + u)) ≤ 6 * Real.log |t| := by
  have ht0 : 0 < |t| := (Real.exp_pos _).trans_le ht
  have ht1 : 1 ≤ |t| := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log |t| := (Real.le_log_iff_exp_le ht0).mpr ht
  have hh : |2 * (t + u)| + 3 ≤ 6 * |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le t u
    linarith
  have hl := Real.log_le_log (by positivity : 0 < |2 * (t + u)| + 3) hh
  rw [Real.log_mul (by norm_num) ht0.ne'] at hl
  have h6 : Real.log 6 ≤ 5 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  change Real.log (|2 * (t + u)| + 3) ≤ 6 * Real.log |t|
  linarith

theorem MRTWeakHurwitzGrowthInput.riesz_far_tail (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ x b T u : ℝ,
      0 < x → 1 < b → T₀ ≤ T → |u| ≤ T / 2 →
        ‖VerticalIntegral (mrtZetaRieszIntegrand x u) b -
          VIntegral (mrtZetaRieszIntegrand x u) b (-T) T‖ ≤
            C * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, T₁, hC, hT₁, hg⟩ := h.zeta_right_growth
  refine ⟨1536 * C, max (2 * T₁) (Real.exp 1), by positivity,
    lt_of_lt_of_le (by positivity : 0 < 2 * T₁) (le_max_left _ _), ?_⟩
  intro x b T u hx hb hT hu
  have hT1 : 2 * T₁ ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hTe
  have htbound : ∀ t : ℝ, T ≤ |t| →
      ‖mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (1152 * C * x ^ b) * |t| ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
    have htu : T₁ ≤ |t + u| := by
      have hh := abs_add_le (t + u) (-u)
      rw [add_neg_cancel_right, abs_neg] at hh
      linarith
    have hh := hg b (t + u) htu hb
    have heq : (b : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I =
        (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I := by push_cast; ring
    rw [heq] at hh
    have hlog := mrt_shifted_log_height (hTe.trans ht) (hu.trans (by linarith))
    have hl : Real.log |t| ≤ 4 * |t| ^ (1 / 4 : ℝ) := by
      have hz := Real.log_le_rpow_div (abs_nonneg t) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hH0 := (mrt_VKLog_pos (2 * (t + u))).le
    have hlog0 : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hp : (mrtVKLog (2 * (t + u))) ^ 2 ≤ 576 * |t| ^ (1 / 2 : ℝ) := by
      have he : (|t| ^ (1 / 4 : ℝ)) ^ 2 = |t| ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
        congr 1
        norm_num
      nlinarith [sq_nonneg (6 * Real.log |t| - mrtVKLog (2 * (t + u))),
        sq_nonneg (4 * |t| ^ (1 / 4 : ℝ) - Real.log |t|)]
    rw [mrtZetaRieszIntegrand, norm_mul, neg_div, norm_neg]
    apply (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left hp hC.le))
      (mrt_riesz_kernel_cubic hx b ht0) (norm_nonneg _) (by positivity)).trans_eq
    have htpos := abs_pos.mpr ht0
    have hid : |t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ) = |t| ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub htpos]
      congr 1
      norm_num
    calc
      _ = (1152 * C * x ^ b) * (|t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ)) := by ring
      _ = _ := by rw [hid]
  have hh := mrt_vertical_power_tails hT0 (by norm_num : (1 : ℝ) < 5 / 2)
    (mrt_zeta_riesz_integrable hx hb u) htbound
  convert hh using 1
  norm_num
  ring

end TwoPointCorrelations

end OAI
end U47_0

section U47_1
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem halasz_bounded_log_polynomial : ∃ R₀ : ℕ, ∀ lam : ℝ,
    49/100≤lam → lam≤48 → ∃ k : ℕ, 2≤k ∧ k≤150 ∧
      lam-((k:ℝ)+1)/3≤-(1/2:ℝ) ∧
      ∀ M : ℕ, 1≤M → ∀ t z N : ℝ, (M:ℝ)≤N → N≤z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
  obtain ⟨R₀,hR⟩ := halasz_single_log_polynomial_saving
  refine ⟨R₀,?_⟩
  intro lam hlo hhi
  have hfinish (k d : ℕ) (hk : 2≤k) (hkhi : k≤150) (hd : 1≤d) (hdk : d≤k)
      (hdeg : (1:ℝ)/32+(k:ℝ)^2/1024≤
        min ((d:ℝ)/3) (min ((d:ℝ)-lam) (lam-(d:ℝ)/3))) :
      ∀ M : ℕ,1≤M → ∀ t z N : ℝ,(M:ℝ)≤N → N≤z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
    intro M hM t z N hMN hz hzhi ht hscale
    have hp := hR k hk M hM d hd hdk t z N lam (1/32) hMN hz hzhi ht hscale hdeg
    have hN : 1≤N := (show (1:ℝ)≤M by exact_mod_cast hM).trans hMN
    have he := neg_le_neg (halasz_bounded_root_saving hk hkhi hlo)
    have he' : -(1/32:ℝ)/((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ)≤
        -1/((10^15:ℝ)*lam^2) := by simpa only [neg_div] using he
    apply hp.trans
    apply mul_le_mul
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show R₀+k+32≤R₀+182 by omega)
    · exact Real.rpow_le_rpow_of_exponent_le hN he'
    · exact Real.rpow_nonneg (by linarith) _
    · positivity
  by_cases hlow : lam≤9/10
  · refine ⟨6,by norm_num,by norm_num,by norm_num; linarith,?_⟩
    apply hfinish 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_one] using halasz_low_degree_saving hlo hlow
  · have hmed : 9/10≤lam := by linarith
    obtain ⟨hk,hd,hdk,hkl,hkh,hdl,hdh⟩ := halasz_medium_degree_bounds hmed
    have hk150 : halaszMediumDegree lam≤150 := by
      exact_mod_cast (show (halaszMediumDegree lam:ℝ)≤150 by linarith)
    refine ⟨halaszMediumDegree lam,hk,hk150,?_,?_⟩
    · have ht := halasz_small_taylor_exponent hkl
      linarith
    · apply hfinish (halaszMediumDegree lam) (halaszMediumActive lam) hk hk150 hd hdk
      exact halasz_medium_degree_saving hmed hhi (by positivity) hkh hdl hdh

end TwoPointCorrelations

end OAI
end U47_1

section U47_2
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

theorem halasz_prime_window_exception : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (x δ T A W c : ℝ), 0 < x → 0 < δ → δ ≤ 1 → B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T^2 ≤ (p:ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ (a b : ℕ → ℂ) (F : ℝ → ℂ),
      let P₁ := mrtExponentialPolynomial P
        (fun p => a p*((Real.log (p:ℝ)/p:ℝ):ℂ)) (fun p => -Real.log (p:ℝ))
      let Q₁ := mrtExponentialPolynomial Q
        (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
      IntegrableOn (fun t => P₁ t*Q₁ t*F t*
        halaszPerronWindowKernel x δ (1+(t:ℂ)*Complex.I)) (Set.Ioc (-T) T) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (c-1/2) (c+1/2) → ‖F t‖ ≤ A) →
      (∀ t ∈ Set.Ioc (-T) T, ‖F t‖ ≤ W) →
      ‖∫ t in -T..T, P₁ t*Q₁ t*F t*
        halaszPerronWindowKernel x δ (1+(t:ℂ)*Complex.I)‖ ≤
      (C*x*(A+W/(1+|c|)))*
        (Real.sqrt (∑ p ∈ P, ‖a p‖^2*(Real.log (p:ℝ)/p))*
          Real.sqrt (∑ q ∈ Q, ‖b q‖^2*(Real.log (q:ℝ)/q))) := by
  obtain ⟨C₁,B,hC₁,hB,hfirst⟩ := halasz_prime_mean_square
  obtain ⟨C₂,hC₂,hsecond⟩ := halasz_prime_mean_square_cauchy
  obtain ⟨C₃,hC₃,hunit⟩ := halasz_prime_mean_square_unit
  let C := 4*Real.sqrt C₁*Real.sqrt C₂+12*C₃
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,B,hC,hB,?_⟩
  intro x δ T A W c hx hδ hδ1 hBT hA hW P Q hP hQ a b F
  dsimp only
  intro hi hFA hFW
  let P₁ := mrtExponentialPolynomial P
    (fun p => a p*((Real.log (p:ℝ)/p:ℝ):ℂ)) (fun p => -Real.log (p:ℝ))
  let Q₁ := mrtExponentialPolynomial Q
    (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
  let Mp := ∑ p ∈ P, ‖a p‖^2*(Real.log (p:ℝ)/p)
  let Mq := ∑ q ∈ Q, ‖b q‖^2*(Real.log (q:ℝ)/q)
  have hT : 0 ≤ T := (show (0:ℝ) ≤ B by linarith).trans hBT
  have hp : (∫ t in -T..T, ‖P₁ t‖^2) ≤ C₁*Mp := hfirst T P hBT hP a
  have hqi := halasz_cauchy_polynomial_integrable Q
    (fun q => b q*((Real.log (q:ℝ)/q:ℝ):ℂ)) (fun q => -Real.log (q:ℝ))
  have hq : (∫ t in -T..T, ‖Q₁ t‖^2*(1+t^2)⁻¹) ≤ C₂*Mq := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (setIntegral_le_integral hqi (Filter.Eventually.of_forall (fun t => by positivity))).trans
      (hsecond Q hQ b)
  have hpu : (∫ t in (c-1/2)..(c+1/2), ‖P₁ t‖^2) ≤ C₃*Mp :=
    hunit P (fun p hp => (hP p hp).1) a c
  have hqu : (∫ t in (c-1/2)..(c+1/2), ‖Q₁ t‖^2) ≤ C₃*Mq := hunit Q hQ b c
  have hmid := halasz_window_middle_exception hx hδ hδ1 hT hA hW P₁ Q₁ F
    (halasz_polynomial_continuous P _ _) (halasz_polynomial_continuous Q _ _) hi hFA hFW
  apply hmid.trans
  calc
    _ ≤ (4*x*A)*(Real.sqrt (C₁*Mp)*Real.sqrt (C₂*Mq)) +
        (12*x*W/(1+|c|))*(Real.sqrt (C₃*Mp)*Real.sqrt (C₃*Mq)) := by
      gcongr
    _ = (4*Real.sqrt C₁*Real.sqrt C₂*x*A+12*C₃*x*(W/(1+|c|)))*
        (Real.sqrt Mp*Real.sqrt Mq) := by
      simp only [Real.sqrt_mul hC₁.le,Real.sqrt_mul hC₂.le,Real.sqrt_mul hC₃.le]
      conv_rhs => rw [← Real.sq_sqrt hC₃.le]
      ring
    _ ≤ (C*x*(A+W/(1+|c|)))*(Real.sqrt Mp*Real.sqrt Mq) := by
      have hmain : 4*Real.sqrt C₁*Real.sqrt C₂ ≤ C :=
        le_add_of_nonneg_right (by positivity)
      have hbad : 12*C₃ ≤ C := le_add_of_nonneg_left (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hmain (show 0 ≤ x*A by positivity),
        mul_le_mul_of_nonneg_right hbad (show 0 ≤ x*(W/(1+|c|)) by positivity)]

end TwoPointCorrelations

end OAI
end U47_2

section U47_3
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_prime_set_mass_le {Y : ℝ} (hY : 1 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Y) :
    (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ Real.log Y + halaszMertensConstant := by
  have hsub : Q ⊆ sievePrimesUpTo Y := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by linarith)).mpr (hQ q hq).2),
      (hQ q hq).1⟩
  exact (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / q)
    hsub (fun q hq _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (sievePrimesUpTo_prime Y q hq).one_le))
      (Nat.cast_nonneg _))).trans (halasz_prime_prefix_mass_le hY)

theorem halasz_band_mean_square_weights : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (X v : ℝ), 0 < X → Real.log 2 ≤ v →
    ∀ (P Q : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) →
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v)) →
      Real.sqrt (∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 *
        (Real.log (p : ℝ) / p)) *
        Real.sqrt (∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)) ≤ K := by
  let C₁ := 1 + 2 * halaszMertensConstant / Real.log 2
  let C₂ := 2 + halaszMertensConstant / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_pos.mpr (mul_pos hC₁ hC₂), ?_⟩
  intro f hf X v hX hv P Q hP hQ
  have hv0 : 0 < v := htwo.trans_le hv
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ C₁ * v :=
    halasz_log_band_mass_linear hX hv P hP
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ C₂ * v := by
    have hm := halasz_prime_set_mass_le (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQ
    rw [Real.log_exp] at hm
    have hh := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ halaszMertensConstant / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hh
    dsimp [C₂]
    linarith
  let A := ∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 * (Real.log (p : ℝ) / p)
  let B := ∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)
  have hA0 : 0 ≤ A := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _)))
  have hB0 : 0 ≤ B := sum_nonneg (fun q hq => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _)))
  have hA : A ≤ C₁ / v := by
    calc
      _ ≤ (v⁻¹) ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p :=
        halasz_prime_coefficient_square_mass P _ hPl
          (fun p hp => halasz_adaptive_coefficient_bound f hf hv0 (hPl p hp).pos (hP p hp).2.1)
      _ ≤ (v⁻¹) ^ 2 * (C₁ * v) := mul_le_mul_of_nonneg_left hpMass (sq_nonneg _)
      _ = _ := by field_simp
  have hB : B ≤ C₂ * v := by
    have hb := halasz_prime_coefficient_square_mass Q f hQl (fun q hq => hf q (hQl q hq).pos)
    simpa only [one_pow, one_mul] using hb.trans (by simpa only [one_pow, one_mul] using hqMass)
  have hAB : A * B ≤ C₁ * C₂ := by
    calc
      _ ≤ (C₁ / v) * (C₂ * v) := mul_le_mul hA hB hB0 (by positivity)
      _ = _ := by field_simp
  have hs := Real.sqrt_le_sqrt hAB
  rw [Real.sqrt_mul hA0] at hs
  exact hs

end TwoPointCorrelations

end OAI
end U47_3

section U47_4
namespace OAI

namespace TwoPointCorrelations

open Finset Complex MeasureTheory
open Erdos970 (VerticalIntegral VerticalIntegral')
open scoped Classical 

lemma halasz_vertical_integral_norm (G : ℂ → ℂ) :
    ‖VerticalIntegral' G 1‖ ≤ ‖∫ t : ℝ, G (1 + (t : ℂ) * I)‖ := by
  have hnorm : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, norm_mul, norm_I,
    one_mul, Complex.ofReal_one]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

theorem halasz_prime_triple_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N : ℕ) (x T A W R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q))
          (halaszSmoothFunction f N)) n‖ ≤
      (C * x * A) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := halasz_prime_window_middle
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N x T A W R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
    (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (halaszSmoothFunction f N))
  let D := halaszPrimePolynomial P a
  let E := halaszPrimePolynomial Q b
  let F := fun t : ℝ => LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (halasz_finite_LSeries_summable P _ _).convolution
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (halasz_finite_LSeries_summable P _ _)
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t)),
      LSeries_convolution' (halasz_finite_LSeries_summable Q _ _)
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t),
      halasz_finite_LSeries, halasz_finite_LSeries,
      halasz_prime_polynomial_series P a hPl t, halasz_prime_polynomial_series Q b hQ t]
    dsimp [D, E, F]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < (m : ℝ) / x := div_pos hmR hx
  have hδ1 : (m : ℝ) / x ≤ 1 := (div_le_one hx).mpr hmx
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hpMass : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hqMass : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le)) (Nat.cast_nonneg _))
  have hint : Integrable (fun t : ℝ => D t * E t * F t *
      halaszPerronWindowKernel x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using halasz_LSeries_window_integrable c hc hx hδ
  have htail := halasz_window_integral_truncate D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (halasz_prime_polynomial_bounded P a hPl ha)
    (fun t => by simpa only [one_mul] using halasz_prime_polynomial_bounded Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A hx hδ hδ1 hBT hA P Q hP hQ a b F hFA
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    halasz_triple_coefficient_bound _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (halasz_smooth_oneBounded f hbound N) n
  have hboundary (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖c n‖ ≤ R * Real.log (x + m) ^ 2 := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnle : (n : ℝ) ≤ x + m := by
      have hh : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast (mem_Icc.mp hn).2
      linarith [Nat.floor_le hx.le]
    exact (hcoeff n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log (by positivity) hnle) 2) hR)
  have hunsmooth := halasz_window_unsmoothing c hc hx m hm hxnat hboundary
  have hnorm := halasz_vertical_integral_norm
    (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, halaszPrimePolynomial] at htail hnorm
  linarith

end TwoPointCorrelations

end OAI
end U47_4

section U47_5
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

theorem halasz_log_phase_bound : ∃ C : ℝ, 1≤C ∧ ∀ N H : ℕ,
    1≤N → H≤N → ∀ a t lam : ℝ, a∈Set.Icc (0:ℝ) 1 → 49/100≤lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |t|=(N:ℝ)^lam →
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log ((N:ℝ)+a+n):ℝ):ℂ))‖≤
      (N:ℝ)*(C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)))+
        4*(N:ℝ)^(2/3:ℝ) := by
  obtain ⟨R₁,hR₁⟩ := halasz_bounded_log_polynomial
  obtain ⟨R₂,hR₂⟩ := halasz_large_log_polynomial_saving
  let R := max R₁ R₂
  let C : ℝ := (R+200:ℝ)^6
  have hC : 1≤C := by
    dsimp only [C]
    exact one_le_pow₀ (by have := (Nat.cast_nonneg R : (0:ℝ)≤R); linarith)
  refine ⟨C,hC,?_⟩
  intro N H hN hH a t lam ha hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hlam0 : 0<lam := by linarith
  have hlam1 : 1≤lam+1 := by linarith
  have hC0 : 0≤C := by linarith
  have hA0 : 0≤C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)) := by positivity
  by_cases hsmall : lam≤48
  · obtain ⟨k,hk,hkhi,htay,hpoly⟩ := hR₁ lam hlam hsmall
    apply halasz_phase_from_polynomial hN hH ha (by norm_num : (0:ℝ)≤1/3)
      (by norm_num : (1/3:ℝ)≤1/3) hA0 hhalf ht
      (by convert htay using 1; ring)
    intro z hz
    have hM := halasz_short_scale_bounds hNR (by norm_num : (0:ℝ)≤1/3)
    have hp := hpoly (halaszShortScale N (1/3)) hM.1 t z N
      (halasz_short_scale_le_base hNR (by norm_num) (by norm_num)) hz.1 hz.2 ht hM.2.1
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
    calc
      (R₁+182:ℝ)^6 ≤ C := by
        apply pow_le_pow_left₀ (by positivity)
        have hR : R₁≤R := le_max_left _ _
        have hRR : (R₁:ℝ)≤R := by exact_mod_cast hR
        linarith
      _ ≤ C*(lam+1)^6 := le_mul_of_one_le_right hC0 (one_le_pow₀ hlam1)
  · have hlarge : 48≤lam := by linarith
    obtain ⟨hm,hlo,hhi,hkbound⟩ := halasz_large_degree_selection hlarge
    let m := ⌈lam/6⌉₊
    apply halasz_phase_from_polynomial (k := 12*m) hN hH ha
      (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1/3) hA0 hhalf ht
    · have hh := halasz_large_taylor_exponent (m := m) hhi
      convert hh using 1; push_cast; ring
    · intro z hz
      have hM := halasz_short_scale_bounds hNR (by norm_num : (0:ℝ)≤1/4)
      have hp := hR₂ m hm (halaszShortScale N (1/4)) hM.1 t z N lam
        (halasz_short_scale_le_base hNR (by norm_num) (by norm_num)) hz.1 hz.2
        ht hM.2.1 hlo hhi
      apply hp.trans
      apply mul_le_mul
      · calc
          (R₂+12*m+32:ℝ)^6 ≤ ((R+200:ℝ)*(lam+1))^6 := by
            apply pow_le_pow_left₀ (by positivity)
            have hR : R₂≤R := le_max_right _ _
            have hRR : (R₂:ℝ)≤R := by exact_mod_cast hR
            have hR0 : 0≤(R:ℝ) := Nat.cast_nonneg _
            have hRL : 0≤(R:ℝ)*lam := mul_nonneg hR0 hlam0.le
            dsimp only [m]
            nlinarith
          _ = C*(lam+1)^6 := by rw [mul_pow]
      · apply Real.rpow_le_rpow_of_exponent_le hNR
        rw [neg_div,neg_div]
        apply neg_le_neg
        apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<10^8*lam^2)
        nlinarith [sq_nonneg lam]
      · exact Real.rpow_nonneg hN0.le _
      · positivity

end TwoPointCorrelations

end OAI
end U47_5

section U47_6
namespace OAI

namespace TwoPointCorrelations

open Finset Complex MeasureTheory
open Erdos970 (VerticalIntegral VerticalIntegral')
open scoped Classical 

theorem halasz_bounded_prime_triple_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), OneBounded f →
    ∀ (N : ℕ) (x T A W R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q))
          (halaszSmoothFunction f N)) n‖ ≤
      (C * x * A) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := halasz_prime_window_middle
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hbound N x T A W R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
    (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (halaszSmoothFunction f N))
  let D := halaszPrimePolynomial P a
  let E := halaszPrimePolynomial Q b
  let F := fun t : ℝ => LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (halasz_finite_LSeries_summable P _ _).convolution
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_bounded_smooth_summable f hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (halasz_finite_LSeries_summable P _ _)
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_bounded_smooth_summable f hbound N t)),
      LSeries_convolution' (halasz_finite_LSeries_summable Q _ _)
        (halasz_bounded_smooth_summable f hbound N t),
      halasz_finite_LSeries, halasz_finite_LSeries,
      halasz_prime_polynomial_series P a hPl t, halasz_prime_polynomial_series Q b hQ t]
    dsimp [D, E, F]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < (m : ℝ) / x := div_pos hmR hx
  have hδ1 : (m : ℝ) / x ≤ 1 := (div_le_one hx).mpr hmx
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hpMass : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hqMass : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le)) (Nat.cast_nonneg _))
  have hint : Integrable (fun t : ℝ => D t * E t * F t *
      halaszPerronWindowKernel x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using halasz_LSeries_window_integrable c hc hx hδ
  have htail := halasz_window_integral_truncate D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (halasz_prime_polynomial_bounded P a hPl ha)
    (fun t => by simpa only [one_mul] using halasz_prime_polynomial_bounded Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A hx hδ hδ1 hBT hA P Q hP hQ a b F hFA
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    halasz_triple_coefficient_bound _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (halasz_smooth_oneBounded f hbound N) n
  have hboundary (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖c n‖ ≤ R * Real.log (x + m) ^ 2 := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnle : (n : ℝ) ≤ x + m := by
      have hh : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast (mem_Icc.mp hn).2
      linarith [Nat.floor_le hx.le]
    exact (hcoeff n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log (by positivity) hnle) 2) hR)
  have hunsmooth := halasz_window_unsmoothing c hc hx m hm hxnat hboundary
  have hnorm := halasz_vertical_integral_norm
    (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, halaszPrimePolynomial] at htail hnorm
  linarith

end TwoPointCorrelations

end OAI
end U47_6

section U47_7
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def halaszGroupedDouble (f : ℕ → ℂ) (N : ℕ) (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
    (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))

lemma halasz_prime_convolution_trivial (f : ℕ → ℂ) (hf : OneBounded f)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖halaszPrimeConvolution f N‖ ≤ (N : ℝ) * (Real.log N + halaszMertensConstant) := by
  have hp := halasz_prime_set_bound f hf N ((Icc 1 N).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2)
  have hs : (Icc 1 N).filter Nat.Prime = sievePrimesUpTo (N : ℝ) := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  change ‖halaszPrimeConvolution f N‖ ≤ _ at hp
  rw [hs] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (halasz_prime_prefix_mass_le (by exact_mod_cast hN)) (Nat.cast_nonneg _))

lemma halasz_prime_convolution_div_log (f : ℕ → ℂ) (hf : OneBounded f)
    {M : ℕ} {y : ℝ} (hy : 2 ≤ y) (hMy : (M : ℝ) ≤ y) :
    ‖halaszPrimeConvolution f M / (Real.log y : ℂ)‖ ≤
      (1 + halaszMertensConstant / Real.log 2) * y := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hly : 0 < Real.log y := htwo.trans_le hlog
  have hMertens := halaszMertensConstant_nonneg
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hly]
  by_cases hM : M = 0
  · subst M
    simp only [halaszPrimeConvolution, Icc_eq_empty_of_lt (by omega : 0 < 1),
      filter_empty, sum_empty, norm_zero, zero_div]
    positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hLM : Real.log (M : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hM)) hMy
    calc
      _ ≤ ((M : ℝ) * (Real.log M + halaszMertensConstant)) / Real.log y :=
        div_le_div_of_nonneg_right (halasz_prime_convolution_trivial f hf hM1) hly.le
      _ ≤ (y * (Real.log y + halaszMertensConstant)) / Real.log y := by
        apply div_le_div_of_nonneg_right _ hly.le
        exact mul_le_mul hMy (add_le_add hLM le_rfl)
          (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hMertens) (by linarith)
      _ = (1 + halaszMertensConstant / Real.log y) * y := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hMertens htwo hlog)

theorem halasz_grouped_double_trivial : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (N : ℕ) (v : ℝ), 0 < N → Real.log 2 ≤ v →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      ‖halaszGroupedDouble f N P‖ ≤ C * N * v := by
  let K := 1 + halaszMertensConstant / Real.log 2
  let L := 1 + 2 * halaszMertensConstant / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K * L, mul_pos hK hL, ?_⟩
  intro f hf N v hN hv P hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := halasz_log_band_mass_linear hN0 hv P hP
  have hp (p : ℕ) (hp : p ∈ P) :
      ‖(Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ ≤
        K * N * (Real.log (p : ℝ) / p) := by
    have hprime := (hP p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hy : (2 : ℝ) ≤ (N : ℝ) / p :=
      (Real.log_le_log_iff (by norm_num) hy0).mp (hv.trans (hP p hp).2.1)
    have hquot : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
    calc
      _ ≤ Real.log (p : ℝ) * 1 * (K * ((N : ℝ) / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf p hprime.pos) (by positivity))
          (halasz_prime_convolution_div_log f hf hy hquot) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ := norm_sum_le _ _
    _ ≤ K * N * ∑ p ∈ P, Real.log (p : ℝ) / p := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ K * N * (L * v) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U47_7

section U47_8
namespace OAI

namespace TwoPointCorrelations

open Finset Complex MeasureTheory
open Erdos970 (VerticalIntegral VerticalIntegral')
open scoped Classical 

theorem halasz_prime_triple_exception : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N : ℕ) (x T A W τ R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q))
          (halaszSmoothFunction f N)) n‖ ≤
      (C * x * (A+W/(1+|τ|))) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := halasz_prime_window_exception
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N x T A W τ R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
    (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (halaszSmoothFunction f N))
  let D := halaszPrimePolynomial P a
  let E := halaszPrimePolynomial Q b
  let F := fun t : ℝ => LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (halasz_finite_LSeries_summable P _ _).convolution
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (halasz_finite_LSeries_summable P _ _)
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t)),
      LSeries_convolution' (halasz_finite_LSeries_summable Q _ _)
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t),
      halasz_finite_LSeries, halasz_finite_LSeries,
      halasz_prime_polynomial_series P a hPl t, halasz_prime_polynomial_series Q b hQ t]
    dsimp [D, E, F]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < (m : ℝ) / x := div_pos hmR hx
  have hδ1 : (m : ℝ) / x ≤ 1 := (div_le_one hx).mpr hmx
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hpMass : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hqMass : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le)) (Nat.cast_nonneg _))
  have hint : Integrable (fun t : ℝ => D t * E t * F t *
      halaszPerronWindowKernel x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using halasz_LSeries_window_integrable c hc hx hδ
  have htail := halasz_window_integral_truncate D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (halasz_prime_polynomial_bounded P a hPl ha)
    (fun t => by simpa only [one_mul] using halasz_prime_polynomial_bounded Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A W τ hx hδ hδ1 hBT hA hW P Q hP hQ a b F
    hint.integrableOn hFA (fun t _ => hFW t)
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    halasz_triple_coefficient_bound _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (halasz_smooth_oneBounded f hbound N) n
  have hboundary (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖c n‖ ≤ R * Real.log (x + m) ^ 2 := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnle : (n : ℝ) ≤ x + m := by
      have hh : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast (mem_Icc.mp hn).2
      linarith [Nat.floor_le hx.le]
    exact (hcoeff n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log (by positivity) hnle) 2) hR)
  have hunsmooth := halasz_window_unsmoothing c hc hx m hm hxnat hboundary
  have hnorm := halasz_vertical_integral_norm
    (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, halaszPrimePolynomial] at htail hnorm
  linarith

end TwoPointCorrelations

end OAI
end U47_8

section U47_9
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

theorem halasz_log_dirichlet_block : ∃ C : ℝ, 1≤C ∧ ∀ N H : ℕ,
    1≤N → H≤N → ∀ a : ℝ, a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ,
    2/3≤s.re → ∀ L lam : ℝ, 0<L → 1≤Real.log N →
    L=lam*Real.log N → 49/100≤lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |s.im|=(N:ℝ)^lam →
    ‖∑ n∈range H,(((N:ℝ)+a+n:ℝ):ℂ)^(-s)‖≤
      C*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)+4 := by
  obtain ⟨C,hC,hphase⟩ := halasz_log_phase_bound
  refine ⟨C,hC,?_⟩
  intro N H hN hH a ha s hσ L lam hL hy hLy hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hx : 0<(N:ℝ)+a := by linarith [ha.1]
  have hlam0 : 0<lam := by linarith
  have hlamL : lam≤L := by nlinarith
  let δ := max (1-s.re) 0
  let η := 1/((10^15:ℝ)*lam^2)
  let A := C*(lam+1)^6*(N:ℝ)^(-η)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hw := halasz_weighted_log_prefix hx s (by linarith : 0≤s.re) H
    ((N:ℝ)*A+4*(N:ℝ)^(2/3:ℝ)) (fun n hn => by
      have hh := hphase N n hN (hn.trans hH) a (-s.im) lam ha hlam hhalf
        (by simpa only [abs_neg] using ht)
      simpa only [A,η,neg_div] using hh)
  have hwbase : ((N:ℝ)+a)^(-s.re)≤(N:ℝ)^(-s.re) :=
    Real.rpow_le_rpow_of_nonpos hN0 (by linarith [ha.1]) (by linarith)
  apply hw.trans
  apply (mul_le_mul_of_nonneg_right hwbase (by positivity)).trans
  have hmain : (N:ℝ)^(-s.re)*((N:ℝ)*A)=
      C*(lam+1)^6*Real.exp ((1-s.re)*Real.log N-
        (Real.log N)^3/((10^15:ℝ)*L^2)) := by
    have hp : (N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)=
        (N:ℝ)^(1-s.re-η) := by
      calc
        _ = (N:ℝ)^(-s.re+1)*(N:ℝ)^(-η) := by
          rw [Real.rpow_add hN0,Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
    dsimp only [A]
    calc
      _ = C*(lam+1)^6*((N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)) := by ring
      _ = C*(lam+1)^6*Real.exp ((1-s.re-η)*Real.log N) := by
        rw [hp,Real.rpow_def_of_pos hN0]
        congr 2
        ring
      _ = _ := by
        congr 2
        have he := halasz_log_cubic_identity hL (show 0<Real.log N by linarith) hLy
        dsimp only [η]
        calc
          _ = (1-s.re)*Real.log N+(-1/((10^15:ℝ)*lam^2))*Real.log N := by ring
          _ = _ := by rw [he]; ring
  have htail : (N:ℝ)^(-s.re)*(N:ℝ)^(2/3:ℝ)≤1 := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hNR
    linarith
  have hcubic : (1-s.re)*Real.log N-(Real.log N)^3/((10^15:ℝ)*L^2)≤
      (10^9:ℝ)*δ^(3/2:ℝ)*L := by
    have hh := halasz_cubic_maximum (show 0≤δ from le_max_right _ _)
      (show 0≤Real.log N by linarith) hL
    have hm := mul_le_mul_of_nonneg_right (show 1-s.re≤δ from le_max_left _ _)
      (show 0≤Real.log N by linarith)
    linarith
  have hcoef : C*(lam+1)^6≤C*(L+1)^6 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 6) (by linarith)
  have hresult := mul_le_mul hcoef (Real.exp_le_exp.mpr hcubic)
    (Real.exp_pos _).le (by positivity : 0≤C*(L+1)^6)
  rw [mul_add,hmain]
  nlinarith only [hresult,htail]

end TwoPointCorrelations

end OAI
end U47_9

section U47_10
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical 

theorem halasz_grouped_double_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N m : ℕ) (v T A W : ℝ), 2 ≤ N → 0 < m → m ≤ N → Real.log 2 ≤ v →
      B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖halaszGroupedDouble f N P‖ ≤ C * N * A +
        C * N * v * W / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₀, B, hC₀, hB, htriple⟩ := halasz_prime_triple_estimate
  obtain ⟨K, hK, hweights⟩ := halasz_band_mean_square_weights
  let U := 1 + 2 * halaszMertensConstant / Real.log 2
  let V := 2 + halaszMertensConstant / Real.log 2
  let C := 2 * C₀ * K + 80 * U * V
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m v T A W hN hm hmN hv hBT hA hW P hP hFA hFW
  let x : ℝ := (N : ℝ) + 1 / 2
  let Q := sievePrimesUpTo (Real.exp (2 * v))
  let a := fun p : ℕ => f p / (Real.log ((N : ℝ) / p) : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 2 * N := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hv0 : 0 < v := htwo.trans_le hv
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ x := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    dsimp [x]
    linarith
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hPb : ∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) < 2 * v := fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => sievePrimesUpTo_prime _ q hq
  have hQb : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v) := fun q hq =>
    ⟨hQl q hq, sievePrimesUpTo_le _ (Real.exp_pos _).le q hq⟩
  have hPsub : P ⊆ Icc 1 N := by
    intro p hp
    have he := (halasz_log_band_endpoints hN0 (hPl p hp) (hP p hp).2.2.1 (hP p hp).2.2.2).2
    have hdiv : (N : ℝ) / Real.exp v ≤ N :=
      div_le_self hN0.le (Real.one_le_exp_iff.mpr hv0.le)
    exact mem_Icc.mpr ⟨(hPl p hp).pos, by exact_mod_cast he.trans hdiv⟩
  have hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q := by
    intro p hp q hq hqN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hcut : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hupper := (Real.log_lt_iff_lt_exp hy0).mp (hP p hp).2.2.2
    have hqr : (q : ℝ) ≤ Real.exp (2 * v) := (by exact_mod_cast hqN : (q : ℝ) ≤ ((N / p : ℕ) : ℝ)).trans
      (hcut.trans hupper.le)
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hqr), hq⟩
  have ha : ∀ p ∈ P, ‖a p‖ ≤ v⁻¹ := fun p hp =>
    halasz_adaptive_coefficient_bound f hbound hv0 (hPl p hp).pos (hP p hp).2.2.1
  have hb : ∀ q ∈ Q, ‖f q‖ ≤ 1 := fun q hq => hbound q (hQl q hq).pos
  have hestimate := htriple f hf1 hf hbound N x T A W (v⁻¹) m hx hm hmle
    (modFive_half_cutoff_nonnat N) hBT hA hW (inv_nonneg.mpr hv0.le) P Q
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hQl a f ha hb hFA hFW
  have heqa : (fun p : ℕ => (Real.log (p : ℝ) : ℂ) * a p) =
      fun p : ℕ => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ) := by
    funext p
    dsimp [a]
    ring
  rw [show ⌊x⌋₊ = N from modFive_half_cutoff_floor N, heqa,
    halasz_grouped_triple_prefix f N P Q hPsub hQl hcover] at hestimate
  have hweight := hweights f hbound N v hN0 hv P Q hPb hQb
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U * v :=
    halasz_log_band_mass_linear hN0 hv P hPb
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ V * v := by
    have hq := halasz_prime_set_mass_le (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQb
    rw [Real.log_exp] at hq
    have hscale := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ halaszMertensConstant / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hscale
    dsimp [V]
    linarith
  have hp0 : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hq0 : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _))
  have hsmall : v⁻¹ * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U := by
    apply (mul_le_mul_of_nonneg_left hpMass (inv_nonneg.mpr hv0.le)).trans_eq
    field_simp
  have hprod : (v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
      (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ U * (V * v) :=
    mul_le_mul hsmall hqMass hq0 hU.le
  have hlog : Real.log (x + m) ^ 2 ≤ Real.log (3 * N) ^ 2 := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    apply pow_le_pow_left₀ (Real.log_nonneg (by dsimp [x]; linarith))
    exact Real.log_le_log (by positivity) (by dsimp [x]; linarith)
  have hcmain : 2 * C₀ * K ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 80 * U * V by positivity]
  have hctail : 80 * U * V ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 * C₀ * K by positivity]
  change ‖halaszGroupedDouble f N P‖ ≤ _ at hestimate ⊢
  calc
    _ ≤ _ := hestimate
    _ ≤ (C₀ * (2 * N) * A) * K +
        40 * (2 * N) * (U * (V * v)) * W / ((m / x) * T) +
        v⁻¹ * Real.log (3 * N) ^ 2 * m := by
      apply add_le_add
      · apply add_le_add
        · calc
            _ ≤ (C₀ * x * A) * K := mul_le_mul_of_nonneg_left hweight (by positivity)
            _ ≤ _ := by gcongr
        · calc
            _ = (40 * x * W / ((m / x) * T)) *
                ((v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
                  (∑ q ∈ Q, Real.log (q : ℝ) / q)) := by ring
            _ ≤ (40 * x * W / ((m / x) * T)) * (U * (V * v)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ ≤ (40 * (2 * N) * W / ((m / x) * T)) * (U * (V * v)) := by
              gcongr
            _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hv0.le)) (Nat.cast_nonneg m)
    _ ≤ C * N * A + C * N * v * W / ((m / x) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_right hcmain (show 0 ≤ (N : ℝ) * A by positivity)
      have hlast := mul_le_mul_of_nonneg_right hctail
        (show 0 ≤ (N : ℝ) * v * W / ((m / x) * T) by positivity)
      ring_nf at hfirst hlast ⊢
      linarith

end TwoPointCorrelations

end OAI
end U47_10

section U47_11
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def halaszMixedGrouped (G B : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (Real.log (p:ℝ):ℂ)*G p*
    (halaszMixedPrimeConvolution G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))

lemma halasz_mixed_prime_term_bound (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (N p : ℕ) (hp : p.Prime) :
    ‖(Real.log (p:ℝ):ℂ)*G p*(∑ m ∈ Icc 1 (N/p), B m)‖ ≤
      (N:ℝ)*(Real.log (p:ℝ)/p) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hdiv : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p:ℝ)*1*((N/p:ℕ):ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hG p hp.pos) hlog)
        (halasz_bounded_prefix_norm B hB (N/p)) (norm_nonneg _) (by positivity)
    _ ≤ Real.log (p:ℝ)*((N:ℝ)/p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hlog
    _ = _ := by ring

lemma halasz_mixed_convolution_trivial (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) {N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    ‖halaszMixedPrimeConvolution G B N L N‖ ≤
      (N:ℝ)*(Real.log N+halaszMertensConstant) := by
  unfold halaszMixedPrimeConvolution
  calc
    _ ≤ (N:ℝ)*∑ p ∈ mrtPrimeBand L N, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        halasz_mixed_prime_term_bound G B hG hB N p (mrtPrimeBand_prime hp)))
    _ ≤ (N:ℝ)*∑ p ∈ sievePrimesUpTo (N:ℝ), Real.log (p:ℝ)/p := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast
          (sievePrimesUpTo_prime (N:ℝ) p hp).one_le)) (Nat.cast_nonneg p))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (halasz_prime_prefix_mass_le (by exact_mod_cast hN)) (Nat.cast_nonneg N)

lemma halasz_mixed_convolution_div_log (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (L : ℝ) {M : ℕ} {y : ℝ} (hy : 2 ≤ y) (hMy : (M:ℝ) ≤ y) :
    ‖halaszMixedPrimeConvolution G B M L M/(Real.log y:ℂ)‖ ≤
      (1+halaszMertensConstant/Real.log 2)*y := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hly : 0 < Real.log y := htwo.trans_le hlog
  have hC := halaszMertensConstant_nonneg
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hly]
  by_cases hM : M = 0
  · subst M
    norm_num only [Nat.cast_zero]
    have he : mrtPrimeBand L 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hle := sievePrimesUpTo_le 0 (by norm_num) p (mem_sdiff.mp hp).1
      have hpos : (0:ℝ)<p := by exact_mod_cast (mrtPrimeBand_prime hp).pos
      linarith
    rw [show halaszMixedPrimeConvolution G B 0 L (0:ℝ) = 0 by
      simp only [halaszMixedPrimeConvolution,he,sum_empty]]
    rw [norm_zero,zero_div]
    positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
  have hLM : Real.log (M:ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hM)) hMy
  calc
    _ ≤ ((M:ℝ)*(Real.log M+halaszMertensConstant))/Real.log y :=
      div_le_div_of_nonneg_right (halasz_mixed_convolution_trivial G B hG hB hM1 L) hly.le
    _ ≤ (y*(Real.log y+halaszMertensConstant))/Real.log y := by
      apply div_le_div_of_nonneg_right _ hly.le
      exact mul_le_mul hMy (add_le_add hLM le_rfl)
        (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hC) (by linarith)
    _ = (1+halaszMertensConstant/Real.log y)*y := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_left hC htwo hlog)) (by linarith)

theorem halasz_mixed_grouped_trivial : ∃ C : ℝ, 0 < C ∧
    ∀ G B : ℕ → ℂ, OneBounded G → OneBounded B → ∀ (N : ℕ) (L v : ℝ),
      0 < N → Real.log 2 ≤ v → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N:ℝ)/p) ∧ Real.log ((N:ℝ)/p) < 2*v) →
      ‖halaszMixedGrouped G B N L P‖ ≤ C*N*v := by
  let K := 1+halaszMertensConstant/Real.log 2
  let D := 1+2*halaszMertensConstant/Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC := halaszMertensConstant_nonneg
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨K*D,mul_pos hK hD,?_⟩
  intro G B hG hB N L v hN hv P hP
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hm := halasz_log_band_mass_linear hN0 hv P hP
  have hp (p:ℕ) (hp:p∈P) :
      ‖(Real.log (p:ℝ):ℂ)*G p*
        (halaszMixedPrimeConvolution G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))‖ ≤
        K*N*(Real.log (p:ℝ)/p) := by
    have hprime := (hP p hp).1
    have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
    have hy0 : 0 < (N:ℝ)/p := div_pos hN0 hp0
    have hy : (2:ℝ) ≤ (N:ℝ)/p :=
      (Real.log_le_log_iff (by norm_num) hy0).mp (hv.trans (hP p hp).2.1)
    have hquot : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
    calc
      _ ≤ Real.log (p:ℝ)*1*(K*((N:ℝ)/p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hG p hprime.pos) (by positivity))
          (halasz_mixed_convolution_div_log G B hG hB L hy hquot) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p:ℝ):ℂ)*G p*
        (halaszMixedPrimeConvolution G B (N/p) L ((N/p:ℕ):ℝ)/(Real.log ((N:ℝ)/p):ℂ))‖ := norm_sum_le _ _
    _ ≤ K*N*∑ p ∈ P, Real.log (p:ℝ)/p := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ K*N*(D*v) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U47_11

section U47_12
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical 

theorem halasz_grouped_double_exception : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N m : ℕ) (v T A W τ : ℝ), 2 ≤ N → 0 < m → m ≤ N → Real.log 2 ≤ v →
      B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖halaszGroupedDouble f N P‖ ≤ C * N * (A+W/(1+|τ|)) +
        C * N * v * W / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₀, B, hC₀, hB, htriple⟩ := halasz_prime_triple_exception
  obtain ⟨K, hK, hweights⟩ := halasz_band_mean_square_weights
  let U := 1 + 2 * halaszMertensConstant / Real.log 2
  let V := 2 + halaszMertensConstant / Real.log 2
  let C := 2 * C₀ * K + 80 * U * V
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m v T A W τ hN hm hmN hv hBT hA hW P hP hFA hFW
  let x : ℝ := (N : ℝ) + 1 / 2
  let Q := sievePrimesUpTo (Real.exp (2 * v))
  let a := fun p : ℕ => f p / (Real.log ((N : ℝ) / p) : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 2 * N := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hv0 : 0 < v := htwo.trans_le hv
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ x := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    dsimp [x]
    linarith
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hPb : ∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) < 2 * v := fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => sievePrimesUpTo_prime _ q hq
  have hQb : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v) := fun q hq =>
    ⟨hQl q hq, sievePrimesUpTo_le _ (Real.exp_pos _).le q hq⟩
  have hPsub : P ⊆ Icc 1 N := by
    intro p hp
    have he := (halasz_log_band_endpoints hN0 (hPl p hp) (hP p hp).2.2.1 (hP p hp).2.2.2).2
    have hdiv : (N : ℝ) / Real.exp v ≤ N :=
      div_le_self hN0.le (Real.one_le_exp_iff.mpr hv0.le)
    exact mem_Icc.mpr ⟨(hPl p hp).pos, by exact_mod_cast he.trans hdiv⟩
  have hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q := by
    intro p hp q hq hqN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hcut : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hupper := (Real.log_lt_iff_lt_exp hy0).mp (hP p hp).2.2.2
    have hqr : (q : ℝ) ≤ Real.exp (2 * v) := (by exact_mod_cast hqN : (q : ℝ) ≤ ((N / p : ℕ) : ℝ)).trans
      (hcut.trans hupper.le)
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hqr), hq⟩
  have ha : ∀ p ∈ P, ‖a p‖ ≤ v⁻¹ := fun p hp =>
    halasz_adaptive_coefficient_bound f hbound hv0 (hPl p hp).pos (hP p hp).2.2.1
  have hb : ∀ q ∈ Q, ‖f q‖ ≤ 1 := fun q hq => hbound q (hQl q hq).pos
  have hestimate := htriple f hf1 hf hbound N x T A W τ (v⁻¹) m hx hm hmle
    (modFive_half_cutoff_nonnat N) hBT hA hW (inv_nonneg.mpr hv0.le) P Q
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hQl a f ha hb hFA hFW
  have heqa : (fun p : ℕ => (Real.log (p : ℝ) : ℂ) * a p) =
      fun p : ℕ => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ) := by
    funext p
    dsimp [a]
    ring
  rw [show ⌊x⌋₊ = N from modFive_half_cutoff_floor N, heqa,
    halasz_grouped_triple_prefix f N P Q hPsub hQl hcover] at hestimate
  have hweight := hweights f hbound N v hN0 hv P Q hPb hQb
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U * v :=
    halasz_log_band_mass_linear hN0 hv P hPb
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ V * v := by
    have hq := halasz_prime_set_mass_le (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQb
    rw [Real.log_exp] at hq
    have hscale := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ halaszMertensConstant / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hscale
    dsimp [V]
    linarith
  have hp0 : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hq0 : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _))
  have hsmall : v⁻¹ * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U := by
    apply (mul_le_mul_of_nonneg_left hpMass (inv_nonneg.mpr hv0.le)).trans_eq
    field_simp
  have hprod : (v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
      (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ U * (V * v) :=
    mul_le_mul hsmall hqMass hq0 hU.le
  have hlog : Real.log (x + m) ^ 2 ≤ Real.log (3 * N) ^ 2 := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    apply pow_le_pow_left₀ (Real.log_nonneg (by dsimp [x]; linarith))
    exact Real.log_le_log (by positivity) (by dsimp [x]; linarith)
  have hcmain : 2 * C₀ * K ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 80 * U * V by positivity]
  have hctail : 80 * U * V ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 * C₀ * K by positivity]
  change ‖halaszGroupedDouble f N P‖ ≤ _ at hestimate ⊢
  calc
    _ ≤ _ := hestimate
    _ ≤ (C₀ * (2 * N) * (A+W/(1+|τ|))) * K +
        40 * (2 * N) * (U * (V * v)) * W / ((m / x) * T) +
        v⁻¹ * Real.log (3 * N) ^ 2 * m := by
      apply add_le_add
      · apply add_le_add
        · calc
            _ ≤ (C₀ * x * (A+W/(1+|τ|))) * K := mul_le_mul_of_nonneg_left hweight (by positivity)
            _ ≤ _ := by gcongr
        · calc
            _ = (40 * x * W / ((m / x) * T)) *
                ((v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
                  (∑ q ∈ Q, Real.log (q : ℝ) / q)) := by ring
            _ ≤ (40 * x * W / ((m / x) * T)) * (U * (V * v)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ ≤ (40 * (2 * N) * W / ((m / x) * T)) * (U * (V * v)) := by
              gcongr
            _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hv0.le)) (Nat.cast_nonneg m)
    _ ≤ C * N * (A+W/(1+|τ|)) + C * N * v * W / ((m / x) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_right hcmain (show 0 ≤ (N : ℝ) * (A+W/(1+|τ|)) by positivity)
      have hlast := mul_le_mul_of_nonneg_right hctail
        (show 0 ≤ (N : ℝ) * v * W / ((m / x) * T) by positivity)
      ring_nf at hfirst hlast ⊢
      linarith

end TwoPointCorrelations

end OAI
end U47_12

section U47_13
namespace OAI

namespace TwoPointCorrelations

open Finset Complex

theorem halasz_dyadic_dirichlet : ∃ C : ℝ, 1≤C ∧ ∀ K : ℕ, ∀ L : ℝ,
    1≤L → (K:ℝ)*Real.log 2≤(100/49:ℝ)*L → ∀ a : ℝ,
    a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ, 2/3≤s.re → |s.im|=Real.exp L →
    max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
    ‖∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖≤
      ((K:ℝ)+1)*C*(L+1)^6 := by
  obtain ⟨C₀,hC₀,hblock⟩ := halasz_log_dirichlet_block
  let D := (10^9:ℝ)*(4:ℝ)^(3/2:ℝ)
  let C := C₀*Real.exp D+8
  have hCE : 0≤C₀*Real.exp D := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hC : 1≤C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro K L hL hKL a ha s hσ ht hδ
  have hL0 : 0<L := by linarith
  have hpow : 1≤(L+1)^6 := one_le_pow₀ (by linarith)
  have hB0 : 0≤C*(L+1)^6 := by positivity
  let f : ℕ → ℂ := fun n => if n=0 then 0 else (((n:ℝ)+a:ℝ):ℂ)^(-s)
  have hf0 : ‖f 0‖≤C*(L+1)^6 := by simpa [f] using hB0
  have hblocks : ∀ k<K, ∀ H : ℕ, H≤2^k →
      ‖∑ i∈range H,f (2^k+i)‖≤C*(L+1)^6 := by
    intro k hk H hH
    have hNk : 1≤2^k := Nat.one_le_pow _ _ (by norm_num)
    have heq : (∑ i∈range H,f (2^k+i))=
        ∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s) := by
      apply sum_congr rfl
      intro i _
      have hn : 2^k+i≠0 := by omega
      simp only [f,ite_eq_right hn,Nat.cast_add]
      congr 2
      ring
    rw [heq]
    by_cases hsmall : k<3
    · have hNH : H≤4 := by interval_cases k <;> norm_num at hH ⊢ <;> omega
      have hs : ‖∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s)‖≤H := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _i∈range H,(1:ℝ) := by
            apply sum_le_sum
            intro i _
            have hx : (1:ℝ)≤((2^k:ℕ):ℝ)+a+i := by
              have hNR : (1:ℝ)≤(2^k:ℕ) := by exact_mod_cast hNk
              have hi : (0:ℝ)≤ i := Nat.cast_nonneg _
              linarith [ha.1]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith :
              (0:ℝ)<((2^k:ℕ):ℝ)+a+i)]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
          _ = _ := by simp
      have hHR : (H:ℝ)≤4 := by exact_mod_cast hNH
      have hCB : 8≤C*(L+1)^6 := by
        have hC8 : 8≤C := by dsimp only [C]; linarith
        nlinarith
      linarith
    · have hk3 : 3≤k := by omega
      obtain ⟨hlog,hhalf⟩ := halasz_dyadic_size hk3
      have hy : 0<Real.log ((2^k:ℕ):ℝ) := by linarith
      let lam := L/Real.log ((2^k:ℕ):ℝ)
      have hLy : L=lam*Real.log ((2^k:ℕ):ℝ) := by dsimp only [lam]; field_simp
      have hlam : 49/100≤lam := by
        apply (le_div_iff₀ hy).mpr
        have hkR : (k:ℝ)≤K := by exact_mod_cast hk.le
        have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
        have hh := mul_le_mul_of_nonneg_right hkR hlog2
        rw [halasz_dyadic_log]
        nlinarith
      have ht' : |s.im|=((2^k:ℕ):ℝ)^lam := by
        rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<(2^k:ℕ)),ht]
        congr 1
        dsimp only [lam]
        field_simp
      have hb := hblock (2^k) H hNk hH a ha s hσ L lam hL0 hlog hLy hlam hhalf ht'
      have hcost := halasz_weak_strip_cost (show 0≤max (1-s.re) 0 from le_max_right _ _) hL0 hδ
      have hexp : Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤Real.exp D := by
        apply Real.exp_le_exp.mpr
        dsimp only [D]
        nlinarith
      have hc : C₀*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤
          C₀*(L+1)^6*Real.exp D := mul_le_mul_of_nonneg_left hexp (by positivity)
      apply hb.trans
      dsimp only [C]
      nlinarith
  have hp := halasz_dyadic_prefix f hB0 hf0 K hblocks (2^K) le_rfl
  have heq : (∑ n∈range (2^K),f n)=
      ∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s) := by
    have hK : 2^K=(2^K-1)+1 := by have := Nat.one_le_pow K 2 (by norm_num); omega
    rw [hK,sum_range_succ']
    simp only [f,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,ite_true,Nat.add_sub_cancel,Complex.ofReal_add,
      Nat.cast_zero,add_zero]
  rw [heq] at hp
  simpa only [mul_assoc] using hp

end TwoPointCorrelations

end OAI
end U47_13

section U47_14
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

theorem halasz_double_convolution_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → OneBounded f →
    ∀ (N m : ℕ) (L T V W M : ℝ), 2 ≤ N → 0 < m → m ≤ N →
      1 ≤ L → T ^ 2 ≤ L → B ≤ T → Real.log N ≤ V → 0 ≤ W → 0 ≤ M →
      (∀ t ∈ Set.Icc (-T) T,
        ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ V * Real.exp (-M)) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖halaszDoubleConvolution f N L‖ ≤
        C * N * V * (M + 1) * Real.exp (-M) +
        C * N * W * Real.log N / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        C * m * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₁, B, hC₁, hB, hanalytic⟩ := halasz_grouped_double_estimate
  obtain ⟨C₂, hC₂, htrivial⟩ := halasz_grouped_double_trivial
  obtain ⟨G, hG, hgeometric⟩ := halasz_band_saving_sum
  let D := C₁ + C₂
  let C := 1 + D * G + 2 * D + 2 / Real.log 2
  have hD : 0 < D := add_pos hC₁ hC₂
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m L T V W M hN hm hmN hL hTL hBT hNV hW hM hFA hFW
  let P := mrtPrimeBand L ((N : ℝ) / 2)
  let J := halaszBandIndex (Real.log (N : ℝ)) + 1
  let A := V * Real.exp (-M)
  let δ := (m : ℝ) / ((N : ℝ) + 1 / 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNlog : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 < Real.log (N : ℝ) := htwo.trans_le hNlog
  have hV : 0 ≤ V := hlog0.le.trans hNV
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC₁D : C₁ ≤ D := by dsimp [D]; linarith
  have hC₂D : C₂ ≤ D := by dsimp [D]; linarith
  have hPl (p : ℕ) (hp : p ∈ P) : p.Prime := mrtPrimeBand_prime hp
  have hpbounds (p : ℕ) (hp : p ∈ P) : Real.log 2 ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) ≤ Real.log (N : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hb := mrtPrimeBand_bounds (show 0 ≤ L by linarith) (by positivity) hp
    have hquot : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    exact ⟨Real.log_le_log (by norm_num) hquot,
      Real.log_le_log (div_pos hN0 hp0) (div_le_self hN0.le (by exact_mod_cast (hPl p hp).one_le))⟩
  have hpart : halaszDoubleConvolution f N L =
      ∑ j ∈ range J, halaszGroupedDouble f N (halaszPrimeBandPart P N j) := by
    exact halasz_prime_band_partition P (fun p hp => (hpbounds p hp).2) _
  have hpiece (j : ℕ) : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
      D * N * min A (halaszBandScale j) +
      D * N * halaszBandScale j * W / (δ * T) +
      (m : ℝ) / halaszBandScale j * Real.log (3 * N) ^ 2 := by
    let v := halaszBandScale j
    have hv : Real.log 2 ≤ v := halasz_band_scale_ge_log_two j
    have hv0 : 0 < v := htwo.trans_le hv
    have hPb : ∀ p ∈ halaszPrimeBandPart P N j, p.Prime ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      exact ⟨hPl p (mem_filter.mp hp).1,
        halasz_prime_band_part_bounds P (fun p hp => (hpbounds p hp).1) hp⟩
    have hPbig : ∀ p ∈ halaszPrimeBandPart P N j, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      have hpp := (mem_filter.mp hp).1
      have hb := mrtPrimeBand_bounds (show 0 ≤ L by linarith) (by positivity) hpp
      exact ⟨(hPb p hp).1, hTL.trans hb.1.le, (hPb p hp).2⟩
    have ht := htrivial f hbound N v (by omega) hv _ hPb
    have ha := hanalytic f hf1 hf hbound N m v T A W hN hm hmN hv hBT hA hW _ hPbig hFA hFW
    have htD : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤ D * N * v :=
      ht.trans (by gcongr)
    have haD : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
        D * N * A + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 :=
      ha.trans (by gcongr)
    change ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
      D * N * min A v + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2
    by_cases hvA : v ≤ A
    · rw [min_eq_right hvA]
      have herr : 0 ≤ D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 := by positivity
      linarith
    · rw [min_eq_left (le_of_not_ge hvA)]
      exact haD
  have htop : halaszBandScale J ≤ 2 * Real.log (N : ℝ) := by
    have hb := (halasz_band_scale_bounds hNlog).1
    have he : halaszBandScale J = 2 * halaszBandScale (halaszBandIndex (Real.log (N : ℝ))) := by
      dsimp [J, halaszBandScale]
      rw [pow_succ]
      ring
    rw [he]
    linarith
  have hmin := hgeometric J V M hV hM (htop.trans (by linarith))
  have hscales := (halasz_band_scale_sum_le J).trans htop
  have hinverses := halasz_band_inverse_sum_le J
  have hsum : ‖halaszDoubleConvolution f N L‖ ≤
      (D * N) * (∑ j ∈ range J, min A (halaszBandScale j)) +
      (D * N * W / (δ * T)) * (∑ j ∈ range J, halaszBandScale j) +
      ((m : ℝ) * Real.log (3 * N) ^ 2) * (∑ j ∈ range J, (halaszBandScale j)⁻¹) := by
    rw [hpart]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun j _ => hpiece j)).trans_eq
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hc1 : D * G ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have hc2 : 2 * D ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity, show 0 ≤ 2 / Real.log 2 by positivity]
  have hc3 : 2 / Real.log 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity]
  calc
    _ ≤ _ := hsum
    _ ≤ (D * N) * (G * V * (M + 1) * Real.exp (-M)) +
        (D * N * W / (δ * T)) * (2 * Real.log (N : ℝ)) +
        ((m : ℝ) * Real.log (3 * N) ^ 2) * (2 / Real.log 2) := by
      gcongr
    _ = (D * G) * N * V * (M + 1) * Real.exp (-M) +
        (2 * D) * N * W * Real.log N / (δ * T) +
        (2 / Real.log 2) * m * Real.log (3 * N) ^ 2 := by ring
    _ ≤ _ := by gcongr

end TwoPointCorrelations

end OAI
end U47_14

section U47_15
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszMixedDouble (G B : ℕ → ℂ) (N : ℕ) (R : ℝ) : ℂ :=
  halaszMixedGrouped G B N R (mrtPrimeBand R ((N:ℝ)/2))

noncomputable def halaszMixedErrorConstant (R : ℝ) : ℝ :=
  halaszPrimePowerConstant+Real.log R+halaszMertensConstant+1+Real.log 2

lemma halasz_mixed_error_nonneg {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ halaszMixedErrorConstant R := by
  have := halaszPrimePowerConstant_nonneg
  have := halaszMertensConstant_nonneg
  have := Real.log_nonneg hR
  unfold halaszMixedErrorConstant
  positivity

theorem halasz_mixed_double_error (G B : ℕ → ℂ) (hG : OneBounded G) (hB : OneBounded B)
    (N : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    ‖halaszMixedPrimeConvolution G B N R ((N:ℝ)/2)-halaszMixedDouble G B N R‖ ≤
      halaszMixedErrorConstant R*(N:ℝ)*∑ p ∈ mrtPrimeBand R ((N:ℝ)/2),
        Real.log (p:ℝ)/((p:ℝ)*Real.log ((N:ℝ)/p)) := by
  unfold halaszMixedPrimeConvolution halaszMixedDouble halaszMixedGrouped
  rw [← sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hprime := mrtPrimeBand_prime hp
  have hb := mrtPrimeBand_bounds (by linarith : 0 ≤ R) (by positivity : (0:ℝ)≤(N:ℝ)/2) hp
  have hpN : 2*p ≤ N := by exact_mod_cast (show 2*(p:ℝ)≤N by linarith)
  obtain ⟨hM,hMx,hxM⟩ := halasz_divisor_cutoff hprime.pos hpN
  have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
  have hx : 1 < (N:ℝ)/p := by
    have hh : (2:ℝ)≤(N:ℝ)/p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p:ℝ)*1*(halaszMixedErrorConstant R*((N:ℝ)/p)/Real.log ((N:ℝ)/p)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hG p hprime.pos) hlog
      · exact halasz_mixed_real_inner_approximation G B hB (N/p) hM hR hmul hx hMx hxM
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

lemma halasz_mixed_upper_truncation (G B : ℕ → ℂ) (hG : OneBounded G)
    (hB : OneBounded B) (N : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRN : R ≤ (N:ℝ)/2) :
    ‖halaszMixedPrimeConvolution G B N R N-
      halaszMixedPrimeConvolution G B N R ((N:ℝ)/2)‖ ≤
      (N:ℝ)*(Real.log 2+2*halaszMertensConstant) := by
  have hsub : mrtPrimeBand R ((N:ℝ)/2) ⊆ mrtPrimeBand R N := by
    apply sdiff_subset_sdiff_left
    exact mrt_sievePrimesUpTo_mono (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have he : mrtPrimeBand R N \ mrtPrimeBand R ((N:ℝ)/2) = mrtPrimeBand ((N:ℝ)/2) N := by
    ext p
    simp only [mrtPrimeBand,mem_sdiff]
    have hRsub := mrt_sievePrimesUpTo_mono hRN
    tauto
  unfold halaszMixedPrimeConvolution
  rw [← sum_sdiff hsub,he,add_sub_cancel_right]
  calc
    _ ≤ (N:ℝ)*∑ p ∈ mrtPrimeBand ((N:ℝ)/2) N, Real.log (p:ℝ)/p := by
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun p hp =>
        halasz_mixed_prime_term_bound G B hG hB N p (mrtPrimeBand_prime hp)))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (halasz_upper_half_prime_mass (by linarith : (2:ℝ)≤N)) (Nat.cast_nonneg N)

theorem halasz_mixed_double_mean (G B : ℕ → ℂ) (hG : OneBounded G) (hB : OneBounded B)
    (N : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRN : R ≤ (N:ℝ)/2)
    (hmul : ∀ p : ℕ, p.Prime → R < (p:ℝ) → ∀ m : ℕ, 0 < m → B (p*m)=G p*B m) :
    Real.log (N:ℝ)*‖∑ n ∈ Icc 1 N, B n‖ ≤ ‖halaszMixedDouble G B N R‖ +
      (N:ℝ)*((halaszPrimePowerConstant+Real.log R+3*halaszMertensConstant+1+Real.log 2)+
        halaszMixedErrorConstant R*(Real.log (Real.log N)-Real.log (Real.log 2)+
          2*halaszMertensConstant/Real.log 2)) := by
  have hN : 1 ≤ N := by exact_mod_cast (show (1:ℝ)≤N by linarith)
  have hp := halasz_mixed_prefix_log G B hB N hN hR hmul
  have hu := halasz_mixed_upper_truncation G B hG hB N hR hRN
  have hd := halasz_mixed_double_error G B hG hB N hR hmul
  have hm := mul_le_mul_of_nonneg_left (halasz_denominator_prime_mass hR hRN)
    (mul_nonneg (halasz_mixed_error_nonneg hR) (Nat.cast_nonneg N))
  have hn := norm_add_le (halaszMixedDouble G B N R)
    (halaszMixedPrimeConvolution G B N R ((N:ℝ)/2)-halaszMixedDouble G B N R)
  rw [add_sub_cancel] at hn
  have ht := norm_add_le (halaszMixedPrimeConvolution G B N R ((N:ℝ)/2))
    (halaszMixedPrimeConvolution G B N R N-halaszMixedPrimeConvolution G B N R ((N:ℝ)/2))
  rw [add_sub_cancel] at ht
  have hs := norm_add_le (halaszMixedPrimeConvolution G B N R N)
    ((∑ n ∈ Icc 1 N, B n)*(Real.log (N:ℝ):ℂ)-halaszMixedPrimeConvolution G B N R N)
  rw [add_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN))] at hs
  nlinarith

end TwoPointCorrelations

end OAI
end U47_15

section U47_16
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical 

lemma halasz_mixed_smooth_prefix (G B : ℕ → ℂ) (N M : ℕ) (hMN : M ≤ N)
    {R : ℝ} (hL : 0 ≤ R) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q : ℕ, q.Prime → q ≤ M → (q ∈ Q ↔ R < (q:ℝ))) :
    (∑ n ∈ Icc 1 M,
      LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q:ℝ):ℂ)*G q))
        (halaszSmoothFunction B N) n) = halaszMixedPrimeConvolution G B M R M := by
  have hband : mrtPrimeBand R M = (Icc 1 M).filter (fun q => q∈Q) := by
    ext q
    constructor
    · intro hq
      have hp := mrtPrimeBand_prime hq
      have hb := mrtPrimeBand_bounds hL (Nat.cast_nonneg M) hq
      have hqM : q ≤ M := by exact_mod_cast hb.2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hqM⟩,(hcover q hp hqM).mpr hb.1⟩
    · intro hq
      obtain ⟨hqM,hqQ⟩ := mem_filter.mp hq
      have hp := hQ q hqQ
      have hlarge := (hcover q hp (mem_Icc.mp hqM).2).mp hqQ
      apply mem_sdiff.mpr
      constructor
      · apply mem_filter.mpr
        exact ⟨by simpa only [Nat.floor_natCast,mem_Iic] using (mem_Icc.mp hqM).2,hp⟩
      · intro hsmall
        have hh := sievePrimesUpTo_le R hL q hsmall
        linarith
  rw [halasz_convolution_prefix,halaszMixedPrimeConvolution,hband,sum_filter]
  apply sum_congr rfl
  intro q hq
  have hs : (∑ m ∈ Icc 1 (M/q), halaszSmoothFunction B N m) =
      ∑ m ∈ Icc 1 (M/q), B m := by
    apply sum_congr rfl
    intro m hm
    exact halasz_smooth_function_eq (mem_Icc.mp hm).1
      (((mem_Icc.mp hm).2.trans (Nat.div_le_self M q)).trans hMN)
  rw [hs]
  by_cases hqQ : q∈Q <;> simp [halaszFiniteCoefficient,hqQ,mul_assoc]

lemma halasz_mixed_grouped_triple_prefix (G B : ℕ → ℂ) (N : ℕ)
    {R : ℝ} (hL : 0 ≤ R) (P Q : Finset ℕ) (hP : P ⊆ Icc 1 N)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≤ N/p → (q∈Q ↔ R < (q:ℝ))) :
    (∑ n ∈ Icc 1 N,
      LSeries.convolution (halaszFiniteCoefficient P
        (fun p => (Real.log (p:ℝ):ℂ)*G p/(Real.log ((N:ℝ)/p):ℂ)))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q:ℝ):ℂ)*G q))
          (halaszSmoothFunction B N)) n) = halaszMixedGrouped G B N R P := by
  rw [halasz_finite_convolution_prefix P _ _ N hP]
  unfold halaszMixedGrouped
  apply sum_congr rfl
  intro p hp
  rw [halasz_mixed_smooth_prefix G B N (N/p) (Nat.div_le_self N p) hL Q hQ (hcover p hp)]
  ring

end TwoPointCorrelations

end OAI
end U47_16

section U47_17
namespace OAI

namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

theorem halasz_double_convolution_exception : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → OneBounded f →
    ∀ (N m : ℕ) (L T V W M₀ τ : ℝ), 2 ≤ N → 0 < m → m ≤ N →
      1 ≤ L → T ^ 2 ≤ L → B ≤ T → Real.log N ≤ V → 0 ≤ W → 0 ≤ M₀ →
      (∀ t ∈ Set.Ioc (-T) T, t ∉ Set.Ioc (τ-1/2) (τ+1/2) →
        ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ V * Real.exp (-M₀)) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖halaszDoubleConvolution f N L‖ ≤
        C * N * (V+W) * (min M₀ (Real.log (1+|τ|)) + 1) *
          Real.exp (-min M₀ (Real.log (1+|τ|))) +
        C * N * W * Real.log N / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        C * m * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₁, B, hC₁, hB, hanalytic⟩ := halasz_grouped_double_exception
  obtain ⟨C₂, hC₂, htrivial⟩ := halasz_grouped_double_trivial
  obtain ⟨G, hG, hgeometric⟩ := halasz_band_saving_sum
  let D := C₁ + C₂
  let C := 1 + D * G + 2 * D + 2 / Real.log 2
  have hD : 0 < D := add_pos hC₁ hC₂
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m L T V W M₀ τ hN hm hmN hL hTL hBT hNV hW hM₀ hFA hFW
  let P := mrtPrimeBand L ((N : ℝ) / 2)
  let J := halaszBandIndex (Real.log (N : ℝ)) + 1
  let M := min M₀ (Real.log (1+|τ|))
  let A₀ := V * Real.exp (-M₀)
  let A := (V+W) * Real.exp (-M)
  let δ := (m : ℝ) / ((N : ℝ) + 1 / 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNlog : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog0 : 0 < Real.log (N : ℝ) := htwo.trans_le hNlog
  have hV : 0 ≤ V := hlog0.le.trans hNV
  have hM : 0 ≤ M := le_min hM₀ (Real.log_nonneg (by linarith [abs_nonneg τ]))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have heffective : A₀+W/(1+|τ|) ≤ A := by
    have h1 : Real.exp (-M₀) ≤ Real.exp (-M) :=
      Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
    have h2 : 1/(1+|τ|) ≤ Real.exp (-M) := by
      have hh := Real.exp_le_exp.mpr (neg_le_neg (min_le_right M₀ (Real.log (1+|τ|))))
      rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 1+|τ|)] at hh
      simpa only [one_div,M] using hh
    dsimp [A₀,A]
    have hv := mul_le_mul_of_nonneg_left h1 hV
    have hw := mul_le_mul_of_nonneg_left h2 hW
    calc
      _ ≤ V*Real.exp (-M)+W*Real.exp (-M) := add_le_add hv (by simpa only [mul_one_div] using hw)
      _ = _ := by ring
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC₁D : C₁ ≤ D := by dsimp [D]; linarith
  have hC₂D : C₂ ≤ D := by dsimp [D]; linarith
  have hPl (p : ℕ) (hp : p ∈ P) : p.Prime := mrtPrimeBand_prime hp
  have hpbounds (p : ℕ) (hp : p ∈ P) : Real.log 2 ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) ≤ Real.log (N : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hb := mrtPrimeBand_bounds (show 0 ≤ L by linarith) (by positivity) hp
    have hquot : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    exact ⟨Real.log_le_log (by norm_num) hquot,
      Real.log_le_log (div_pos hN0 hp0) (div_le_self hN0.le (by exact_mod_cast (hPl p hp).one_le))⟩
  have hpart : halaszDoubleConvolution f N L =
      ∑ j ∈ range J, halaszGroupedDouble f N (halaszPrimeBandPart P N j) := by
    exact halasz_prime_band_partition P (fun p hp => (hpbounds p hp).2) _
  have hpiece (j : ℕ) : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
      D * N * min A (halaszBandScale j) +
      D * N * halaszBandScale j * W / (δ * T) +
      (m : ℝ) / halaszBandScale j * Real.log (3 * N) ^ 2 := by
    let v := halaszBandScale j
    have hv : Real.log 2 ≤ v := halasz_band_scale_ge_log_two j
    have hv0 : 0 < v := htwo.trans_le hv
    have hPb : ∀ p ∈ halaszPrimeBandPart P N j, p.Prime ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      exact ⟨hPl p (mem_filter.mp hp).1,
        halasz_prime_band_part_bounds P (fun p hp => (hpbounds p hp).1) hp⟩
    have hPbig : ∀ p ∈ halaszPrimeBandPart P N j, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
        v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v := by
      intro p hp
      have hpp := (mem_filter.mp hp).1
      have hb := mrtPrimeBand_bounds (show 0 ≤ L by linarith) (by positivity) hpp
      exact ⟨(hPb p hp).1, hTL.trans hb.1.le, (hPb p hp).2⟩
    have ht := htrivial f hbound N v (by omega) hv _ hPb
    have ha := hanalytic f hf1 hf hbound N m v T A₀ W τ hN hm hmN hv hBT hA₀ hW _ hPbig hFA hFW
    have htD : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤ D * N * v :=
      ht.trans (by gcongr)
    have haD : ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
        D * N * A + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 :=
      ha.trans (by gcongr)
    change ‖halaszGroupedDouble f N (halaszPrimeBandPart P N j)‖ ≤
      D * N * min A v + D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2
    by_cases hvA : v ≤ A
    · rw [min_eq_right hvA]
      have herr : 0 ≤ D * N * v * W / (δ * T) + (m : ℝ) / v * Real.log (3 * N) ^ 2 := by positivity
      linarith
    · rw [min_eq_left (le_of_not_ge hvA)]
      exact haD
  have htop : halaszBandScale J ≤ 2 * Real.log (N : ℝ) := by
    have hb := (halasz_band_scale_bounds hNlog).1
    have he : halaszBandScale J = 2 * halaszBandScale (halaszBandIndex (Real.log (N : ℝ))) := by
      dsimp [J, halaszBandScale]
      rw [pow_succ]
      ring
    rw [he]
    linarith
  have hmin := hgeometric J (V+W) M (add_nonneg hV hW) hM (htop.trans (by linarith))
  have hscales := (halasz_band_scale_sum_le J).trans htop
  have hinverses := halasz_band_inverse_sum_le J
  have hsum : ‖halaszDoubleConvolution f N L‖ ≤
      (D * N) * (∑ j ∈ range J, min A (halaszBandScale j)) +
      (D * N * W / (δ * T)) * (∑ j ∈ range J, halaszBandScale j) +
      ((m : ℝ) * Real.log (3 * N) ^ 2) * (∑ j ∈ range J, (halaszBandScale j)⁻¹) := by
    rw [hpart]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun j _ => hpiece j)).trans_eq
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hc1 : D * G ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have hc2 : 2 * D ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity, show 0 ≤ 2 / Real.log 2 by positivity]
  have hc3 : 2 / Real.log 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ D * G by positivity]
  calc
    _ ≤ _ := hsum
    _ ≤ (D * N) * (G * (V+W) * (M + 1) * Real.exp (-M)) +
        (D * N * W / (δ * T)) * (2 * Real.log (N : ℝ)) +
        ((m : ℝ) * Real.log (3 * N) ^ 2) * (2 / Real.log 2) := by
      gcongr
    _ = (D * G) * N * (V+W) * (M + 1) * Real.exp (-M) +
        (2 * D) * N * W * Real.log N / (δ * T) +
        (2 / Real.log 2) * m * Real.log (3 * N) ^ 2 := by ring
    _ ≤ _ := by gcongr

end TwoPointCorrelations

end OAI
end U47_17

section U47_18
namespace OAI

namespace TwoPointCorrelations

open Complex HurwitzZeta Finset

theorem halasz_hurwitz_growth : ∃ A : ℝ, 1≤ A ∧ ∀ L : ℝ, 100≤ L →
    ∀ a∈Set.Icc (0:ℝ) 1, ∀ s : ℂ, 2/3≤ s.re → s.re≤2 →
    |s.im|=Real.exp L → max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
      ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s‖≤ A*(L+1)^7 := by
  obtain ⟨C,hC,hpoly⟩ := halasz_dyadic_dirichlet
  refine ⟨7*C+15,by linarith,?_⟩
  intro L hL a ha s hσ hσhi ht hδ
  let K := halaszDyadicCutoffDegree L
  let N := 2^K-1
  obtain ⟨hN,hKL,hKhi,hNlo,hNhi⟩ := halasz_dyadic_cutoff_bounds hL
  have hσ0 : 0<s.re := by linarith
  have hs1 : s≠1 := by
    intro hs1
    rw [hs1] at ht
    norm_num at ht
    exact (Real.exp_pos L).ne' ht.symm
  have hcut := halasz_hurwitz_cutoff ha hσ0 hs1 hN
  have hrem := halasz_cutoff_remainder
    (Real.one_le_exp_iff.mpr (by linarith : 0≤ L)) hNlo hNhi hσ hσhi ht
  have hp := hpoly K L (by linarith) hKL a ha s hσ ht hδ
  have hn : ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s‖≤
      15+((K:ℝ)+1)*C*(L+1)^6 := by
    calc
      _ = ‖(hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))+
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := by congr 1; ring
      _ ≤ ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖+
          ‖∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hcut.trans hrem) hp
  have hK : (K:ℝ)+1≤7*(L+1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0≤ C*(L+1)^6)
  have hone : 1≤(L+1)^7 := one_le_pow₀ (by linarith)
  apply hn.trans
  have heq : (L+1)^7=(L+1)^6*(L+1) := by ring
  rw [heq] at hone ⊢
  nlinarith

end TwoPointCorrelations

end OAI
end U47_18

section U47_19
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem halasz_mean_value : ∃ C X₀ : ℝ, 0 < C ∧
    ∀ (N : ℕ), X₀ ≤ N →
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) → OneBounded f →
    ∀ (M : ℝ), 0 ≤ M →
      (∀ t ∈ Set.Icc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8),
        M ≤ squaredDistance f (mrtArchimedeanTwist t) N) →
      ‖∑ n ∈ Icc 1 N, f n‖ ≤ C * N *
        ((M + 1) * Real.exp (-M) + Real.log (Real.log N) / Real.log N) := by
  obtain ⟨C₁, B, hC₁, hB, hdouble⟩ := halasz_double_convolution_estimate
  obtain ⟨H₀, hH₀, hEuler⟩ := mrt_smooth_distance_bound
  let H := max 1 H₀
  let D := 2 * C₁ * H + 8 * C₁ + (halaszDoubleErrorConstant + 12)
  let C := 1 + C₁ * H + D
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀H : H₀ ≤ H := le_max_right _ _
  have hD : 0 ≤ D := by
    dsimp [D]
    have := halaszDoubleErrorConstant_nonneg
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (halasz_eventually_numeric_scale B)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨C, max X₀ X₁, hC, ?_⟩
  intro N hXN f hf1 hf hbound M hM hdist
  obtain ⟨hNr, hll, hl4, hl16, hBT⟩ := hX₀ N ((le_max_left _ _).trans hXN)
  have hN : 3 ≤ N := by exact_mod_cast hNr
  have hN2 : 2 ≤ N := by omega
  have hℓ2 : 2 ≤ Real.log (N : ℝ) := hX₁ N ((le_max_right _ _).trans hXN)
  have hℓ : 1 ≤ Real.log (N : ℝ) := by linarith
  have hℓ0 : 0 < Real.log (N : ℝ) := by linarith
  have hl4N : Real.log (N : ℝ) ^ 4 ≤ N :=
    (pow_le_pow_right₀ hℓ (by norm_num : (4 : ℕ) ≤ 16)).trans (by linarith)
  let m := ⌈(N : ℝ) / Real.log (N : ℝ) ^ 4⌉₊
  obtain ⟨hm, hmN, _, hml, hmu⟩ := halasz_smoothing_integer hN2 hl4 hl4N
  have hglobal (t : ℝ) :
      ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * Complex.I)‖ ≤
        H * Real.log N := by
    rw [halasz_smooth_LSeries]
    have he := hEuler f hf1 hf hbound N hN2 t
    have hd := halasz_distance_nonneg f hbound N t
    have hx : Real.exp (-squaredDistance f (mrtArchimedeanTwist t) N) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ ≤ H₀ * Real.log N * Real.exp (-squaredDistance f (mrtArchimedeanTwist t) N) := he
      _ ≤ H₀ * Real.log N := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ H₀ * Real.log (N : ℝ))
      _ ≤ H * Real.log N := mul_le_mul_of_nonneg_right hH₀H hℓ0.le
  have hcentral (t : ℝ)
      (ht : t ∈ Set.Icc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8)) :
      ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * Complex.I)‖ ≤
        (H * Real.log N) * Real.exp (-M) := by
    rw [halasz_smooth_LSeries]
    apply (hEuler f hf1 hf hbound N hN2 t).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hH₀H hℓ0.le
    · exact Real.exp_le_exp.mpr (neg_le_neg (hdist t ht))
    · positivity
    · positivity
  have hb := hdouble f hf1 hf hbound N m (Real.log N ^ 16) (Real.log N ^ 8)
    (H * Real.log N) (H * Real.log N) M hN2 hm hmN
    (one_le_pow₀ hℓ) (by rw [← pow_mul]) hBT
    (le_mul_of_one_le_left hℓ0.le hH) (by positivity) hM hcentral hglobal
  have herr := halasz_numerical_errors hN hC₁.le (by linarith : 0 ≤ H) hℓ hm hml hmu
  have hreduce := halasz_double_mean_log_sixteenth f hbound hf N hll (one_le_pow₀ hℓ) hl16
  have hsmall : (2 * C₁ * H + 8 * C₁) * N ≤
      (2 * C₁ * H + 8 * C₁) * N * Real.log (Real.log N) :=
    le_mul_of_one_le_right (by positivity) hll
  have hmain : Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      C₁ * N * (H * Real.log N) * (M + 1) * Real.exp (-M) +
        D * N * Real.log (Real.log N) := by
    dsimp [D]
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain hℓ0.le
  have heq : (C₁ * N * (H * Real.log N) * (M + 1) * Real.exp (-M) +
      D * N * Real.log (Real.log N)) / Real.log N =
      C₁ * H * N * ((M + 1) * Real.exp (-M)) +
        D * N * (Real.log (Real.log N) / Real.log N) := by
    field_simp
  rw [mul_div_cancel_left₀ _ hℓ0.ne', heq] at hdiv
  have hC₁H : C₁ * H ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith [show 0 ≤ C₁ * H by positivity]
  calc
    _ ≤ C₁ * H * N * ((M + 1) * Real.exp (-M)) +
        D * N * (Real.log (Real.log N) / Real.log N) := hdiv
    _ ≤ C * N * ((M + 1) * Real.exp (-M)) +
        C * N * (Real.log (Real.log N) / Real.log N) := by gcongr
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U47_19
