import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P032
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P037
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P039
import Conjectures.Erdos.EpsMrtShortExponential.P044
import Conjectures.Erdos.EpsMrtShortExponential.P048
import Conjectures.Erdos.EpsMrtShortExponential.P049

section U50_0
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mrt_exp_geometric_sum {β H : ℝ} (hβ : 0 < β) (hH : 0 < H) (m n : ℕ) :
    (∑ k ∈ Icc m n, Real.exp (-β * (k : ℝ) / H)) ≤
      Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) := by
  let q := Real.exp (-β / H)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith : -β < 0) hH
  have he (k : ℕ) : Real.exp (-β * (k : ℝ) / H) = q ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs : Icc m n = Ico m (n + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  simp_rw [he]
  rw [hs]
  exact geom_sum_Ico_le_of_lt_one hq0 hq1

lemma mrt_geometric_denominator_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 / (1 - Real.exp (-x)) ≤ 2 / x := by
  have hex : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hex
  have hgap : x / 2 ≤ 1 - Real.exp (-x) := by
    calc
      _ ≤ x / (1 + x) := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      _ = 1 - 1 / (1 + x) := by
        field_simp [show (1 : ℝ) + x ≠ 0 by positivity]
        ring
      _ ≤ _ := sub_le_sub_left hinv 1
  calc
    _ ≤ 1 / (x / 2) := one_div_le_one_div_of_le (by positivity) hgap
    _ = _ := by ring

theorem mrt_first_band_exponential_sum {β H P : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H) (hP : 1 ≤ P) (n : ℕ) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ n, Real.exp (-β * (k : ℝ) / H)) ≤
      (2 * Real.exp 1 * H / β) * P ^ (-β) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let m : ℕ := ⌊H * Real.log P⌋₊
  have hfloor : H * Real.log P < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbase : -β * (m : ℝ) / H ≤ -β * Real.log P + β / H := by
    apply (div_le_iff₀ hH).mpr
    have hh := mul_le_mul_of_nonneg_left hfloor.le hβ.le
    field_simp [hH.ne']
    nlinarith
  have hpower : Real.exp (-β * (m : ℝ) / H) ≤ Real.exp 1 * P ^ (-β) := by
    calc
      _ ≤ Real.exp (-β * Real.log P + β / H) := Real.exp_le_exp.mpr hbase
      _ = Real.exp (β / H) * P ^ (-β) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hP0]
        rw [show -β * Real.log P = Real.log P * (-β) by ring, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((div_le_one hH).mpr hβH)) (Real.rpow_nonneg hP0.le _)
  have hgap : 0 < 1 - Real.exp (-β / H) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith : -β < 0) hH))
  have hden : 1 / (1 - Real.exp (-β / H)) ≤ 2 / (β / H) := by
    simpa only [neg_div] using mrt_geometric_denominator_bound (div_pos hβ hH)
      ((div_le_one hH).mpr hβH)
  calc
    _ ≤ Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) :=
      mrt_exp_geometric_sum hβ hH m n
    _ ≤ (Real.exp 1 * P ^ (-β)) * (2 / (β / H)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul hpower hden (le_of_lt (one_div_pos.mpr hgap)) (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

end TwoPointCorrelations

end OAI
end U50_0

section U50_1
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_real_prime_bin_subset (P : Finset ℕ) {Y : ℝ}
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y) :
    P ⊆ Icc ⌈Y⌉₊ (2 * ⌈Y⌉₊) := by
  intro p hp
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (hbin p hp).1, ?_⟩
  have hh : (p : ℝ) ≤ 2 * (⌈Y⌉₊ : ℝ) :=
    (hbin p hp).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num))
  exact_mod_cast hh

lemma mrt_real_prime_bin_ceil {Y : ℝ} (hY : 1 < Y) :
    1 < ⌈Y⌉₊ ∧ Y ≤ (⌈Y⌉₊ : ℝ) ∧ (⌈Y⌉₊ : ℝ) ≤ 2 * Y ∧
      Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log Y + Real.log 2 := by
  have hY0 : 0 < Y := by linarith
  have hlo : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hhi : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by
    have hh := Nat.ceil_lt_add_one hY0.le
    linarith
  refine ⟨Nat.lt_ceil.mpr (by simpa using hY), hlo, hhi, ?_⟩
  calc
    _ ≤ Real.log (2 * Y) := Real.log_le_log (hY0.trans_le hlo) hhi
    _ = _ := by rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne']; ring

theorem mrt_real_short_class_cofactor_energy (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y)
    {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖mrtExponentialPolynomial P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtCofactorPolynomial Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 *
        (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
          ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
        V ^ (2 * mrtAmplificationOrder ⌈Y⌉₊ u) := by
  exact mrt_short_class_cofactor_energy_chosen P Q hP
    (mrt_real_prime_bin_ceil hY).1 hN
    (mrt_real_prime_bin_subset P hbin) a ha F hF hu hT hV hE hlarge

end TwoPointCorrelations

end OAI
end U50_1

section U50_2
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_nonnegative_integral_cover {ι : Type*} (I : Finset ι)
    (E : ι → Set ℝ) (hE : ∀ i ∈ I, MeasurableSet (E i)) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) (hcover : ∀ t ∈ S, ∃ i ∈ I, t ∈ E i) :
    (∫ t in S, f t) ≤ ∑ i ∈ I, ∫ t in S ∩ E i, f t := by
  have hi (i : ι) (hmem : i ∈ I) : IntegrableOn ((E i).indicator f) S :=
    hf.indicator (hE i hmem)
  calc
    _ ≤ ∫ t in S, ∑ i ∈ I, (E i).indicator f t := by
      apply setIntegral_mono_on hf (integrable_finsetSum I hi) hS
      intro t ht
      obtain ⟨i, hiI, hit⟩ := hcover t ht
      calc
        f t = (E i).indicator f t := (Set.indicator_of_mem hit f).symm
        _ ≤ ∑ i ∈ I, (E i).indicator f t := by
          apply single_le_sum _ hiI
          intro k _
          by_cases hk : t ∈ E k
          · rw [Set.indicator_of_mem hk f]
            exact hf0 t ht
          · rw [Set.indicator_of_notMem hk f]
    _ = ∑ i ∈ I, ∫ t in S, (E i).indicator f t := integral_finsetSum I hi
    _ = _ := by
      apply sum_congr rfl
      intro i hiI
      exact setIntegral_indicator (hE i hiI)

theorem mrt_later_band_integral_cover {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) {j : ℕ} (hj : 0 < j)
    {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) :
    (∫ t in S ∩ mrtFirstSmallBand K Q A j, f t) ≤
      ∑ k ∈ K (j - 1),
        ∫ t in (S ∩ mrtFirstSmallBand K Q A j) ∩
          {t | A (j - 1) k < ‖Q (j - 1) k t‖}, f t := by
  apply mrt_nonnegative_integral_cover (K (j - 1))
    (fun k => {t | A (j - 1) k < ‖Q (j - 1) k t‖})
    (fun k _ => (isOpen_lt continuous_const (hQ (j - 1) k).norm).measurableSet)
    (hS.inter (mrt_first_small_band_measurable K Q A hQ j)) f
    (hf.mono_set Set.inter_subset_left) (fun t ht => hf0 t ht.1)
  intro t ht
  exact mrt_later_band_large_witness K Q A hj ht.2

end TwoPointCorrelations

end OAI
end U50_2

section U50_3
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_log_slope_drop (u v b x y : ℝ) (hu : 0 ≤ u)
    (hx : 0 < x) (hxy : x ≤ y) (hyb : y ≤ b) :
    u*(y-x)/b^2 ≤ halaszLogSlope u v x-halaszLogSlope u v y := by
  have hy : 0 < y := hx.trans_le hxy
  have hb : 0 < b := hy.trans_le hyb
  have hprod : x*y ≤ b^2 := by nlinarith
  calc
    _ ≤ u*(y-x)/(x*y) := div_le_div_of_nonneg_left
      (mul_nonneg hu (sub_nonneg.mpr hxy)) (mul_pos hx hy) hprod
    _ = _ := by unfold halaszLogSlope; field_simp; ring

lemma halasz_log_stationary_center (u v a b : ℝ) (hu : 0 ≤ u)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c ∈ Set.Icc a b,
      (∀ x ∈ Set.Icc a b, x < c → u*(c-x)/b^2 ≤ halaszLogSlope u v x) ∧
      (∀ x ∈ Set.Icc a b, c < x → u*(x-c)/b^2 ≤ -halaszLogSlope u v x) := by
  by_cases hb : 0 ≤ halaszLogSlope u v b
  · refine ⟨b, ⟨hab, le_rfl⟩, ?_, ?_⟩
    · intro x hx hxb
      have hh := halasz_log_slope_drop u v b x b hu (ha.trans_le hx.1) hxb.le le_rfl
      linarith
    · intro x hx hbx
      exact (not_lt_of_ge hx.2 hbx).elim
  by_cases ha' : halaszLogSlope u v a ≤ 0
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_, ?_⟩
    · intro x hx hxa
      exact (not_lt_of_ge hx.1 hxa).elim
    · intro x hx hax
      have hh := halasz_log_slope_drop u v b a x hu ha hax.le hx.2
      linarith
  have hc : ContinuousOn (halaszLogSlope u v) (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id (fun x (hx : x ∈ Set.Icc a b) => (ha.trans_le hx.1).ne')).sub
      continuousOn_const
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hab hc
    (show (0:ℝ) ∈ Set.Icc (halaszLogSlope u v b) (halaszLogSlope u v a) by
      exact ⟨(lt_of_not_ge hb).le, (lt_of_not_ge ha').le⟩)
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx hxc
    have hh := halasz_log_slope_drop u v b x c hu (ha.trans_le hx.1) hxc.le hc.2
    linarith
  · intro x hx hcx
    have hh := halasz_log_slope_drop u v b c x hu (ha.trans_le hc.1) hcx.le hx.2
    linarith

theorem halasz_log_stationary_integral (u v a b : ℝ) (hu : 0 < u)
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, halaszLogPhase u v x‖ ≤ 10*b/Real.sqrt u := by
  have hb : 0 < b := ha.trans_le hab
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  let r := b/Real.sqrt u
  let lam := Real.sqrt u/b
  have hr : 0 < r := div_pos hb hsu
  have hlam : 0 < lam := div_pos hsu hb
  have he : u*r/b^2 = lam := by
    dsimp [r, lam]
    have hs := Real.sq_sqrt hu.le
    field_simp
    nlinarith
  have hrec : 4/lam = 4*r := by dsimp [lam, r]; field_simp
  obtain ⟨c, hc, hleft, hright⟩ := halasz_log_stationary_center u v a b hu.le ha hab
  let l := max a (c-r)
  let q := min b (c+r)
  have hal : a ≤ l := le_max_left _ _
  have hlc : l ≤ c := max_le hc.1 (by linarith)
  have hcq : c ≤ q := le_min hc.2 (by linarith)
  have hqb : q ≤ b := min_le_left _ _
  have hlq : l ≤ q := hlc.trans hcq
  have hi (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable (halaszLogPhase u v) volume x y :=
    (halasz_log_phase_continuousOn u v x y (ha.trans_le hax)).intervalIntegrable_of_Icc hxy
  have hLI : ‖∫ x in a..l, halaszLogPhase u v x‖ ≤ 4*r := by
    by_cases hla : l = a
    · simp only [hla, intervalIntegral.integral_same, norm_zero]
      positivity
    have hal' : a < l := lt_of_le_of_ne hal (Ne.symm hla)
    have hl : l = c-r := max_eq_right (by
      have hh : a < max a (c-r) := hal'
      exact (lt_max_iff.mp hh).resolve_left (lt_irrefl a) |>.le)
    have hh := halasz_log_first_derivative u v a l lam hu.le ha hal hlam (by
      intro x hx
      have hxc : x < c := by rw [hl] at hx; linarith [hx.2]
      have hd := hleft x ⟨hx.1, hx.2.trans (hlc.trans hc.2)⟩ hxc
      have hdist : r ≤ c-x := by rw [hl] at hx; linarith [hx.2]
      have hscale := mul_le_mul_of_nonneg_left hdist hu.le
      have hd' : lam ≤ halaszLogSlope u v x := by
        rw [← he]
        exact (div_le_div_of_nonneg_right hscale (sq_nonneg b)).trans hd
      exact hd'.trans (le_abs_self _))
    rwa [hrec] at hh
  have hRI : ‖∫ x in q..b, halaszLogPhase u v x‖ ≤ 4*r := by
    by_cases hqb' : q = b
    · simp only [hqb', intervalIntegral.integral_same, norm_zero]
      positivity
    have hqb'' : q < b := lt_of_le_of_ne hqb hqb'
    have hq : q = c+r := min_eq_right (by
      have hh : min b (c+r) < b := hqb''
      exact (min_lt_iff.mp hh).resolve_left (lt_irrefl b) |>.le)
    have hh := halasz_log_first_derivative u v q b lam hu.le (ha.trans_le (hc.1.trans hcq)) hqb hlam (by
      intro x hx
      have hcx : c < x := by rw [hq] at hx; linarith [hx.1]
      have hd := hright x ⟨(hc.1.trans hcq).trans hx.1, hx.2⟩ hcx
      have hdist : r ≤ x-c := by rw [hq] at hx; linarith [hx.1]
      have hscale := mul_le_mul_of_nonneg_left hdist hu.le
      have hd' : lam ≤ -halaszLogSlope u v x := by
        rw [← he]
        exact (div_le_div_of_nonneg_right hscale (sq_nonneg b)).trans hd
      exact hd'.trans (neg_le_abs _))
    rwa [hrec] at hh
  have hMI : ‖∫ x in l..q, halaszLogPhase u v x‖ ≤ 2*r := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := q) (C := (1:ℝ)) (f := halaszLogPhase u v)
      (fun x _ => (halasz_log_phase_norm u v x).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hlq), one_mul] at hh
    have hll : c-r ≤ l := le_max_right _ _
    have hqq : q ≤ c+r := min_le_right _ _
    linarith
  have hsplit : (∫ x in a..b, halaszLogPhase u v x) =
      (∫ x in a..l, halaszLogPhase u v x) +
        (∫ x in l..q, halaszLogPhase u v x) +
        ∫ x in q..b, halaszLogPhase u v x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi a l le_rfl hal) (hi l q hal hlq),
      intervalIntegral.integral_add_adjacent_intervals (hi a q le_rfl (hal.trans hlq)) (hi q b (hal.trans hlq) hqb)]
  rw [hsplit]
  have hn := norm_add_le
    ((∫ x in a..l, halaszLogPhase u v x)+(∫ x in l..q, halaszLogPhase u v x))
    (∫ x in q..b, halaszLogPhase u v x)
  have hn' := norm_add_le (∫ x in a..l, halaszLogPhase u v x)
    (∫ x in l..q, halaszLogPhase u v x)
  have he10 : 10*b/Real.sqrt u = 10*r := by dsimp [r]; ring
  rw [he10]
  linarith

end TwoPointCorrelations

end OAI
end U50_3

section U50_4
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem halasz_near_renormalization :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      ∀ u : ℝ, |u| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
      ‖halaszPhaseMean G u N -
        (halaszPowerPhase u N / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean G 0 N‖ ≤
      (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        (Real.log N) ^ (-1 / (16 : ℝ)) := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [halasz_near_correction_mean, hlog] with N hmean hlogN
  intro F hF1 hFm hFb Q hQ hcut t hD u hu
  dsimp only
  let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
  have hGm : Multiplicative G := halasz_twisted_multiplicative _
    (mrtMissingCoefficient_multiplicative F hFm Q hQ) t
  have hG1 : G 1 = 1 := halasz_twisted_one _ (mrtMissingCoefficient_one F hF1 Q hQ) t
  have hh := halasz_unit_renormalization G hGm hG1 u N
  have hm := hmean F hF1 hFb Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := by linarith
  have hp : 1 ≤ (Real.log N) ^ (1 / (16 : ℝ)) := Real.one_le_rpow hlogN (by norm_num)
  have hb : 18 * (1 + |u|) ≤ 36 * (Real.log N) ^ (1 / (16 : ℝ)) := by linarith
  have hc : 0 ≤ (halaszPrimePowerLogConstant + 1) * Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have he : (Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ)) =
      (Real.log N) ^ (-1 / (16 : ℝ)) := by
    rw [← Real.rpow_add hl]
    norm_num
  apply hh.trans
  calc
    _ ≤ (36 * (Real.log N) ^ (1 / (16 : ℝ))) *
        (((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
          (Real.log N) ^ (-1 / (8 : ℝ))) := by
      exact mul_le_mul hb hm (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ))) := by ring
    _ = _ := by rw [he]

end TwoPointCorrelations

end OAI
end U50_4

section U50_5
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical

theorem halasz_moderate_cofactor :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (ι : Type*) (J : Finset ι) (P : ι → Finset ℕ) (Q : Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) → (∀ p ∈ Q, p.Prime) →
      (2:ℝ)^J.card ≤ (Real.log n)^(1/1000:ℝ) →
      ∀ t τ : ℝ,
      (∀ v : ℝ, |v| ≤ X → squaredDistance F (mrtArchimedeanTwist τ) X ≤
        squaredDistance F (mrtArchimedeanTwist v) X) →
      |t|+(Real.log n)^8 ≤ X →
      |t-τ|+(Real.log n)^8 ≤ (Real.log X)^20 →
      (Real.log n)^(1/16:ℝ)/2 ≤ |t-τ| →
      ‖mrtCofactorPolynomial Q (mrtTypicalCoefficient J P F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨C,K,X₀,hC,hK,hcofactor⟩ := halasz_exceptional_typical_window
  refine ⟨X₀,?_⟩
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [halasz_moderate_cutoff K,
    hlog.eventually (halasz_exceptional_decay C hC.le),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n hcut hdec hln
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb ι J P Q hP hQ hJ t τ hmin ht hmoderate haway
  have hln0 : 0 ≤ Real.log (n:ℝ) := by linarith
  have hM : 0 ≤ (3/100:ℝ)*Real.log (Real.log n) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hln)
  have hd : ∀ v:ℝ, |v-t| ≤ (Real.log n)^8 → 1/2 ≤ |v-τ| →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (mrtArchimedeanTwist v) n := by
    intro v hv hunit
    have hvX : |v| ≤ X := by
      have hh := abs_add_le (v-t) t
      rw [sub_add_cancel] at hh
      linarith
    have hvτ : |v-τ| ≤ (Real.log X)^20 := by
      have hh := abs_add_le (v-t) (t-τ)
      have he : v-t+(t-τ)=v-τ := by ring
      rw [he] at hh
      linarith
    exact hcut X hnX hX F hFb v τ hunit hvτ (hmin v hvX)
  have hb := hcofactor N a ha hbase F hF1 hFm hFb ι J P Q hP hQ t τ
    ((3/100:ℝ)*Real.log (Real.log n)) hM (by simpa only [← hn] using hd)
  have hsave := hdec ((2:ℝ)^J.card) (τ-t) (by positivity) hJ
    (by simpa only [abs_sub_comm] using haway)
  apply hb.trans
  simpa only [← hn, mul_comm C] using hsave

end TwoPointCorrelations

end OAI
end U50_5

section U50_6
namespace OAI

namespace TwoPointCorrelations

lemma mrt_factorial_square_exp (r : ℕ) :
    (r.factorial : ℝ) ^ 2 ≤
      Real.exp (2 * (r : ℝ) * Real.log (max 1 (r : ℝ))) := by
  by_cases hr : r = 0
  · subst r
    norm_num
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    calc
      _ ≤ ((r : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) hf 2
      _ = _ := by
        rw [max_eq_right hrR, mrt_nat_pow_eq_exp (by positivity : (0 : ℝ) < r),
          ← Real.exp_nat_mul]
        congr 1
        ring

lemma mrt_amplification_log_cost {Y u : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    (mrtAmplificationOrder Y u : ℝ) *
        Real.log (max 1 (mrtAmplificationOrder Y u : ℝ)) ≤
      (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  let r : ℕ := mrtAmplificationOrder Y u
  have hr := (mrt_amplification_order_bounds hY1 hu1).2.2.le
  change (r : ℝ) ≤ Real.log u / Real.log Y + 1 at hr
  have hx0 : 0 < Real.log u := by linarith
  have hquot : Real.log u / Real.log Y ≤ Real.log u :=
    div_le_self hx0.le hY
  have hmax : max 1 (r : ℝ) ≤ 2 * Real.log u := by
    apply max_le
    · linarith
    · linarith
  have hlog : Real.log (max 1 (r : ℝ)) ≤ Real.log (Real.log u) + 1 := by
    calc
      _ ≤ Real.log (2 * Real.log u) := Real.log_le_log (by positivity) hmax
      _ = Real.log 2 + Real.log (Real.log u) := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hr hlog (Real.log_nonneg (le_max_left _ _))
    (by positivity)

end TwoPointCorrelations

end OAI
end U50_6

section U50_7
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def mrtBaseResolution (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))

noncomputable def mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * mrtBaseResolution P Q η

lemma mrtBaseResolution_pos (P Q η : ℝ) : 0 < mrtBaseResolution P Q η :=
  Real.exp_pos _

lemma mrtResolution_one (P Q η : ℝ) : mrtResolution P Q η 1 = mrtBaseResolution P Q η := by
  simp [mrtResolution]

lemma mrtResolution_pos (P Q η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < mrtResolution P Q η j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (mrtBaseResolution_pos P Q η)

lemma mrt_base_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) : mrtBaseResolution P Q η ≤ P := by
  have hp0 : 0 < P := by linarith
  have hlp := Real.log_nonneg hP
  have hlq := Real.log_nonneg hQ
  have he : (1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q) ≤
      Real.log P := by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)

lemma mrt_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) :
    mrtResolution P Q η j ≤ (j : ℝ) ^ 2 * P :=
  mul_le_mul_of_nonneg_left (mrt_base_resolution_le hP hQ hη) (sq_nonneg _)

lemma mrt_resolution_log_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) (hj : 1 ≤ j) :
    Real.log (mrtResolution P Q η j) ≤ 2 * Real.log (j : ℝ) + Real.log P := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh := Real.log_le_log (mrtResolution_pos P Q η hj)
    (mrt_resolution_le hP hQ hη j)
  rwa [Real.log_mul (pow_ne_zero _ hj0.ne') (by linarith : P ≠ 0),
    Real.log_pow, Nat.cast_ofNat] at hh

lemma mrt_base_resolution_balance (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 3 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) = 1 := by
  have hq : 0 < Real.log Q := Real.log_pos hQ
  unfold mrtBaseResolution
  rw [← Real.exp_nat_mul]
  have he : (3 : ℝ) * ((1 / 6 - η) * Real.log P -
      (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
      (-2 * mrtFrequencyExponent η 0 * Real.log P) = 0 := by
    rw [mrtFrequencyExponent_zero]
    ring
  calc
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q))) * Real.exp (Real.log (Real.log Q)) *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) := by
      rw [Real.exp_log hq]
      norm_num
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
          (-2 * mrtFrequencyExponent η 0 * Real.log P)) := by
      rw [Real.exp_add, Real.exp_add]
    _ = 1 := by rw [he, Real.exp_zero]

lemma mrt_base_resolution_first_cost (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 2 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) =
      (mrtBaseResolution P Q η)⁻¹ := by
  have hh := mrt_base_resolution_balance P Q η hQ
  have hH := mrtBaseResolution_pos P Q η
  rw [← one_div]
  apply (eq_div_iff hH.ne').mpr
  convert hh using 1
  ring

lemma mrt_resolution_inverse_sum (P Q η : ℝ) (J : ℕ) :
    (∑ j ∈ Icc 1 J, (mrtResolution P Q η j)⁻¹) ≤
      2 * (mrtBaseResolution P Q η)⁻¹ := by
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
  calc
    _ = (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) * (mrtBaseResolution P Q η)⁻¹ := by
      simp only [mrtResolution, mul_inv_rev, sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (mrtBaseResolution_pos P Q η).le)

end TwoPointCorrelations

end OAI
end U50_7

section U50_8
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=
  ⌊H * Real.log (p : ℝ)⌋₊

noncomputable def mrtPrimeLogLower (H : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / H)

lemma mrt_prime_log_lower_one {H : ℝ} (hH : 0 < H) (k : ℕ) :
    1 ≤ mrtPrimeLogLower H k :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hH.le)

lemma mrt_prime_log_bin_bounds {H : ℝ} (hH : 0 < H) {p : ℕ} (hp : 1 ≤ p) :
    mrtPrimeLogLower H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (1 / H) * mrtPrimeLogLower H (mrtPrimeLogBin H p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hlo : (mrtPrimeLogBin H p : ℝ) ≤ H * Real.log p :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hp1))
  have hhi : H * Real.log p < (mrtPrimeLogBin H p : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · calc
      _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr
        ((div_le_iff₀ hH).mpr (by nlinarith))
      _ = _ := Real.exp_log hp0
  · calc
      (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
      _ ≤ Real.exp (1 / H + (mrtPrimeLogBin H p : ℝ) / H) := by
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply (le_div_iff₀ hH).mpr
        nlinarith
      _ = _ := by rw [Real.exp_add]; rfl

lemma mrt_prime_log_bin_range {H P Q : ℝ} (hH : 0 ≤ H)
    (hP : 0 < P) {p : ℕ} (hp : P ≤ p) (hq : (p : ℝ) ≤ Q) :
    mrtPrimeLogBin H p ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ := by
  have hp0 : (0 : ℝ) < p := hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)

lemma mrt_prime_log_width {H : ℝ} (hH : 2 ≤ H) :
    1 ≤ Real.exp (1 / H) ∧ Real.exp (1 / H) ≤ 2 ∧
      Real.exp (1 / H) - 1 ≤ 2 / H := by
  have hH0 : 0 < H := by linarith
  have hi0 : (0 : ℝ) ≤ 1 / H := by positivity
  have hi : (1 : ℝ) / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
  have he := Real.exp_bound' hi0 (show (1 : ℝ) / H ≤ 1 by linarith) (n := 1) (by norm_num)
  norm_num at he
  have he' : Real.exp (1 / H) ≤ 1 + (1 / H) * 2 := by simpa only [one_div] using he
  refine ⟨Real.one_le_exp hi0, ?_, ?_⟩
  · nlinarith [he']
  · simpa only [div_eq_mul_inv, one_mul] using
      (show Real.exp (1 / H) - 1 ≤ 2 * (1 / H) by linarith [he'])

lemma mrt_prime_log_lower_le_upper {H Q : ℝ} (hH : 0 < H) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ≤ ⌊H * Real.log Q⌋₊) : mrtPrimeLogLower H k ≤ Q := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR : (k : ℝ) ≤ ⌊H * Real.log Q⌋₊ := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _ := Real.exp_log hQ0

theorem mrt_log_bin_weighted_sum {β H P Q N T : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hN : 0 < N) (hT : 0 ≤ T) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
      Real.exp (-β * (k : ℝ) / H) * (T * mrtPrimeLogLower H k / N + 1)) ≤
      ((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1) := by
  calc
    _ ≤ ∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H) * (T * Q / N + 1) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mrt_prime_log_lower_le_upper hH hQ (mem_Icc.mp hk).2) hT)
        hN.le
    _ = (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H)) * (T * Q / N + 1) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mrt_first_band_exponential_sum hβ hH hβH hP _) (by positivity)

lemma mrt_log_bin_card {H Q P : ℝ} (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
    ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ H * Real.log Q + 1 := by
  have hc : (Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card ≤ ⌊H * Real.log Q⌋₊ + 1 := by
    rw [Nat.card_Icc]
    omega
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH (Real.log_nonneg hQ))
  have hcR : ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤
      (⌊H * Real.log Q⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  linarith

end TwoPointCorrelations

end OAI
end U50_8

section U50_9
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_unit_cell_sample (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) {E : Set ℝ} (hE : MeasurableSet E)
    (a : ℝ) (hsub : E ⊆ Set.Ioc a (a+1)) (hne : E.Nonempty) :
    ∃ t ∈ E, (∫ u in E, G u) ≤ 2*G t := by
  have hab : a ≤ a+1 := by linarith
  have hiI : IntegrableOn G (Set.Ioc a (a+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hG.intervalIntegrable a (a+1))
  have hi := hiI.mono_set hsub
  by_contra hn
  push Not at hn
  let C := ∫ u in E, G u
  have hC : 0 < C := by
    obtain ⟨t,ht⟩ := hne
    have hh := hn t ht
    dsimp only [C]
    linarith [hG0 t]
  have hiConst : IntegrableOn (fun _ : ℝ => C/2) (Set.Ioc a (a+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((continuous_const : Continuous (fun _ : ℝ => C/2)).intervalIntegrable a (a+1))
  have hc : C ≤ C/2 := by
    calc
      _ ≤ ∫ u in E, C/2 := setIntegral_mono_on hi (hiConst.mono_set hsub) hE
        (fun t ht => by have hh := hn t ht; change 2*G t < C at hh; linarith)
      _ ≤ ∫ u in Set.Ioc a (a+1), C/2 := setIntegral_mono_set hiConst
        (Filter.Eventually.of_forall (fun _ => by change 0 ≤ C/2; positivity))
        (Filter.Eventually.of_forall hsub)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const]
        simp
  linarith

lemma mrt_cell_sample_injective (J : Finset ℕ) (a : ℝ) (x : ℕ → ℝ)
    (hx : ∀ k ∈ J, x k ∈ Set.Ioc (a+k) (a+k+1)) :
    Set.InjOn x J := by
  intro k hk l hl hkl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hn : (k:ℝ)+1 ≤ l := by exact_mod_cast hlt
    have h1 := hx k hk
    have h2 := hx l hl
    rw [hkl] at h1
    linarith [h1.2,h2.1]
  · have hn : (l:ℝ)+1 ≤ k := by exact_mod_cast hlt
    have h1 := hx k hk
    have h2 := hx l hl
    rw [hkl] at h1
    linarith [h1.1,h2.2]

lemma mrt_cell_sample_separated (J : Finset ℕ) (a : ℝ) (x : ℕ → ℝ)
    (hx : ∀ k ∈ J, x k ∈ Set.Ioc (a+k) (a+k+1))
    (hpar : ∀ k ∈ J, ∀ l ∈ J, k % 2 = l % 2) :
    ∀ t ∈ J.image x, ∀ s ∈ J.image x, t≠s → 1 ≤ |t-s| := by
  intro t ht s hs hts
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  have hne : k≠l := fun h => hts (congrArg x h)
  have hmod := hpar k hk l hl
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hnat : k+2 ≤ l := by omega
    have hcast : (k:ℝ)+2 ≤ l := by exact_mod_cast hnat
    have h1 := hx k hk
    have h2 := hx l hl
    rw [abs_of_nonpos (by linarith [h1.2,h2.1] : x k-x l ≤ 0)]
    linarith [h1.2,h2.1]
  · have hnat : l+2 ≤ k := by omega
    have hcast : (l:ℝ)+2 ≤ k := by exact_mod_cast hnat
    have h1 := hx k hk
    have h2 := hx l hl
    rw [abs_of_nonneg (by linarith [h1.1,h2.2] : 0 ≤ x k-x l)]
    linarith [h1.1,h2.2]

theorem mrt_set_integral_of_samples (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) {E : Set ℝ} (hE : MeasurableSet E)
    {T B : ℝ} (hT : 0 ≤ T) (hET : E ⊆ Set.Ioc (-T) T)
    (hsamples : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) → ∑ t ∈ S, G t ≤ B) :
    (∫ t in E, G t) ≤ 4*B := by
  let N := ⌈2*T⌉₊
  let cell := fun k : ℕ => Set.Ioc (-T+k) (-T+k+1)
  let J := (range N).filter (fun k => (E ∩ cell k).Nonempty)
  have hselect (k : ℕ) (hk : k ∈ J) :
      ∃ t ∈ E ∩ cell k, (∫ u in E ∩ cell k, G u) ≤ 2*G t :=
    mrt_unit_cell_sample G hG hG0 (hE.inter measurableSet_Ioc) (-T+k)
      Set.inter_subset_right (mem_filter.mp hk).2
  let x := fun k => if hk : k ∈ J then Classical.choose (hselect k hk) else 0
  have hx (k : ℕ) (hk : k ∈ J) : x k ∈ E ∩ cell k ∧
      (∫ u in E ∩ cell k, G u) ≤ 2*G (x k) := by
    simpa only [x, dite_eq_left hk] using Classical.choose_spec (hselect k hk)
  have hcover (t : ℝ) (ht : t ∈ E) : ∃ k ∈ range N, t ∈ cell k := by
    have ht' := hET ht
    have hpos : 0 < t+T := by linarith [ht'.1]
    have hcpos : 0 < ⌈t+T⌉₊ := Nat.ceil_pos.mpr hpos
    have hcN : ⌈t+T⌉₊ ≤ N := Nat.ceil_mono (by linarith [ht'.2])
    let k := ⌈t+T⌉₊-1
    have hsucc : k+1 = ⌈t+T⌉₊ := by dsimp [k]; omega
    have hcast : (k:ℝ)+1 = (⌈t+T⌉₊:ℝ) := by exact_mod_cast hsucc
    refine ⟨k,mem_range.mpr (by omega),?_⟩
    have hlo := Nat.ceil_lt_add_one hpos.le
    have hhi := Nat.le_ceil (t+T)
    change -T+(k:ℝ) < t ∧ t ≤ -T+(k:ℝ)+1
    constructor <;> linarith
  have hi : IntegrableOn G (Set.Ioc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mp
    (hG.intervalIntegrable (-T) T)
  have hc := mrt_nonnegative_integral_cover (range N) cell
    (fun _ _ => measurableSet_Ioc) hE G (hi.mono_set hET)
    (fun t _ => hG0 t) hcover
  have he : (∑ k ∈ range N, ∫ t in E ∩ cell k, G t) =
      ∑ k ∈ J, ∫ t in E ∩ cell k, G t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hkJ
    have hn : ¬(E ∩ cell k).Nonempty := fun h => hkJ (mem_filter.mpr ⟨hk,h⟩)
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp
  rw [he] at hc
  have hp (I : Finset ℕ) (hIJ : I ⊆ J)
      (hpar : ∀ k ∈ I, ∀ l ∈ I, k % 2=l % 2) : (∑ k ∈ I, G (x k)) ≤ B := by
    have hcell (k : ℕ) (hk : k ∈ I) : x k ∈ cell k := (hx k (hIJ hk)).1.2
    have hbound := hsamples (I.image x)
      (fun t ht => by obtain ⟨k,hk,rfl⟩ := mem_image.mp ht; exact (hx k (hIJ hk)).1.1)
      (mrt_cell_sample_separated I (-T) x hcell hpar)
    rw [sum_image (mrt_cell_sample_injective I (-T) x hcell)] at hbound
    exact hbound
  have h0 := hp (J.filter (fun k => k % 2=0)) (filter_subset _ _)
    (fun k hk l hl => (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
  have h1 := hp (J.filter (fun k => ¬k % 2=0)) (filter_subset _ _)
    (fun k hk l hl => by have hkm := (mem_filter.mp hk).2; have hlm := (mem_filter.mp hl).2; omega)
  have hs : (∑ k ∈ J, G (x k)) ≤ 2*B := by
    have he := sum_filter_add_sum_filter_not J (fun k => k % 2=0) (fun k => G (x k))
    linarith
  calc
    _ ≤ ∑ k ∈ J, ∫ t in E ∩ cell k, G t := hc
    _ ≤ ∑ k ∈ J, 2*G (x k) := sum_le_sum (fun k hk => (hx k hk).2)
    _ = 2*∑ k ∈ J, G (x k) := (mul_sum _ _ _).symm
    _ ≤ 4*B := by linarith

end TwoPointCorrelations

end OAI
end U50_9

section U50_10
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_witnessed_cofactor_energy {κ β : Type*}
    (K : Finset κ) (Q : κ → ℝ → ℂ) (A lower : κ → ℝ)
    (P : Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) (hlower : ∀ k ∈ K, 1 ≤ lower k)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hPprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (a : β → ℕ → ℂ) (ha : ∀ b ∈ B, ∀ p ∈ Pprev b, ‖a b p‖ ≤ 1)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Ioc (-T) T) (hQ : ∀ k ∈ K, Continuous (Q k))
    (hsmall : ∀ k ∈ K, ∀ t ∈ S, ‖Q k t‖ ≤ A k)
    (hcover : ∀ t ∈ S, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in S, ‖∑ k ∈ K, Q k t * mrtCofactorPolynomial P F N (lower k) t‖ ^ 2) ≤
      ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let R : κ → ℝ → ℂ := fun k => mrtCofactorPolynomial P F N (lower k)
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * R k t
  let E : β → Set ℝ := fun b => {t | V b ≤
    ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t‖}
  have hR (k : κ) (hk : k ∈ K) : Continuous (R k) := by
    have he : R k = mrtExponentialPolynomial
        (Ioc ⌊(N : ℝ) / lower k⌋₊ ⌊(2 * N : ℝ) / lower k⌋₊)
        (fun n => (F n / ((finitePrimeDivisorCount P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) :=
      funext (mrt_cofactor_exponential_polynomial P F N (hlower k hk))
    rw [he]
    exact mrtExponentialPolynomial_continuous _ _ _
  have hG : Continuous G := continuous_finsetSum K (fun k hk => (hQ k hk).mul (hR k hk))
  have hE (b : β) : MeasurableSet (E b) :=
    (isClosed_le continuous_const
      (mrtExponentialPolynomial_continuous _ _ _).norm).measurableSet
  have hiG : IntegrableOn (fun t => ‖G t‖ ^ 2) S :=
    mrt_continuous_square_integrable hG hT.le hST
  change (∫ t in S, ‖G t‖ ^ 2) ≤ _
  apply (mrt_nonnegative_integral_cover B E (fun b _ => hE b) hS
    (fun t => ‖G t‖ ^ 2) hiG (fun _ _ => sq_nonneg _) hcover).trans
  apply sum_le_sum
  intro b hb
  change (∫ t in S ∩ E b, ‖∑ k ∈ K, Q k t * R k t‖ ^ 2) ≤ _
  have hsub : S ∩ E b ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans hST
  apply (mrt_restricted_product_sum_energy_local K Q R hR A hT.le hsub
    (fun k hk t ht => hsmall k hk t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mrt_real_short_class_cofactor_energy (Pprev b) P (hPprev b hb) (hY b hb)
    (hprevbin b hb) hN (a b) (ha b hb) F hF (hlower k hk) hT (hV b hb)
    hsub (fun t ht => ht.2)

end TwoPointCorrelations

end OAI
end U50_10

section U50_11
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_affine_amplitude_bound (f : ℝ → ℂ) (a b m c B : ℝ)
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hc : ∀ x ∈ Set.Icc a b, ContinuousAt f x) (hm : StronglyMeasurable f)
    (hB : ∀ x ∈ Set.Icc a b, ‖∫ y in a..x, f y‖ ≤ B) :
    ‖∫ x in a..b, (m*x+c : ℝ)*f x‖ ≤ (|m*b+c|+|m| *(b-a))*B := by
  let F : ℝ → ℂ := fun x => ∫ y in a..x, f y
  have hF : ContinuousOn F (Set.uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hi (Set.left_mem_uIcc)
  have hdF (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt F (f x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (by simpa only [Set.uIcc_of_le hab, Set.uIcc_of_le hx.1] using
        Set.Icc_subset_Icc le_rfl hx.2))
      hm.stronglyMeasurableAtFilter (hc x hx)
  have hdm (x : ℝ) : HasDerivAt (fun y : ℝ => (m*y+c : ℂ)) (m:ℂ) x := by
    convert (((hasDerivAt_id x).const_mul m).add_const c).ofReal_comp using 1 <;> simp
  have hmc : ContinuousOn (fun x : ℝ => (m*x+c : ℂ)) (Set.uIcc a b) :=
    (continuous_const.mul Complex.continuous_ofReal |>.add continuous_const).continuousOn
  have hmi : IntervalIntegrable (fun _ : ℝ => (m:ℂ)) volume a b := intervalIntegrable_const
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hmc hF
    (fun x _ => hdm x)
    (fun x hx => hdF x (by
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact ⟨hx.1.le, hx.2.le⟩)) hmi hi
  change (∫ x in a..b, (m*x+c : ℂ)*f x) = _ at he
  have hzero : F a = 0 := intervalIntegral.integral_same
  rw [hzero, mul_zero, sub_zero] at he
  have hnorm : ‖∫ x in a..b, (m:ℂ)*F x‖ ≤ |m| *B*(b-a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := |m| *B) (f := fun x => (m:ℂ)*F x) (by
        intro x hx
        have hx' : x ∈ Set.Icc a b := by
          rw [Set.uIoc_of_le hab] at hx
          exact ⟨hx.1.le, hx.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB x hx') (abs_nonneg m))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hb := hB b ⟨hab, le_rfl⟩
  have hprod : ‖(m*b+c : ℂ)*F b‖ ≤ |m*b+c| *B := by
    rw [norm_mul]
    norm_cast
    simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hb (abs_nonneg (m*b+c))
  push_cast
  rw [he]
  exact (norm_sub_le _ _).trans (by nlinarith)

lemma halasz_log_stationary_affine (u v a b m c : ℝ) (hu : 0 < u)
    (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, (m*x+c : ℝ)*halaszLogPhase u v x‖ ≤
      (|m*b+c|+|m| *(b-a))*(10*b/Real.sqrt u) := by
  apply halasz_affine_amplitude_bound _ _ _ _ _ _ hab
    ((halasz_log_phase_continuousOn u v a b ha).intervalIntegrable_of_Icc hab)
    (fun x hx => (halasz_log_phase_deriv u v x (ha.trans_le hx.1).ne').continuousAt)
    (by
      have hm : Measurable (halaszLogPhase u v) := by unfold halaszLogPhase; fun_prop
      exact hm.stronglyMeasurable)
  intro x hx
  exact (halasz_log_stationary_integral u v a x hu ha hx.1).trans
    (div_le_div_of_nonneg_right (by linarith [hx.2]) (Real.sqrt_nonneg u))

end TwoPointCorrelations

end OAI
end U50_11

section U50_12
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

lemma halasz_dyadic_phase (F : ℕ → ℂ) (N : ℕ) (u : ℝ) :
    mrtDyadicPolynomial F N u =
      ∑ n ∈ Ioc N (2 * N), (F n * halaszPowerPhase u n) / (n : ℂ) := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  apply sum_congr rfl
  intro n _
  have he : Complex.exp (((-Real.log (n : ℝ)) * u : ℝ) * Complex.I) =
      halaszPowerPhase u n := by
    unfold halaszPowerPhase
    congr 2
    push_cast
    ring
  rw [he]
  ring

lemma halasz_phase_factor_sq (u : ℝ) :
    (‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹) ^ 2 = 1 / (1 + u ^ 2) := by
  rw [inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma halasz_near_dyadic_bound (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E u : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    ‖mrtDyadicPolynomial F N u‖ ≤
      5 * (‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹ * A + E) := by
  rw [halasz_dyadic_phase]
  apply mrt_weighted_prefix_bound (fun n => F n * halaszPowerPhase u n) hN
    (by omega) (by omega) (by positivity)
  intro k hk
  change ‖halaszPhaseMean F u k‖ ≤ _
  have hc := hcenter k hk
  have hn := hnear k hk
  let w := halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)
  have hw : ‖w‖ = ‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹ := by
    simp [w]
  calc
    _ = ‖(halaszPhaseMean F u k - w * halaszPhaseMean F 0 k) +
        w * halaszPhaseMean F 0 k‖ := by congr 1; ring
    _ ≤ ‖halaszPhaseMean F u k - w * halaszPhaseMean F 0 k‖ +
        ‖w * halaszPhaseMean F 0 k‖ := norm_add_le _ _
    _ ≤ E * k + ‖w‖ * (A * k) := add_le_add hn
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg w))
    _ = _ := by rw [hw]; ring

lemma halasz_near_dyadic_square (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E u : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    ‖mrtDyadicPolynomial F N u‖ ^ 2 ≤ 50 * (A ^ 2 / (1 + u ^ 2) + E ^ 2) := by
  have hb := halasz_near_dyadic_bound F hN A E u hA hE hcenter hnear
  have hs := pow_le_pow_left₀ (norm_nonneg (mrtDyadicPolynomial F N u)) hb 2
  let K := ‖(1 : ℂ) + (-u : ℂ) * Complex.I‖⁻¹
  have he : K ^ 2 = 1 / (1 + u ^ 2) := halasz_phase_factor_sq u
  have hsq : (K * A + E) ^ 2 ≤ 2 * (K ^ 2 * A ^ 2 + E ^ 2) := by
    nlinarith [sq_nonneg (K * A - E)]
  calc
    _ ≤ (5 * (K * A + E)) ^ 2 := hs
    _ ≤ 50 * (K ^ 2 * A ^ 2 + E ^ 2) := by nlinarith
    _ = _ := by rw [he]; ring

theorem halasz_near_dyadic_energy (F : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (A E U : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hcenter : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean F 0 k‖ ≤ A * k)
    (hnear : ∀ u ∈ Set.Icc (-U) U, ∀ k ∈ Icc N (2 * N),
      ‖halaszPhaseMean F u k -
        (halaszPowerPhase u k / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean F 0 k‖ ≤ E * k) :
    (∫ u in -U..U, ‖mrtDyadicPolynomial F N u‖ ^ 2) ≤
      50 * Real.pi * A ^ 2 + 100 * U * E ^ 2 := by
  have hf : Continuous (fun u => ‖mrtDyadicPolynomial F N u‖ ^ 2) :=
    (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hg : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) := by
    fun_prop (disch := intro u; nlinarith [sq_nonneg u])
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -U ≤ U)
    (hf.intervalIntegrable _ _)
    (((hg.mul_const (A ^ 2)).add (continuous_const : Continuous (fun _ : ℝ => E ^ 2))).const_mul 50
      |>.intervalIntegrable (-U) U)
    (fun u hu => ?_)
  · simp only [Pi.add_apply] at hh
    have hi : (∫ u in -U..U, 50 * ((1 / (1 + u ^ 2)) * A ^ 2 + E ^ 2)) =
        50 * ((Real.arctan U - Real.arctan (-U)) * A ^ 2 + (2 * U) * E ^ 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hg.mul_const (A ^ 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, integral_one_div_one_add_sq,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hi] at hh
    have ha := Real.arctan_lt_pi_div_two U
    rw [Real.arctan_neg] at hh
    have hm := mul_le_mul_of_nonneg_right (show 2 * Real.arctan U ≤ Real.pi by linarith) (sq_nonneg A)
    nlinarith
  · convert halasz_near_dyadic_square F hN A E u hA hE hcenter (hnear u hu) using 1
    dsimp only [Pi.add_apply]
    ring

end TwoPointCorrelations

end OAI
end U50_12

section U50_13
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem halasz_cofactor_band_count :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      (2:ℝ)^(Icc 1 J).card ≤ (Real.log n)^(1/1000:ℝ) := by
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually halasz_band_power_cost,eventually_ge_atTop 2]
    with n hcost hn
  intro X hnX hX Q J hQ hband
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hln : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hlogX : Real.log (X:ℝ) ≤ 3*Real.log (n:ℝ) := by
    have hh := Real.log_le_log hX0 (show (X:ℝ) ≤ (n:ℝ)^3 by exact_mod_cast hX)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hsqrt : Real.sqrt (Real.log (X:ℝ)) ≤ 2*Real.sqrt (Real.log (n:ℝ)) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hln]
  have hupper : Real.log (mrtBandUpper Q J) ≤ 2*Real.sqrt (Real.log (n:ℝ)) := by
    have hpos : 0 < mrtBandUpper Q J := by unfold mrtBandUpper; positivity
    have hh := Real.log_le_log hpos hband
    rw [Real.log_exp] at hh
    exact hh.trans hsqrt
  have hh := hcost Q J hQ hupper
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using hh

theorem halasz_moderate_actual_cofactor :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∀ t τ : ℝ,
      (∀ v : ℝ, |v| ≤ X → squaredDistance F (mrtArchimedeanTwist τ) X ≤
        squaredDistance F (mrtArchimedeanTwist v) X) →
      |t|+(Real.log n)^8 ≤ X →
      |t-τ|+(Real.log n)^8 ≤ (Real.log X)^20 →
      (Real.log n)^(1/16:ℝ)/2 ≤ |t-τ| →
      ‖mrtCofactorPolynomial A (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨X₀,hcofactor⟩ := halasz_moderate_cofactor
  refine ⟨X₀,?_⟩
  filter_upwards [hcofactor,halasz_cofactor_band_count] with n hcofactor hcount
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb P Q J hQ hband A hA t τ hmin ht hmod haway
  exact hcofactor N a ha hbase hn X hnX hX F hF1 hFm hFb ℕ (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) A
    (fun _ _ _ hp => mrtPrimeBand_prime hp) hA (hcount X hnX hX Q J hQ hband)
    t τ hmin ht hmod haway

end TwoPointCorrelations

end OAI
end U50_13

section U50_14
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

def HalaszHighPrimeInput : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
    (1/10:ℝ)*Real.log (Real.log X) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ)

theorem HalaszHighPrimeInput.distance_off_unit (hhigh : HalaszHighPrimeInput) :
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ v τ : ℝ, |v| ≤ X → |τ| ≤ X → 1/2 ≤ |v-τ| →
      squaredDistance F (mrtArchimedeanTwist τ) X ≤
        squaredDistance F (mrtArchimedeanTwist v) X →
      (31/500:ℝ)*Real.log (Real.log X) ≤
        squaredDistance F (mrtArchimedeanTwist v) X := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhigh,halasz_moderate_distance_unit,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hhigh hmoderate hlogX
  intro F hF v τ hv hτ hsep hmin
  by_cases hu : |v-τ| ≤ (Real.log X)^20
  · have hh := hmoderate F hF ∅ v τ hsep hu hmin
    have he : mrtMissingCoefficient F ∅ = F := by
      funext n
      simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
    simpa only [he] using hh
  · have hupper : |v-τ| ≤ 2*X := by
      have hh := abs_sub v τ
      linarith
    have hh := hhigh (v-τ) (le_of_not_ge hu) hupper
    have hd := halasz_distance_from_minimizer F hF X v τ hmin
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX
    linarith

theorem HalaszHighPrimeInput.distance_cutoff (hhigh : HalaszHighPrimeInput) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), OneBounded F → ∀ v τ : ℝ,
      |v| ≤ X → |τ| ≤ X → 1/2 ≤ |v-τ| →
      squaredDistance F (mrtArchimedeanTwist τ) X ≤
        squaredDistance F (mrtArchimedeanTwist v) X →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (mrtArchimedeanTwist v) n := by
  obtain ⟨K₀,hK₀,hcut⟩ := halasz_distance_cutoff_loss
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hhigh.distance_off_unit
  have hll := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (500*(K+K₀)))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 2,hll]
    with n hn hn2 hlln
  intro X hnX hX F hF v τ hv hτ hsep hmin
  have hrep := hn₀ X (hn.trans hnX) F hF v τ hv hτ hsep hmin
  have hlogn : 0 < Real.log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlog : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hnX)
  have hllmono := Real.log_le_log hlogn hlog
  have hc := hcut F hF n X hn2 hnX hX v
  dsimp only [Function.comp_def] at hlln
  linarith

end TwoPointCorrelations

end OAI
end U50_14

section U50_15
namespace OAI

namespace TwoPointCorrelations

noncomputable def mrtAmplificationCost (r : ℕ) (y a : ℝ) : ℝ :=
  ((r : ℝ) + 1) * Real.log 2 + y +
    2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) + 2 * a * y

lemma mrt_mixed_threshold_exponent {η x y : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (j r : ℕ)
    (hr : (r : ℝ) * y ≤ x + y)
    (hcost : mrtAmplificationCost r y (mrtFrequencyExponent η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    -2 * mrtFrequencyExponent η (j + 1) * x +
      (((r : ℝ) + 1) * Real.log 2 + y) +
      2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) +
      2 * (r : ℝ) * mrtFrequencyExponent η j * y ≤
      -η * x / (2 * ((j : ℝ) + 2) ^ 2) := by
  have ha := mrtFrequencyExponent_nonneg hη hη' j
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * mrtFrequencyExponent η j
    by positivity)
  have hg := mrt_frequency_gap_saving hη hx j
  have he : 2 * x * (η / (4 * ((j : ℝ) + 2) ^ 2)) =
      η * x / (2 * ((j : ℝ) + 2) ^ 2) := by field_simp; ring
  unfold mrtAmplificationCost at hcost
  nlinarith

theorem mrt_mixed_threshold_bound {η x y τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (j r : ℕ) (hr : (r : ℝ) * y ≤ x + y)
    (hcost : mrtAmplificationCost r y (mrtFrequencyExponent η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
        (τ + (2 : ℝ) ^ (r + 1) * Real.exp y) * (r.factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * y) ^ (2 * r) ≤
      (τ + 1) * Real.exp (-η * x / (2 * ((j : ℝ) + 2) ^ 2)) := by
  let g := ((r : ℝ) + 1) * Real.log 2 + y
  let f := 2 * (r : ℝ) * Real.log (max 1 (r : ℝ))
  let d := -(2 * (r : ℝ) * mrtFrequencyExponent η j * y)
  have hpow : (2 : ℝ) ^ (r + 1) * Real.exp y = Real.exp g := by
    rw [mrt_nat_pow_eq_exp (by norm_num), ← Real.exp_add]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hden : Real.exp (-mrtFrequencyExponent η j * y) ^ (2 * r) =
      Real.exp d := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hg0 : 0 ≤ g := by
    dsimp [g]
    positivity
  have hg1 : 1 ≤ Real.exp g := Real.one_le_exp_iff.mpr hg0
  have hsum : τ + Real.exp g ≤ (τ + 1) * Real.exp g := by nlinarith
  rw [hpow, hden]
  calc
    _ ≤ Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
        ((τ + 1) * Real.exp g) * Real.exp f / Real.exp d := by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos d).le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      · exact mrt_factorial_square_exp r
      · positivity
      · positivity
    _ = (τ + 1) * Real.exp
        (-2 * mrtFrequencyExponent η (j + 1) * x + g + f - d) := by
      have he : Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x + g + f - d) =
          Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
            Real.exp g * Real.exp f / Real.exp d := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add]
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ τ + 1)
      apply Real.exp_le_exp.mpr
      dsimp [g, f, d]
      convert mrt_mixed_threshold_exponent hη hη' hx j r hr hcost using 1
      ring

lemma mrt_amplification_cost_bound {Y u a : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y) a ≤
      (Real.log u / Real.log Y + 2) * Real.log 2 + Real.log Y +
        2 * (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) +
        2 * a * Real.log Y := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  have hr := (mrt_amplification_order_bounds hY1 hu1).2.2.le
  have hc := mrt_amplification_log_cost hY hu hY0 hu0
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hlog2
  unfold mrtAmplificationCost
  nlinarith

theorem mrt_mixed_threshold_amplification {η Y u τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hY : 1 < Y) (hu : 1 ≤ u) (hτ : 0 ≤ τ) (j : ℕ)
    (hcost : mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y)
        (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder Y u + 1) * Y) *
        ((mrtAmplificationOrder Y u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder Y u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hy := Real.log_pos hY
  have hr := mul_le_mul_of_nonneg_right
    (mrt_amplification_order_bounds hY hu).2.2.le hy.le
  rw [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hr
  simpa only [Real.exp_log (by linarith : 0 < Y)] using
    mrt_mixed_threshold_bound hη hη' (Real.log_nonneg hu) hy.le hτ j
      (mrtAmplificationOrder Y u) hr hcost

end TwoPointCorrelations

end OAI
end U50_15

section U50_16
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_first_resolution_lower (A : ℕ) (hA : 500000 ≤ A) {H Q : ℝ}
    (hL : 1 ≤ Real.log H) (hLL : 0 ≤ Real.log (Real.log H))
    (hQ : 1 < Q) (hQH : Q ≤ H) :
    (Real.log H)^100 ≤ mrtBaseResolution (minorArcFirstLower A H) Q (1/100) := by
  have hL0 : 0 < Real.log H := by linarith
  have hA' : (500000:ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hA' hLL
  have hmono := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have he : (Real.log H)^100 = Real.exp (100*Real.log (Real.log H)) := by
    rw [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log hL0]
  rw [he, mrtBaseResolution, minor_arc_first_lower_log]
  apply Real.exp_le_exp.mpr
  linarith

set_option maxRecDepth 2000 in
lemma mrt_first_kernel_error (A : ℕ) (hA : 500000 ≤ A) {H Q : ℝ}
    (hL : 1 ≤ Real.log H) (hLL : 0 ≤ Real.log (Real.log H))
    (hQ : 1 < Q) (hQH : Q ≤ H) :
    33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H) Q (1/100))⁻¹ +
      2*(minorArcFirstLower A H)⁻¹ +
      1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H) Q (1/100))⁻¹*
        (1+Q/H) ≤ (33792*Real.exp 1+2+2048*Real.exp 2)/(Real.log H)^100 := by
  have hH0 : 0 < H := (by linarith : 0 < Q).trans_le hQH
  have hL0 : 0 < Real.log H := by linarith
  have hp : 0 < (Real.log H)^100 := by positivity
  have hres := mrt_first_resolution_lower A hA hL hLL hQ hQH
  have hfirst : (Real.log H)^100 ≤ minorArcFirstLower A H :=
    pow_le_pow_right₀ hL (by omega : 100 ≤ 5*A)
  have hr : (mrtBaseResolution (minorArcFirstLower A H) Q (1/100))⁻¹ ≤
      ((Real.log H)^100)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hres
  have hf : (minorArcFirstLower A H)⁻¹ ≤ ((Real.log H)^100)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hfirst
  have hq : 1+Q/H ≤ 2 := by
    have hh := (div_le_one hH0).mpr hQH
    linarith
  have hb : 1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H) Q (1/100))⁻¹*
      (1+Q/H) ≤ 1024*Real.exp 2*((Real.log H)^100)⁻¹*2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hq (by positivity) (by positivity)
  calc
    _ ≤ 33792*Real.exp 1*((Real.log H)^100)⁻¹ +
        2*((Real.log H)^100)⁻¹+1024*Real.exp 2*((Real.log H)^100)⁻¹*2 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
        (mul_le_mul_of_nonneg_left hf (by norm_num))) hb
    _ = _ := by ring

theorem mrt_first_kernel_error_eventually (A : ℕ) (hA : 500000 ≤ A) :
    ∀ᶠ H : ℝ in atTop,
      33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
        (minorArcFirstUpper H) (1/100))⁻¹ +
      2*(minorArcFirstLower A H)⁻¹ +
      1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
        (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H) ≤
        (33792*Real.exp 1+2+2048*Real.exp 2)/(Real.log H)^100 := by
  filter_upwards [minor_arc_first_band_scale A 0 (by omega)] with H hscale
  obtain ⟨hH, hL, hLL, hP, _, _, hPQ, hQU, _, _⟩ := hscale
  apply mrt_first_kernel_error A hA (by linarith) (by linarith) (by linarith)
  exact hQU.trans (div_le_self (by linarith) (one_le_pow₀ (by linarith : 1 ≤ Real.log H)))

end TwoPointCorrelations

end OAI
end U50_16

section U50_17
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma mrt_working_upper_log {H : ℕ} {W : ℝ} (hW : 2 ≤ W)
    (hpower : W ^ (6 : ℕ) ≤ (mrtWorkingLength H W : ℝ)) :
    2 ≤ (mrtWorkingLength H W : ℝ) / W ^ (3 : ℕ) ∧
      Real.log (mrtWorkingLength H W : ℝ) / 2 ≤
        Real.log ((mrtWorkingLength H W : ℝ) / W ^ (3 : ℕ)) := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hthird : 2 ≤ W ^ (3 : ℕ) :=
    hW.trans (le_self_pow₀ hW1 (by decide))
  have hthirdQ : W ^ (3 : ℕ) ≤ (mrtWorkingLength H W : ℝ) / W ^ (3 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    simpa only [← pow_add] using hpower
  have hh0 : (0 : ℝ) < mrtWorkingLength H W :=
    (pow_pos hW0 6).trans_le hpower
  have hlog := Real.log_le_log (pow_pos hW0 6) hpower
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  refine ⟨hthird.trans hthirdQ, ?_⟩
  rw [Real.log_div hh0.ne' (pow_ne_zero 3 hW0.ne'), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

lemma mrt_working_band_budget (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 10 ≤ Real.log W) (hW0 : 0 < W)
    (hQ : 1 < Q) (hQH : Q ≤ mrtWorkingLength H W) :
    8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 100 : ℝ) * Real.log (W ^ A) := by
  have hh : (1 : ℝ) < mrtWorkingLength H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (mrt_working_length_loglog hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (show 0 ≤ Real.log W by linarith)
  rw [Real.log_pow]
  nlinarith

lemma mrt_working_band_resolution (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 1 ≤ W) (hQ : 1 < Q)
    (hQH : Q ≤ mrtWorkingLength H W) :
    W ^ (100 : ℕ) ≤ mrtBaseResolution (W ^ A) Q (1 / 100) := by
  have hW0 : 0 < W := by linarith
  have hh : (1 : ℝ) < mrtWorkingLength H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (mrt_working_length_loglog hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (Real.log_nonneg hW)
  rw [show W ^ (100 : ℕ) = Real.exp ((100 : ℝ) * Real.log W) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hW0]
    congr 1
    ring, mrtBaseResolution, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_nonneg hW]

lemma mrt_working_band_density (A : ℕ) {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hLH : 1 ≤ Real.log (H : ℝ))
    (hWH : W ≤ (Real.log (H : ℝ)) ^ (5 : ℕ))
    (hpower : W ^ (6 : ℕ) ≤ (mrtWorkingLength H W : ℝ))
    (hcap : Real.sqrt W / 4 ≤ Real.log (mrtWorkingCap W : ℝ))
    (hsmall : Real.log W ≤ W ^ (1 / 4 : ℝ)) :
    Real.log (W ^ A) / Real.log ((mrtWorkingLength H W : ℝ) / W ^ (3 : ℕ)) ≤
      10 * (A : ℝ) * (Real.log (Real.log (H : ℝ)) / Real.log H +
        W ^ (-(1 / 4 : ℝ))) := by
  have hW0 : 0 < W := by linarith
  have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
  obtain ⟨hQ, hlogQ⟩ := mrt_working_upper_log hW hpower
  have hLL : 0 ≤ Real.log (Real.log (H : ℝ)) := Real.log_nonneg hLH
  have hR : 0 ≤ Real.log (Real.log (H : ℝ)) / Real.log H :=
    div_nonneg hLL (by linarith)
  have htail : 0 ≤ W ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hW0.le _
  rw [Real.log_pow]
  by_cases hcut : (H : ℝ) ≤ Real.exp (Real.sqrt W)
  · have heq : mrtWorkingLength H W = H := by simp [mrtWorkingLength, hcut]
    rw [heq] at hlogQ ⊢
    have hwlog := Real.log_le_log hW0 hWH
    rw [Real.log_pow] at hwlog
    norm_num only [Nat.cast_ofNat] at hwlog
    calc
      _ ≤ ((A : ℝ) * Real.log W) / (Real.log H / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hA0 (Real.log_nonneg (by linarith)))
          (by linarith) hlogQ
      _ = (2 * (A : ℝ) * Real.log W) / Real.log H := by ring
      _ ≤ (10 * (A : ℝ) * Real.log (Real.log (H : ℝ))) / Real.log H := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hwlog hA0]
      _ = 10 * (A : ℝ) * (Real.log (Real.log (H : ℝ)) / Real.log H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail) (by positivity)
  · have heq : mrtWorkingLength H W = mrtWorkingCap W := by simp [mrtWorkingLength, hcut]
    rw [heq] at hlogQ ⊢
    have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW0
    have hlo : Real.sqrt W / 8 ≤
        Real.log ((mrtWorkingCap W : ℝ) / W ^ (3 : ℕ)) := by linarith
    calc
      _ ≤ ((A : ℝ) * Real.log W) / (Real.sqrt W / 8) :=
        div_le_div_of_nonneg_left (mul_nonneg hA0 (Real.log_nonneg (by linarith)))
          (by positivity) hlo
      _ ≤ ((A : ℝ) * W ^ (1 / 4 : ℝ)) / (Real.sqrt W / 8) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hA0) (by positivity)
      _ = 8 * (A : ℝ) * W ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        have he : W ^ (1 / 4 : ℝ) / W ^ (1 / 2 : ℝ) = W ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hW0]
          norm_num
        calc
          _ = 8 * (A : ℝ) * (W ^ (1 / 4 : ℝ) / W ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := by nlinarith [mul_nonneg hA0 hR, mul_nonneg hA0 htail]

end TwoPointCorrelations

end OAI
end U50_17

section U50_18
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma mrt_log_bin_lower_endpoint {H P : ℝ} (hH : 1 ≤ H) (hP : 0 < P)
    {k : ℕ} (hk : ⌊H * Real.log P⌋₊ ≤ k) :
    Real.exp (-1) * P ≤ mrtPrimeLogLower H k := by
  have hH0 : 0 < H := by linarith
  have hkR : (⌊H * Real.log P⌋₊ : ℝ) ≤ k := by exact_mod_cast hk
  have hf : H * Real.log P < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one (H * Real.log P)).trans_le (by linarith)
  have hi : (1 : ℝ) / H ≤ 1 := (div_le_one hH0).mpr hH
  have hl : Real.log P - 1 ≤ (k : ℝ) / H := by
    have hh : Real.log P < ((k : ℝ) + 1) / H :=
      (lt_div_iff₀ hH0).mpr (by nlinarith)
    rw [add_div] at hh
    linarith
  calc
    _ = Real.exp (Real.log P - 1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hP]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hl

lemma mrt_log_bin_endpoints {H P Q : ℝ} (hH : 1 ≤ H) (hP : 0 < P) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊) :
    Real.exp (-1) * P ≤ mrtPrimeLogLower H k ∧ mrtPrimeLogLower H k ≤ Q :=
  ⟨mrt_log_bin_lower_endpoint hH hP (mem_Icc.mp hk).1,
    mrt_prime_log_lower_le_upper (by linarith) hQ (mem_Icc.mp hk).2⟩

lemma mrt_log_bin_prime_support {H : ℝ} (hH : 2 ≤ H) {p : ℕ} (hp : 1 ≤ p) :
    mrtPrimeLogLower H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 2 * mrtPrimeLogLower H (mrtPrimeLogBin H p) := by
  have hb := mrt_prime_log_bin_bounds (by linarith : 0 < H) hp
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mrt_prime_log_width hH).2.1
    (Real.exp_pos _).le

end TwoPointCorrelations

end OAI
end U50_18

section U50_19
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_sparse_product_split (S : Finset ℝ) (Q R : ℝ → ℂ)
    {θ U CR CQ : ℝ}
    (hR : (∑ t ∈ S, ‖R t‖^2) ≤ CR)
    (hQ : (∑ t ∈ S.filter (fun t => θ ≤ ‖Q t‖), ‖Q t‖^2) ≤ CQ)
    (hpoint : ∀ t ∈ S, θ ≤ ‖Q t‖ → ‖R t‖ ≤ U) :
    (∑ t ∈ S, ‖Q t*R t‖^2) ≤ θ^2*CR+U^2*CQ := by
  let L := S.filter (fun t => θ ≤ ‖Q t‖)
  let K := S.filter (fun t => ¬θ ≤ ‖Q t‖)
  have hsmall : (∑ t ∈ K, ‖Q t*R t‖^2) ≤ θ^2*CR := by
    calc
      _ ≤ ∑ t ∈ K, θ^2*‖R t‖^2 := by
        apply sum_le_sum
        intro t ht
        have hqt : ‖Q t‖ ≤ θ := (lt_of_not_ge (mem_filter.mp ht).2).le
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hqt 2) (sq_nonneg _)
      _ = θ^2*∑ t ∈ K, ‖R t‖^2 := (mul_sum _ _ _).symm
      _ ≤ θ^2*∑ t ∈ S, ‖R t‖^2 := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
        (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  have hlarge : (∑ t ∈ L, ‖Q t*R t‖^2) ≤ U^2*CQ := by
    calc
      _ ≤ ∑ t ∈ L, U^2*‖Q t‖^2 := by
        apply sum_le_sum
        intro t ht
        have hr := hpoint t (mem_filter.mp ht).1 (mem_filter.mp ht).2
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _)
      _ = U^2*∑ t ∈ L, ‖Q t‖^2 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
  have he := sum_filter_add_sum_filter_not S (fun t => θ ≤ ‖Q t‖)
    (fun t => ‖Q t*R t‖^2)
  change (∑ t ∈ L, ‖Q t*R t‖^2)+(∑ t ∈ K, ‖Q t*R t‖^2) = _ at he
  linarith

theorem mrt_set_product_split (Q R : ℝ → ℂ)
    (hQc : Continuous Q) (hRc : Continuous R)
    {E : Set ℝ} (hE : MeasurableSet E) {T θ U CR CQ : ℝ}
    (hT : 0 ≤ T) (hET : E ⊆ Set.Ioc (-T) T)
    (hR : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) → (∑ t ∈ S, ‖R t‖^2) ≤ CR)
    (hQ : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E ∧ θ ≤ ‖Q t‖) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) → (∑ t ∈ S, ‖Q t‖^2) ≤ CQ)
    (hpoint : ∀ t ∈ E, θ ≤ ‖Q t‖ → ‖R t‖ ≤ U) :
    (∫ t in E, ‖Q t*R t‖^2) ≤ 4*(θ^2*CR+U^2*CQ) := by
  apply mrt_set_integral_of_samples (fun t => ‖Q t*R t‖^2)
    ((hQc.mul hRc).norm.pow 2) (fun _ => sq_nonneg _) hE hT hET
  intro S hS hsep
  apply mrt_sparse_product_split S Q R (hR S hS hsep)
  · apply hQ (S.filter (fun t => θ ≤ ‖Q t‖))
    · intro t ht
      exact ⟨hS t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    · intro t ht s hs hts
      exact hsep t (mem_filter.mp ht).1 s (mem_filter.mp hs).1 hts
  · intro t ht hqt
    exact hpoint t (hS t ht) hqt

end TwoPointCorrelations

end OAI
end U50_19

section U50_20
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_general_typical_witnessed_energy {ι κ β : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (hlow : ∀ k ∈ K, 1 ≤ lower k)
    (F : ℕ → ℂ)
    (hF : Multiplicative F)
    (hFb : OneBounded F)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ Set.Ioc (-T) T) (A : κ → ℝ)
    (hsmall : ∀ k ∈ K, ∀ t ∈ E,
      ‖mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
        (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖ ≤ A k)
    (hcover : ∀ t ∈ E, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => F p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let C := mrtTypicalCoefficient (J.erase j) P F
  let Q : κ → ℝ → ℂ := fun k =>
    mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
      (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * mrtCofactorPolynomial (P j) C N (lower k) t
  let D := mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N
  have hG : Continuous G := continuous_finsetSum K (fun k _ =>
    (mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous (P j) C N (lower k)))
  have hc := mrt_witnessed_cofactor_energy K Q A lower (P j) C
    (mrtTypicalCoefficient_oneBounded _ _ _ hFb) hN hlow B Pprev Y hY hprev hprevbin
    (fun _ => F) (fun b hb p hp => hFb p (hprev b hb p hp).pos) V hV hT hE hET
    (fun _ _ => mrtExponentialPolynomial_continuous _ _ _) hsmall hcover
  change (∫ t in E, ‖G t‖ ^ 2) ≤ _ at hc
  have herr := mrt_typical_general_prime_mean_square J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [mrt_extracted_prime_bins K (P j) bin hbin lower N F
    (mrtTypicalCoefficient (J.erase j) P F)] at herr
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (mrt_restricted_energy_split D G
    (mrtExponentialPolynomial_continuous _ _ _) hG hT.le hET).trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  convert hh using 1; ring

end TwoPointCorrelations

end OAI
end U50_20

section U50_21
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory

noncomputable def halaszLogAmplitude0 (u v m c x : ℝ) : ℝ :=
  (m*x+c) / halaszLogSlope u v x

noncomputable def halaszLogAmplitude2 (u v m c x : ℝ) : ℝ :=
  m/(halaszLogSlope u v x)^2 +
    (m*x+c)*u/(x^2*(halaszLogSlope u v x)^3)

noncomputable def halaszLogAmplitude2Deriv (u v m c x : ℝ) : ℝ :=
  3*m*u/(x^2*(halaszLogSlope u v x)^3) -
    2*(m*x+c)*u/(x^3*(halaszLogSlope u v x)^3) +
    3*(m*x+c)*u^2/(x^4*(halaszLogSlope u v x)^4)

lemma halasz_log_amplitude0_deriv (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (halaszLogAmplitude0 u v m c)
      (m/(halaszLogSlope u v x) +
        (m*x+c)*halaszLogReciprocalDeriv u v x) x := by
  have hh := (((hasDerivAt_id x).const_mul m).add_const c).mul
    (halasz_log_reciprocal_deriv u v x hx hd)
  convert hh using 1
  · funext y
    simp only [halaszLogAmplitude0, div_eq_mul_inv, Pi.mul_apply, id_eq]
  · dsimp only [id_eq]
    ring

lemma halasz_log_amplitude2_deriv (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (halaszLogAmplitude2 u v m c)
      (halaszLogAmplitude2Deriv u v m c x) x := by
  have hD : HasDerivAt (halaszLogSlope u v) (-u/x^2) x := by
    convert ((hasDerivAt_const x u).div (hasDerivAt_id x) hx).sub_const v using 1
    · rfl
    · simp only [id_eq, zero_mul, mul_one, zero_sub, neg_div]
  have hw := ((hasDerivAt_id x).const_mul m).add_const c
  have h1 := (hasDerivAt_const x m).div (hD.pow 2) (pow_ne_zero 2 hd)
  have h2 := (hw.mul_const u).div
    (((hasDerivAt_id x).pow 2).mul (hD.pow 3))
    (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 hd))
  convert h1.add h2 using 1
  · rfl
  · dsimp only [halaszLogAmplitude2Deriv, id_eq, Pi.pow_apply, Pi.mul_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hx, hd]
    ring

noncomputable def halaszLogDoublePrimitive (u v m c x : ℝ) : ℂ :=
  halaszLogPhase u v x * ((halaszLogAmplitude2 u v m c x:ℂ) -
    Complex.I*(halaszLogAmplitude0 u v m c x:ℂ))

lemma halasz_log_double_primitive_deriv (u v m c x : ℝ) (hx : x ≠ 0)
    (hd : halaszLogSlope u v x ≠ 0) :
    HasDerivAt (halaszLogDoublePrimitive u v m c)
      (((m*x+c:ℝ):ℂ)*halaszLogPhase u v x +
        (halaszLogAmplitude2Deriv u v m c x:ℂ)*halaszLogPhase u v x) x := by
  have hh := (halasz_log_phase_deriv u v x hx).mul
    ((halasz_log_amplitude2_deriv u v m c x hx hd).ofReal_comp.sub
      ((halasz_log_amplitude0_deriv u v m c x hx hd).ofReal_comp.const_mul Complex.I))
  convert hh using 1
  · rfl
  · dsimp only [halaszLogAmplitude0, halaszLogAmplitude2, halaszLogReciprocalDeriv, Pi.sub_apply]
    push_cast
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
    have hd' : (halaszLogSlope u v x:ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp [hx', hd']
    ring_nf
    simp only [Complex.I_sq]
    ring

lemma halasz_log_amplitude2_deriv_continuousOn (u v m c a b : ℝ) (ha : 0 < a)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    ContinuousOn (halaszLogAmplitude2Deriv u v m c) (Set.Icc a b) := by
  have hx (x : ℝ) (h : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le h.1).ne'
  have hD : ContinuousOn (halaszLogSlope u v) (Set.Icc a b) :=
    (continuousOn_const.div continuousOn_id hx).sub continuousOn_const
  have hw : ContinuousOn (fun x : ℝ => m*x+c) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).add continuousOn_const
  apply ContinuousOn.add
  · apply ContinuousOn.sub
    · exact continuousOn_const.div ((continuousOn_id.pow 2).mul (hD.pow 3))
        (fun x h => mul_ne_zero (pow_ne_zero 2 (hx x h)) (pow_ne_zero 3 (hd x h)))
    · exact ((continuousOn_const.mul hw).mul continuousOn_const).div
        ((continuousOn_id.pow 3).mul (hD.pow 3))
        (fun x h => mul_ne_zero (pow_ne_zero 3 (hx x h)) (pow_ne_zero 3 (hd x h)))
  · exact ((continuousOn_const.mul hw).mul continuousOn_const).div
      ((continuousOn_id.pow 4).mul (hD.pow 4))
      (fun x h => mul_ne_zero (pow_ne_zero 4 (hx x h)) (pow_ne_zero 4 (hd x h)))

theorem halasz_log_double_integral (u v m c a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, halaszLogSlope u v x ≠ 0) :
    (∫ x in a..b, ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) =
      halaszLogDoublePrimitive u v m c b - halaszLogDoublePrimitive u v m c a -
        ∫ x in a..b, (halaszLogAmplitude2Deriv u v m c x:ℂ)*halaszLogPhase u v x := by
  have hphase := halasz_log_phase_continuousOn u v a b ha
  have hwi : IntervalIntegrable (fun x => ((m*x+c:ℝ):ℂ)*halaszLogPhase u v x) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)).mul hphase).intervalIntegrable_of_Icc hab
  have hdi : IntervalIntegrable (fun x => (halaszLogAmplitude2Deriv u v m c x:ℂ)*
      halaszLogPhase u v x) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (halasz_log_amplitude2_deriv_continuousOn u v m c a b ha hd)).mul hphase).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => halasz_log_double_primitive_deriv u v m c x
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa only [Set.uIcc_of_le hab] using hx).1).ne'
      (hd x (by simpa only [Set.uIcc_of_le hab] using hx))) (hwi.add hdi)
  rw [intervalIntegral.integral_add hwi hdi] at he
  exact eq_sub_of_add_eq he

end TwoPointCorrelations

end OAI
end U50_21

section U50_22
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_dyadic_sub (F G : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial (fun n => F n - G n) N t =
      mrtDyadicPolynomial F N t - mrtDyadicPolynomial G N t := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  simp only [sub_div, sub_mul, sum_sub_distrib]

lemma halasz_exceptional_coefficient_mass {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ioc N (2 * N),
      ‖(F n - mrtTypicalCoefficient J P F n) / (n : ℂ)‖ ^ 2) ≤
      (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ^ 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), if ¬mrtTypical J P n then (1 / (N : ℝ)) ^ 2 else 0 := by
      apply sum_le_sum
      intro n hn
      have hn0 : 0 < n := hN.trans (mem_Ioc.mp hn).1
      have hnR : (N : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
      by_cases ht : mrtTypical J P n
      · simp [mrtTypicalCoefficient, ht]
      · simp only [mrtTypicalCoefficient, ht, ite_false, sub_zero, not_false_eq_true, ite_true]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_div, Complex.norm_natCast]
        exact (div_le_div_of_nonneg_right (hF n hn0) (by positivity)).trans
          (one_div_le_one_div_of_le hNr hnR)
    _ = _ := by rw [← sum_filter]; simp [div_eq_mul_inv]

theorem halasz_exceptional_dyadic_energy {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial F N t -
        mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖ ^ 2) ≤
      8 * Real.exp 1 * (T / N + 2) *
        (((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm := mrt_dirichlet_mean_square_subset (Ioc N (2 * N))
    (N := 2 * N) (by
      intro n hn
      exact mem_Ioc.mpr ⟨lt_trans hN (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩)
    (fun n => (F n - mrtTypicalCoefficient J P F n) / (n : ℂ)) hT
  change (∫ t in -T..T, ‖mrtDyadicPolynomial
    (fun n => F n - mrtTypicalCoefficient J P F n) N t‖ ^ 2) ≤ _ at hm
  simp_rw [halasz_dyadic_sub] at hm
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + ((2 * N : ℕ) : ℝ)) *
        ((((Ioc N (2 * N)).filter (fun n => ¬mrtTypical J P n)).card : ℝ) / N ^ 2) :=
      mul_le_mul_of_nonneg_left (halasz_exceptional_coefficient_mass J P F hF hN) (by positivity)
    _ = _ := by push_cast; field_simp

end TwoPointCorrelations

end OAI
end U50_22

section U50_23
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory

lemma halasz_typical_near_bound (B : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (C D L M : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hcenter : ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B 0 k‖ ≤ C*(Real.exp (-2*M/5)+L^(-1/4:ℝ))*k)
    (hnear : ∀ u ∈ Set.Icc (-(L^(1/16:ℝ))) (L^(1/16:ℝ)), ∀ k ∈ Icc N (2*N),
      ‖halaszPhaseMean B u k-
        (halaszPowerPhase u k/(1+(-u:ℂ)*Complex.I))*halaszPhaseMean B 0 k‖ ≤
          (D*L^(-3/50:ℝ))*k) :
    (∫ u in -(L^(1/16:ℝ))..(L^(1/16:ℝ)), ‖mrtDyadicPolynomial B N u‖^2) ≤
      (100*Real.pi*C^2+100*D^2)*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh := halasz_near_dyadic_energy B hN
    (C*(Real.exp (-2*M/5)+L^(-1/4:ℝ))) (D*L^(-3/50:ℝ)) (L^(1/16:ℝ))
    (by positivity) (by positivity) (by positivity) hcenter hnear
  apply hh.trans
  have he : Real.exp (-2*M/5)^2=Real.exp (-4*M/5) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hp : (L^(-1/4:ℝ))^2 ≤ L^(-1/32:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have ha : (C*(Real.exp (-2*M/5)+L^(-1/4:ℝ)))^2 ≤
      2*C^2*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
    have hsum : (Real.exp (-2*M/5)+L^(-1/4:ℝ))^2 ≤
        2*(Real.exp (-4*M/5)+L^(-1/32:ℝ)) := by
      nlinarith [sq_nonneg (Real.exp (-2*M/5)-L^(-1/4:ℝ))]
    have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    nlinarith
  have hb : L^(1/16:ℝ)*(D*L^(-3/50:ℝ))^2 ≤ D^2*L^(-1/32:ℝ) := by
    have hpow : L^(1/16:ℝ)*(L^(-3/50:ℝ))^2=L^(-23/400:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hL0.le,←Real.rpow_add hL0]
      norm_num
    calc
      _ = D^2*(L^(1/16:ℝ)*(L^(-3/50:ℝ))^2) := by ring
      _ = D^2*L^(-23/400:ℝ) := by rw [hpow]
      _  ≤  _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (sq_nonneg D)
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 50*Real.pi by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 100 by norm_num)
  have hde := mul_nonneg (sq_nonneg D) (Real.exp_pos (-4*M/5)).le
  nlinarith

end TwoPointCorrelations

end OAI
end U50_23

section U50_24
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem halasz_high_prime_of_three_phases
    (hphase : ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ p ∈ mrtPrimePowerTail (27/40) X,
          Real.cos ((k:ℝ)*u*Real.log (p:ℝ))/(p:ℝ)| ≤ K) :
    HalaszHighPrimeInput := by
  obtain ⟨K,hphase⟩ := hphase
  obtain ⟨C,hC,hmass⟩ := mrt_prime_power_tail_mass
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (10240*((81/256)*C+(95/256)*K)))
  filter_upwards [hphase,hll,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X hp hlarge hL
  intro u hu hux
  let P := mrtPrimePowerTail (27/40) X
  have hs : (13/40:ℝ)*Real.log (Real.log X)-C ≤ ∑ p ∈ P, 1/(p:ℝ) := by
    simpa only [show (1:ℝ)-27/40=13/40 by norm_num] using
      hmass (27/40) (by norm_num) (by norm_num) X hL
  have hsum (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
      |∑ p ∈ P, (1/(p:ℝ))*Real.cos ((k:ℝ)*(u*Real.log (p:ℝ)))| ≤ K := by
    simpa only [P,div_eq_mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using
      hp u hu hux k hk hk3
  have h₁ := hsum 1 (by omega) (by omega)
  simp only [Nat.cast_one,one_mul] at h₁
  have h₂ := hsum 2 (by omega) (by omega)
  have h₃ := hsum 3 (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  have hrep := halasz_weighted_cosine_repulsion P (fun p => 1/(p:ℝ))
    (fun p => u*Real.log (p:ℝ)) (fun p _ => by positivity) K h₁ h₂ h₃
  have hsub : P ⊆ primesUpTo X := by
    intro p hp
    have hh : p ∈ sievePrimesUpTo (X:ℝ) := (mem_sdiff.mp hp).1
    rwa [mrt_sievePrimesUpTo_nat] at hh
  have hfull : (∑ p ∈ P, (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|)) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ) := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ => (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|))
      hsub (fun p _ _ => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.abs_cos_le_one _)))
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hh
  apply le_trans _ hfull
  dsimp only [Function.comp_def] at hlarge
  have hll0 : 0 ≤ Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith only [hs,hrep,hlarge,hll0]

end TwoPointCorrelations

end OAI
end U50_24

section U50_25
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem HalaszHighPrimeInput.actual_cofactor (hhigh : HalaszHighPrimeInput) :
    ∃ X₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (a : ℝ), 1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊:ℝ) →
      n = ⌊(2*N:ℝ)/a⌋₊ → ∀ X : ℕ, n ≤ X → X ≤ n^3 →
      ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (P Q : ℝ) (J : ℕ), 1 ≤ Real.log Q →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∀ t τ : ℝ,
      |τ| ≤ X →
      (∀ v : ℝ, |v| ≤ X → squaredDistance F (mrtArchimedeanTwist τ) X ≤
        squaredDistance F (mrtArchimedeanTwist v) X) →
      |t|+(Real.log n)^8 ≤ X → (Real.log n)^(1/16:ℝ)/2 ≤ |t-τ| →
      ‖mrtCofactorPolynomial A (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        (Real.log n)^(-1/40:ℝ) := by
  obtain ⟨C,K,X₀,hC,hK,hcofactor⟩ := halasz_exceptional_typical_window
  refine ⟨X₀,?_⟩
  have hlog : Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhigh.distance_cutoff K,halasz_cofactor_band_count,
    hlog.eventually (halasz_exceptional_decay C hC.le),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with n hcut hcount hdec hln
  intro N a ha hbase hn X hnX hX F hF1 hFm hFb P Q J hQ hband A hA t τ hτ hmin ht haway
  have hM : 0 ≤ (3/100:ℝ)*Real.log (Real.log n) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hln)
  have hd : ∀ v:ℝ, |v-t| ≤ (Real.log n)^8 → 1/2 ≤ |v-τ| →
      2*((3/100:ℝ)*Real.log (Real.log n))+K ≤
        squaredDistance F (mrtArchimedeanTwist v) n := by
    intro v hv hunit
    have hvX : |v| ≤ X := by
      have hh := abs_add_le (v-t) t
      rw [sub_add_cancel] at hh
      linarith
    exact hcut X hnX hX F hFb v τ hvX hτ hunit (hmin v hvX)
  have hb := hcofactor N a ha hbase F hF1 hFm hFb ℕ (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) A
    (fun _ _ _ hp => mrtPrimeBand_prime hp) hA t τ
    ((3/100:ℝ)*Real.log (Real.log n)) hM (by simpa only [← hn] using hd)
  have hsave := hdec ((2:ℝ)^(Icc 1 J).card) (τ-t) (by positivity)
    (hcount X hnX hX Q J hQ hband) (by simpa only [abs_sub_comm] using haway)
  apply hb.trans
  simpa only [← hn,mul_comm C] using hsave

end TwoPointCorrelations

end OAI
end U50_25

section U50_26
namespace OAI

namespace TwoPointCorrelations

lemma mrt_amplification_cost_coarse {Y u a : ℝ}
    (hY0 : 0 < Y) (hu0 : 0 < u) (hY : 1 ≤ Real.log Y)
    (hYu : Real.log Y ≤ Real.log u) (ha : a ≤ 1 / 4) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y) a ≤
      8 * (Real.log u / Real.log Y) * (Real.log (Real.log u) + 1) +
        2 * Real.log Y := by
  have hu : 1 ≤ Real.log u := hY.trans hYu
  have hx0 : 0 ≤ Real.log u := by linarith
  have hy0 : 0 < Real.log Y := by linarith
  have hq : 1 ≤ Real.log u / Real.log Y := (le_div_iff₀ hy0).mpr (by simpa using hYu)
  have hl : 1 ≤ Real.log (Real.log u) + 1 := by
    linarith [Real.log_nonneg hu]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := mul_le_mul_of_nonneg_left hlog1
    (show 0 ≤ Real.log u / Real.log Y + 2 by positivity)
  have hql := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.log u / Real.log Y by positivity)
  have hq1 := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ Real.log (Real.log u) + 1 by positivity)
  have hay := mul_le_mul_of_nonneg_right ha hy0.le
  have hc := mrt_amplification_cost_bound hY hu hY0 hu0 (a := a)
  nlinarith

lemma mrt_mixed_scale_guard {η x y d : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hsep : 32 * d * (Real.log x + 1) ≤ η * y)
    (hsize : 8 * d * y ≤ η * x) :
    8 * (x / y) * (Real.log x + 1) + 2 * y ≤ η * x / (2 * d) := by
  have hh := mul_le_mul_of_nonneg_left hsep (div_nonneg hx hy.le)
  have he : x / y * (η * y) = η * x := by field_simp
  rw [he] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
  nlinarith

theorem mrt_amplification_cost_of_separation {η Y u : ℝ}
    (hη : 0 ≤ η) (j : ℕ) (hY0 : 0 < Y) (hu0 : 0 < u)
    (hY : 1 ≤ Real.log Y) (hYu : Real.log Y ≤ Real.log u)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * Real.log Y ≤ η * Real.log u) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y)
        (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2) := by
  apply (mrt_amplification_cost_coarse hY0 hu0 hY hYu
    (show mrtFrequencyExponent η j ≤ 1 / 4 by
      have hh := (mrtFrequencyExponent_bounds hη j).2
      linarith)).trans
  exact mrt_mixed_scale_guard (by linarith : 0 ≤ Real.log u)
    (by linarith : 0 < Real.log Y) (by positivity) hsep hsize

theorem mrt_mixed_threshold_of_separation {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hY0 : 0 < Y) (hu0 : 0 < u) (hY : 1 ≤ Real.log Y)
    (hYu : Real.log Y ≤ Real.log u) (hτ : 0 ≤ τ)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * Real.log Y ≤ η * Real.log u) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder Y u + 1) * Y) *
        ((mrtAmplificationOrder Y u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder Y u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  exact mrt_mixed_threshold_amplification hη hη'
    ((Real.log_pos_iff hY0.le).mp (by linarith))
    ((Real.log_nonneg_iff hu0).mp (by linarith)) hτ j
    (mrt_amplification_cost_of_separation hη j hY0 hu0 hY hYu hsep hsize)

end TwoPointCorrelations

end OAI
end U50_26

section U50_27
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma major_arc_working_log_lower {H : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hH : 1 ≤ Real.log (H:ℝ))
    (hWH : W ≤ Real.log (H:ℝ)^5)
    (hcap : W^(1/5:ℝ)/4 ≤ Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ)) :
    W^(1/5:ℝ)/4 ≤ Real.log (majorArcWorkingLength H W:ℝ) := by
  have hW0 : 0 < W := by linarith
  have hroot : W^(1/5:ℝ) ≤ Real.log (H:ℝ) := by
    calc
      _ ≤ (Real.log (H:ℝ)^5)^(1/5:ℝ) := Real.rpow_le_rpow hW0.le hWH (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ Real.log (H:ℝ))]
        norm_num
  unfold majorArcWorkingLength mrtWorkingLength
  split_ifs
  · nlinarith [Real.rpow_nonneg hW0.le (1/5:ℝ)]
  · exact hcap

lemma major_arc_working_upper_log {H : ℕ} {W : ℝ} (hW : 2 ≤ W)
    (hpower : W^6 ≤ (majorArcWorkingLength H W:ℝ)) :
    2 ≤ (majorArcWorkingLength H W:ℝ)/W^3 ∧
    Real.log (majorArcWorkingLength H W:ℝ)/2 ≤
      Real.log ((majorArcWorkingLength H W:ℝ)/W^3) := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hthird : 2 ≤ W^3 := hW.trans (le_self_pow₀ hW1 (by decide))
  have hdiv : W^3 ≤ (majorArcWorkingLength H W:ℝ)/W^3 := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    simpa only [← pow_add] using hpower
  have hpos : (0:ℝ) < majorArcWorkingLength H W := (pow_pos hW0 6).trans_le hpower
  have hl := Real.log_le_log (pow_pos hW0 6) hpower
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  refine ⟨hthird.trans hdiv,?_⟩
  rw [Real.log_div hpos.ne' (pow_ne_zero 3 hW0.ne'),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

lemma major_arc_working_band_density (A : ℕ) {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : 1 ≤ Real.log (H:ℝ))
    (hWH : W ≤ Real.log (H:ℝ)^5)
    (hpower : W^6 ≤ (majorArcWorkingLength H W:ℝ))
    (hcap : W^(1/5:ℝ)/4 ≤ Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ)) :
    Real.log (W^A)/Real.log ((majorArcWorkingLength H W:ℝ)/W^3) ≤
      8*(A:ℝ)*majorArcWorkingError W := by
  have hW0 : 0 < W := by linarith
  have hl := major_arc_working_log_lower (by linarith : 1 ≤ W) hH hWH hcap
  have hQ := (major_arc_working_upper_log hW hpower).2
  have hlow : W^(1/5:ℝ)/8 ≤ Real.log ((majorArcWorkingLength H W:ℝ)/W^3) := by linarith
  have hlog : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
  rw [Real.log_pow]
  calc
    _ ≤ ((A:ℝ)*Real.log W)/(W^(1/5:ℝ)/8) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = 8*(A:ℝ)*(Real.log W*W^(-1/5:ℝ)) := by
      rw [show (-1/5:ℝ)=-(1/5:ℝ) by ring,Real.rpow_neg hW0.le]
      ring
    _ ≤ _ := by
      unfold majorArcWorkingError
      gcongr
      linarith

lemma major_arc_minor_working_rate {W h : ℝ} (hW : 1 ≤ W)
    (hh : 1 ≤ Real.log h) (hupper : Real.log h ≤ W^(1/5:ℝ)) :
    Real.log (Real.log h)*(Real.log h/W)^(1/4:ℝ) ≤ majorArcWorkingError W := by
  have hW0 : 0 < W := by linarith
  have hlog0 : 0 < Real.log h := by linarith
  have hlog := Real.log_le_log hlog0 hupper
  rw [Real.log_rpow hW0] at hlog
  have hp : (Real.log h/W)^(1/4:ℝ) ≤ W^(-1/5:ℝ) := by
    calc
      _ ≤ (W^(1/5:ℝ)/W)^(1/4:ℝ) := Real.rpow_le_rpow
        (div_nonneg hlog0.le hW0.le) (div_le_div_of_nonneg_right hupper hW0.le) (by norm_num)
      _ = _ := by
        rw [div_eq_mul_inv,← Real.rpow_neg_one W,← Real.rpow_add hW0,← Real.rpow_mul hW0.le]
        norm_num
  unfold majorArcWorkingError
  apply mul_le_mul _ hp (Real.rpow_nonneg (div_nonneg hlog0.le hW0.le) _) (by linarith [Real.log_nonneg hW])
  nlinarith [Real.log_nonneg hW]

lemma major_arc_working_band_budget (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 10 ≤ Real.log W) (hW0 : 0 < W)
    (hQ : 1 < Q) (hQH : Q ≤ majorArcWorkingLength H W) :
    8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 100 : ℝ) * Real.log (W ^ A) := by
  have hh : (1 : ℝ) < majorArcWorkingLength H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (major_arc_working_length_loglog hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (show 0 ≤ Real.log W by linarith)
  rw [Real.log_pow]
  nlinarith

lemma major_arc_working_band_resolution (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 1 ≤ W) (hQ : 1 < Q)
    (hQH : Q ≤ majorArcWorkingLength H W) :
    W ^ (100 : ℕ) ≤ mrtBaseResolution (W ^ A) Q (1 / 100) := by
  have hW0 : 0 < W := by linarith
  have hh : (1 : ℝ) < majorArcWorkingLength H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (major_arc_working_length_loglog hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (Real.log_nonneg hW)
  rw [show W ^ (100 : ℕ) = Real.exp ((100 : ℝ) * Real.log W) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hW0]
    congr 1
    ring, mrtBaseResolution, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_nonneg hW]

end TwoPointCorrelations

end OAI
end U50_27

section U50_28
namespace OAI

namespace TwoPointCorrelations

lemma halasz_log_amplitude2_bound (u v m c x a lam W : ℝ)
    (ha : 0 < a) (hax : a ≤ x) (hlam : 0 < lam)
    (hs : lam ≤ |halaszLogSlope u v x|) (hw : |m*x+c| ≤ W) :
    |halaszLogAmplitude2 u v m c x| ≤
      |m|/lam^2 + W*|u|/(a^2*lam^3) := by
  have hx : 0 ≤ x := (ha.trans_le hax).le
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  unfold halaszLogAmplitude2
  calc
    _ ≤ |m/(halaszLogSlope u v x)^2| +
        |(m*x+c)*u/(x^2*(halaszLogSlope u v x)^3)| := abs_add_le _ _
    _ = |m|/|halaszLogSlope u v x|^2 +
        |m*x+c| *|u|/(x^2*|halaszLogSlope u v x|^3) := by
      simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg hx]
    _ ≤ _ := by
      gcongr

lemma halasz_log_amplitude2_deriv_bound (u v m c x a lam W : ℝ)
    (ha : 0 < a) (hax : a ≤ x) (hlam : 0 < lam)
    (hs : lam ≤ |halaszLogSlope u v x|) (hw : |m*x+c| ≤ W) :
    |halaszLogAmplitude2Deriv u v m c x| ≤
      3*|m| *|u|/(a^2*lam^3) + 2*W*|u|/(a^3*lam^3) +
        3*W*u^2/(a^4*lam^4) := by
  have hx : 0 ≤ x := (ha.trans_le hax).le
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  unfold halaszLogAmplitude2Deriv
  calc
    _ ≤ |3*m*u/(x^2*(halaszLogSlope u v x)^3)| +
        |2*(m*x+c)*u/(x^3*(halaszLogSlope u v x)^3)| +
        |3*(m*x+c)*u^2/(x^4*(halaszLogSlope u v x)^4)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = 3*|m| *|u|/(x^2*|halaszLogSlope u v x|^3) +
        2*|m*x+c| *|u|/(x^3*|halaszLogSlope u v x|^3) +
        3*|m*x+c| *u^2/(x^4*|halaszLogSlope u v x|^4) := by
      simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg hx,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), sq_abs]
    _ ≤ _ := by
      gcongr

open MeasureTheory

lemma halasz_log_remainder_integral (u v m c A a b lam W : ℝ)
    (hA : 0 < A) (hAa : A ≤ a) (hab : a ≤ b) (hlam : 0 < lam)
    (hs : ∀ x ∈ Set.Icc a b, lam ≤ |halaszLogSlope u v x|)
    (hw : ∀ x ∈ Set.Icc a b, |m*x+c| ≤ W) :
    ‖∫ x in a..b, (halaszLogAmplitude2Deriv u v m c x:ℂ)*halaszLogPhase u v x‖ ≤
      (3*|m| *|u|/(A^2*lam^3) + 2*W*|u|/(A^3*lam^3) +
        3*W*u^2/(A^4*lam^4))*(b-a) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b)
    (C := 3*|m| *|u|/(A^2*lam^3) + 2*W*|u|/(A^3*lam^3) + 3*W*u^2/(A^4*lam^4))
    (f := fun x => (halaszLogAmplitude2Deriv u v m c x:ℂ)*halaszLogPhase u v x) (by
      intro x hx
      have hx' : x ∈ Set.Icc a b := by
        rw [Set.uIoc_of_le hab] at hx
        exact ⟨hx.1.le, hx.2⟩
      rw [norm_mul, halasz_log_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact halasz_log_amplitude2_deriv_bound u v m c x A lam W hA
        (hAa.trans hx'.1) hlam (hs x hx') (hw x hx'))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh

end TwoPointCorrelations

end OAI
end U50_28
