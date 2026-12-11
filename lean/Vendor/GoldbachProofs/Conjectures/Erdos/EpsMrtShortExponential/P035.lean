import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Erdos.EpsMrtShortExponential.P006
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P020
import Conjectures.Erdos.EpsMrtShortExponential.P026
import Conjectures.Erdos.EpsMrtShortExponential.P030
import Conjectures.Erdos.EpsMrtShortExponential.P031
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P034

section U35_0
namespace OAI

namespace TwoPointCorrelations

open Complex Finset

theorem halasz_log_shift_bound (k H M : ℕ) (hM : 1≤M) (t : ℝ)
    {x A : ℝ} (hx : 0<x) (hMx : (M:ℝ)^2≤x/2)
    (hpoly : ∀ n∈range H,
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t (x+n))
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2≤A) :
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))‖≤
      (H:ℝ)*(A+2*|t| *((M:ℝ)^2/x)^(k+1))+2*(M:ℝ)^2 := by
  let f : ℕ → ℂ := fun n => Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))
  let T := 2*|t| *((M:ℝ)^2/x)^(k+1)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hM2 : 0<(M:ℝ)^2 := sq_pos_of_pos hM0
  have hf : ∀ n,‖f n‖≤1 := by
    intro n
    dsimp only [f]
    rw [Complex.norm_exp_I_mul_ofReal]
  have hB : ∀ n∈range H,‖∑ a : Fin M,∑ b : Fin M,
      f (n+(a.val+1)*(b.val+1))‖≤(M:ℝ)^2*(A+T) := by
    intro n hn
    have hxn : 0<x+n := by positivity
    have hlocal := halasz_log_bilinear_taylor k M M t hxn
      (by push_cast; nlinarith [show (0:ℝ)≤n by positivity])
    have hp := (div_le_iff₀ hM2).mp (hpoly n hn)
    have hquot : (M:ℝ)^2/(x+n)≤(M:ℝ)^2/x :=
      div_le_div_of_nonneg_left (sq_nonneg _) hx (by linarith [show (0:ℝ)≤n from Nat.cast_nonneg n])
    have herror := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)^2/(x+n)) hquot (k+1))
      (by positivity : 0≤2*|t|)
    have heq : (∑ a : Fin M,∑ b : Fin M,f (n+(a.val+1)*(b.val+1)))=
        ∑ b : Fin M,∑ a : Fin M,Complex.exp
          (Complex.I*((t*Real.log ((x+n)+(a.val+1)*(b.val+1)):ℝ):ℂ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      dsimp only [f]
      congr 3
      push_cast
      ring_nf
    rw [heq]
    apply hlocal.trans
    push_cast at hp hlocal ⊢
    simp only [← pow_two] at hp hlocal ⊢
    have hE := mul_le_mul_of_nonneg_left herror (sq_nonneg (M:ℝ))
    dsimp only [T] at *
    nlinarith
  have hh := halasz_double_shift_averaging f hf H M M ((M:ℝ)^2*(A+T)) hB
  dsimp only [f] at hh
  apply (mul_le_mul_iff_right₀ hM2).mp
  convert hh using 1
  · push_cast
    ring
  · dsimp only [T]
    push_cast
    ring

end TwoPointCorrelations

end OAI
end U35_0

section U35_1
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Finset Set
open scoped Classical

lemma mrt_finite_window_eq_short_sum (b : ℕ → ℂ) {N H : ℕ}
    (hHN : H ≤ N) {x : ℝ} (hx : x ∈ Icc (N:ℝ) (2*N)) (α : ℝ) :
    mrtIntervalSum (Finset.Ioc N (4*N)) (fun n => b n * additiveCharacter α n)
      x H = shortExponentialSum b H α x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N).trans hx.1
  have hxH : 0 ≤ x+(H:ℝ) := add_nonneg hx0 (Nat.cast_nonneg H)
  have hfilter : (Finset.Ioc N (4*N)).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ x+H) =
      Finset.Icc (Nat.floor x+1) (Nat.floor (x+(H:ℝ))) := by
    ext n
    simp only [mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hnlo, hnhi⟩
      exact ⟨Nat.succ_le_iff.mpr ((Nat.floor_lt hx0).mpr hnlo),
        (Nat.le_floor_iff hxH).mpr hnhi⟩
    · rintro ⟨hnlo, hnhi⟩
      have hnrlo : x < (n:ℝ) := (Nat.floor_lt hx0).mp (by omega)
      have hnrhi : (n:ℝ) ≤ x+H := (Nat.le_floor_iff hxH).mp hnhi
      have hNr : (N:ℝ) < n := hx.1.trans_lt hnrlo
      have hHNr : (H:ℝ) ≤ N := by exact_mod_cast hHN
      have hn4 : (n:ℝ) ≤ (4*N:ℕ) := by push_cast; nlinarith [hx.2]
      exact ⟨⟨by exact_mod_cast hNr, by exact_mod_cast hn4⟩, hnrlo, hnrhi⟩
  unfold mrtIntervalSum
  rw [← sum_filter, hfilter]
  rfl

theorem mrt_literal_short_energy (b : ℕ → ℂ) {N H : ℕ} (hH : 0 < H) (hHN : H ≤ N) :
    (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum b H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (69984/(2*Real.pi)) *
        ∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t *
          ‖mrtExponentialPolynomial (Finset.Ioc N (4*N)) (fun n => b n/(n:ℂ))
            (fun n => -Real.log (n:ℝ)) t‖^2 := by
  have hN : 0 < N := lt_of_lt_of_le hH hHN
  have hn : ∀ n ∈ Finset.Ioc N (4*N), 0 < n :=
    fun n hn => lt_trans hN (Finset.mem_Ioc.mp hn).1
  have he (x : ℝ) (hx : x ∈ Icc (N:ℝ) (2*N)) :
      mrtIntervalSum (Finset.Ioc N (4*N)) b x H = shortExponentialSum b H 0 x := by
    simpa only [additiveCharacter, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, mul_one] using mrt_finite_window_eq_short_sum b hHN hx 0
  have hh := mrt_normalized_short_energy (Finset.Ioc N (4*N)) hn b (N := (N:ℝ)) (h := (H:ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast hH) (by exact_mod_cast hHN)
  have hleft : (∫ x in (N:ℝ)..(2*N), ‖mrtIntervalSum (Finset.Ioc N (4*N)) b x H‖^2) =
      ∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum b H 0 x‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)] : (N:ℝ) ≤ 2*N)] at hx
    change ‖mrtIntervalSum (Finset.Ioc N (4*N)) b x H‖^2 =
      ‖shortExponentialSum b H 0 x‖^2
    rw [he x hx]
  rw [hleft] at hh
  simpa only [mrt_log_dirichlet_polynomial _ hn] using hh

lemma mrt_log_dirichlet_two_dyadic (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    mrtLogDirichlet (Finset.Ioc N (4*N)) b t =
      mrtDyadicPolynomial b N t + mrtDyadicPolynomial b (2*N) t := by
  have hn : ∀ n ∈ Finset.Ioc N (4*N), 0 < n :=
    fun n hn => lt_trans hN (Finset.mem_Ioc.mp hn).1
  rw [mrt_log_dirichlet_polynomial _ hn]
  have hs : Finset.Ioc N (4*N) = Finset.Ioc N (2*N) ∪ Finset.Ioc (2*N) (4*N) :=
    (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  have hd : Disjoint (Finset.Ioc N (2*N)) (Finset.Ioc (2*N) (4*N)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have := (Finset.mem_Ioc.mp hn).2
    have := (Finset.mem_Ioc.mp hn').1
    omega
  simp only [mrtDyadicPolynomial, mrtExponentialPolynomial]
  rw [show 2*(2*N) = 4*N by omega, hs, sum_union hd]

theorem mrt_literal_short_energy_dyadic (b : ℕ → ℂ) {N H : ℕ}
    (hH : 0 < H) (hHN : H ≤ N) :
    (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum b H 0 x‖^2) /
        ((N:ℝ)*(H:ℝ)^2) ≤
      (139968/(2*Real.pi)) *
        ((∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t * ‖mrtDyadicPolynomial b N t‖^2) +
          ∫ t : ℝ, mrtShortKernel ((N:ℝ)/H) t * ‖mrtDyadicPolynomial b (2*N) t‖^2) := by
  have hN : 0 < N := lt_of_lt_of_le hH hHN
  have hn (n k : ℕ) (hk : 0 < k) (hn : n ∈ Finset.Ioc k (2*k)) : 0 < n :=
    lt_trans hk (Finset.mem_Ioc.mp hn).1
  have hid (k : ℕ) (hk : 0 < k) :
      Integrable (fun t => mrtShortKernel ((N:ℝ)/H) t * ‖mrtDyadicPolynomial b k t‖^2) := by
    have hi := mrt_short_kernel_integrable (Finset.Ioc k (2*k)) b ((N:ℝ)/H)
    simpa only [mrt_log_dirichlet_polynomial _ (fun n hn' => hn n k hk hn'),
      mrtDyadicPolynomial] using hi
  have hi := integral_mono (mrt_short_kernel_integrable (Finset.Ioc N (4*N)) b ((N:ℝ)/H))
    (((hid N hN).const_mul 2).add ((hid (2*N) (by omega)).const_mul 2)) (fun t => by
      change mrtShortKernel ((N:ℝ)/H) t * ‖mrtLogDirichlet (Finset.Ioc N (4*N)) b t‖^2 ≤
        2*(mrtShortKernel ((N:ℝ)/H) t * ‖mrtDyadicPolynomial b N t‖^2) +
          2*(mrtShortKernel ((N:ℝ)/H) t * ‖mrtDyadicPolynomial b (2*N) t‖^2)
      rw [mrt_log_dirichlet_two_dyadic b hN]
      have he := norm_add_le (mrtDyadicPolynomial b N t) (mrtDyadicPolynomial b (2*N) t)
      have hp := pow_le_pow_left₀ (norm_nonneg _) he 2
      have hsq : ‖mrtDyadicPolynomial b N t + mrtDyadicPolynomial b (2*N) t‖^2 ≤
          2*‖mrtDyadicPolynomial b N t‖^2 + 2*‖mrtDyadicPolynomial b (2*N) t‖^2 := by
        nlinarith [sq_nonneg (‖mrtDyadicPolynomial b N t‖-‖mrtDyadicPolynomial b (2*N) t‖)]
      have hk0 : 0 ≤ mrtShortKernel ((N:ℝ)/H) t := le_min (by norm_num) (by positivity)
      simpa only [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hsq hk0)
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hid N hN).const_mul 2) ((hid (2*N) (by omega)).const_mul 2),
    integral_const_mul, integral_const_mul] at hi
  have hb := mrt_normalized_short_energy (Finset.Ioc N (4*N))
    (fun n hn' => lt_trans hN (Finset.mem_Ioc.mp hn').1) b
    (N := (N:ℝ)) (h := (H:ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast hH) (by exact_mod_cast hHN)
  have hl : (∫ x in (N:ℝ)..(2*N), ‖mrtIntervalSum (Finset.Ioc N (4*N)) b x H‖^2) =
      ∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum b H 0 x‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)] : (N:ℝ) ≤ 2*N)] at hx
    have he := mrt_finite_window_eq_short_sum b hHN hx 0
    simpa only [additiveCharacter, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, mul_one] using congrArg (fun z : ℂ => ‖z‖^2) he
  rw [hl] at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)

end TwoPointCorrelations

end OAI
end U35_1

section U35_2
namespace OAI

namespace TwoPointCorrelations

open MeasureTheory Set Filter

lemma mrt_symmetric_prefix (F : ℝ → ℝ) (hF : Continuous F) (x : ℝ) :
    (∫ t in (0:ℝ)..x, F t + F (-t)) = ∫ t in -x..x, F t := by
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
    (show IntervalIntegrable (fun t => F (-t)) volume 0 x from
      (hF.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg]
  simp only [neg_zero]
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)

theorem mrt_frequency_tail_finite (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {N R U A : ℝ} (hN : 0 < N) (hNR : N ≤ R)
    (hRU : R ≤ U) (hA : 0 ≤ A)
    (hmean : ∀ t, N ≤ t → t ≤ U → (∫ v in -t..t, F v) ≤ A * (t/N+1)) :
    (∫ t in R..U, (F t+F (-t))/t^2) ≤ 4*A/(N*R) := by
  let B : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, F t+F (-t)
  have hfc : Continuous (fun t => F t+F (-t)) := hF.add (hF.comp continuous_neg)
  have hB : Continuous B :=
    (intervalIntegral.differentiable_integral_of_continuous hfc).continuous
  have hB' (x : ℝ) : HasDerivAt B (F x+F (-x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hR : 0 < R := lt_of_lt_of_le hN hNR
  have hU : 0 < U := lt_of_lt_of_le hR hRU
  have hx0 (x : ℝ) (hx : x ∈ uIcc R U) : 0 < x := by
    rw [uIcc_of_le hRU] at hx
    exact lt_of_lt_of_le hR hx.1
  have hui : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc R U) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hx0 x hx).ne')
  have hu' : ContinuousOn (fun x : ℝ => -2/x^3) (uIcc R U) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => pow_ne_zero 3 (hx0 x hx).ne')
  have huid (x : ℝ) (hx : x ∈ Ioo (min R U) (max R U)) :
      HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-2/x^3) x := by
    have hxp : 0 < x := lt_of_lt_of_le hR (by
      simpa only [min_eq_left hRU] using hx.1.le)
    have hd := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hxp.ne')
    change HasDerivAt (fun y : ℝ => (y^2)⁻¹) (-(2*x^(2-1)*1)/(x^2)^2) x at hd
    convert hd using 1
    field_simp
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hui hB.continuousOn huid (fun x _ => hB' x)
    hu'.intervalIntegrable (hfc.intervalIntegrable R U)
  have hBp (x : ℝ) (hx : N ≤ x) (hxU : x ≤ U) : B x ≤ 2*A*x/N := by
    have hbound := hmean x hx hxU
    rw [← mrt_symmetric_prefix F hF x] at hbound
    change B x ≤ A*(x/N+1) at hbound
    have hn : 1 ≤ x/N := (le_div_iff₀ hN).mpr (by simpa using hx)
    have := mul_nonneg hA (sub_nonneg.mpr hn)
    have he : 2*A*x/N = 2*A*(x/N) := by ring
    rw [he]
    nlinarith
  have hBn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ B x :=
    intervalIntegral.integral_nonneg hx (fun t _ => add_nonneg (hFn t) (hFn (-t)))
  have hratio : (∫ t in R..U, 2*B t/t^3) ≤
      (4*A/N) * (R⁻¹-U⁻¹) := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hRU
      ((hB.continuousOn.const_mul 2).div (continuous_id.pow 3).continuousOn
        (fun x hx => pow_ne_zero 3 (hx0 x hx).ne')).intervalIntegrable
      ((hui.const_mul (4*A/N)).intervalIntegrable) (fun t ht => by
        have htp : 0 < t := lt_of_lt_of_le hR ht.1
        have hBt := hBp t (hNR.trans ht.1) ht.2
        calc
          _ ≤ 2*(2*A*t/N)/t^3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBt (by norm_num))
              (pow_nonneg htp.le 3)
          _ = _ := by field_simp; ring)
    rw [intervalIntegral.integral_const_mul] at hle
    have hint : (∫ t in R..U, (t^2)⁻¹) = R⁻¹-U⁻¹ := by
      have hh := integral_zpow (a := R) (b := U) (n := (-2:ℤ))
        (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hR hU⟩)
      norm_num at hh
      simpa only [div_neg, div_one, neg_sub] using hh
    rwa [hint] at hle
  have he : (∫ t in R..U, (F t+F (-t))/t^2) =
      B U/U^2-B R/R^2 + ∫ t in R..U, 2*B t/t^3 := by
    convert hparts using 1
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [div_eq_mul_inv]
      ring
    · have hi : (∫ t in R..U, -2/t^3*B t) = -(∫ t in R..U, 2*B t/t^3) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t _
        ring
      rw [hi]
      simp only [div_eq_mul_inv]
      ring
  rw [he]
  have htop : B U/U^2 ≤ 2*A/(N*U) := by
    apply (div_le_div_of_nonneg_right (hBp U (hNR.trans hRU) le_rfl) (sq_nonneg U)).trans_eq
    field_simp
  have hbot : 0 ≤ B R/R^2 := div_nonneg (hBn R hR.le) (sq_nonneg R)
  calc
    _ ≤ 2*A/(N*U) + (4*A/N)*(R⁻¹-U⁻¹) := by linarith
    _ = 4*A/(N*R)-2*A/(N*U) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem mrt_frequency_tail_infinite (F : ℝ → ℝ) (hF : Continuous F)
    (hFn : ∀ t, 0 ≤ F t) {N R A : ℝ} (hN : 0 < N) (hNR : N ≤ R)
    (hA : 0 ≤ A)
    (hmean : ∀ t, N ≤ t → (∫ v in -t..t, F v) ≤ A*(t/N+1))
    (htail : IntegrableOn (fun t => (F t+F (-t))/t^2) (Ioi R)) :
    (∫ t in Ioi R, (F t+F (-t))/t^2) ≤ 4*A/(N*R) := by
  apply le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi R htail (tendsto_id :
      Filter.Tendsto (fun U : ℝ => U) Filter.atTop Filter.atTop))
  filter_upwards [Filter.eventually_ge_atTop R] with U hRU
  exact mrt_frequency_tail_finite F hF hFn hN hNR hRU hA
    (fun t ht _ => hmean t ht)

end TwoPointCorrelations

end OAI
end U35_2

section U35_3
namespace OAI

namespace J970

section

open scoped ComplexConjugate
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry

noncomputable def conjugateEquiv : MV ℂ ≃+* MV ℂ :=
  MvPolynomial.mapEquiv (Fin 2) Complex.conjAe.toRingEquiv

noncomputable def conjugate (F : MV ℂ) : MV ℂ := MvPolynomial.map (starRingEnd ℂ) F

theorem coeff_conjugate (F : MV ℂ) (m : Fin 2 →₀ ℕ) :
    (conjugate F).coeff m = conj (F.coeff m) := MvPolynomial.coeff_map _ _ _

theorem conjugate_conjugate (F : MV ℂ) : conjugate (conjugate F) = F := by
  ext m
  rw [coeff_conjugate,coeff_conjugate]
  exact star_star _

theorem conjugate_irreducible {F : MV ℂ} (hF : Irreducible F) : Irreducible (conjugate F) :=
  (MulEquiv.irreducible_iff conjugateEquiv.toMulEquiv).mpr hF

theorem conjugate_totalDegree (F : MV ℂ) : (conjugate F).totalDegree = F.totalDegree := by
  unfold conjugate MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective F Complex.conjAe.injective]

theorem eval_conjugate_real (F : MV ℂ) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ),(y : ℂ)] (conjugate F) =
      conj (MvPolynomial.eval ![(x : ℂ),(y : ℂ)] F) := by
  have he : (starRingEnd ℂ) ∘ (![(x : ℂ),(y : ℂ)] : Fin 2 → ℂ) = ![(x : ℂ),(y : ℂ)] := by
    funext i
    fin_cases i <;> simp
  have h := MvPolynomial.map_eval (starRingEnd ℂ) ![(x : ℂ),(y : ℂ)] F
  rw [he] at h
  exact h.symm

end ErdosComplexCurveFactors

end

section

open Set
namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosLocalFiberGraphs ErdosMarkedStrips

theorem exists_algebraic_marks (Q : MV ℝ) (hQ : Irreducible (complexify Q))
    (hdeg : 1 < Q.totalDegree) (S : ℝ) :
    ∃ E : Finset ℝ, 0 ∈ E ∧ S ∈ E ∧ E.card ≤ 14*Q.totalDegree^2 ∧
      (∀ t ∈ E, verticalPolynomial Q t ≠ 0) ∧ RegularOff Q S E := by
  classical
  obtain ⟨B,hB,hbad⟩ := exists_bad_abscissae Q hQ hdeg
  obtain ⟨hf0,hc0⟩ := boundary_abscissae_bound Q hQ hdeg 0
  obtain ⟨hfS,hcS⟩ := boundary_abscissae_bound Q hQ hdeg S
  let E := B ∪ hf0.toFinset ∪ hfS.toFinset ∪ {0,S}
  have hBE : B ⊆ E := fun x hx => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have h0E : hf0.toFinset ⊆ E := fun x hx => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hSE : hfS.toFinset ⊆ E := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hsize : E.card ≤ B.card+hf0.toFinset.card+hfS.toFinset.card+2 := by
    calc
      _ ≤ (B ∪ hf0.toFinset ∪ hfS.toFinset).card+({0,S} : Finset ℝ).card := Finset.card_union_le _ _
      _ ≤ ((B ∪ hf0.toFinset).card+hfS.toFinset.card)+2 :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_le_two)
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h0card : hf0.toFinset.card ≤ 2*Q.totalDegree := by rwa [← ncard_eq_toFinset_card _ hf0]
  have hScard : hfS.toFinset.card ≤ 2*Q.totalDegree := by rwa [← ncard_eq_toFinset_card _ hfS]
  refine ⟨E,?_,?_,?_,(fun t _ => real_vertical_nonzero Q hQ hdeg t),?_⟩
  · exact Finset.mem_union_right _ (by simp)
  · exact Finset.mem_union_right _ (by simp)
  · have hn : 10*Q.totalDegree^2+4*Q.totalDegree+2 ≤ 14*Q.totalDegree^2 := by nlinarith
    omega
  · intro t ht
    have hnotB : t ∉ B := fun h => ht (hBE h)
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun hz => ht (h0E (hf0.mem_toFinset.mpr hz))
    · exact fun hz => ht (hSE (hfS.mem_toFinset.mpr hz))
    · exact fun y _ hy => hbad t hnotB y hy

end ErdosAlgebraicCurve

end

section

namespace ErdosAlgebraicCurve
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosMarkedStrips

theorem absolutely_irreducible_curve_lattice_bound (Q : MV ℝ)
    (hQ : Irreducible (complexify Q)) (hdeg : 1 < Q.totalDegree)
    (S : ℝ) (hS : 0 ≤ S) :
    ((polynomialSquarePoints Q S).card : ℝ) ≤
      182*(Q.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
  obtain ⟨E,h0,hSE,hcard,hfiber,hregular⟩ := exists_algebraic_marks Q hQ hdeg S
  have h := marked_square_cubic_bound Q S E 14 hS h0 hSE hfiber hregular hcard
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end ErdosAlgebraicCurve

end

section

open Set
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry ErdosImplicitCurvature ErdosDivisibleInflection ErdosMarkedStrips ErdosConvexGraph
open scoped Classical

noncomputable def complexSquarePoints (F : MV ℂ) (S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter
    (fun p => MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0)

theorem mem_complexSquarePoints (F : MV ℂ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ complexSquarePoints F S ↔ InSquare S p ∧
      MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 := by
  simp only [complexSquarePoints,InSquare,Finset.mem_filter,Finset.product_eq_sprod,
    Finset.mem_product,Finset.mem_Icc,Int.le_floor,Int.cast_nonneg_iff]

theorem scalar_totalDegree (a : ℂ) (ha : a ≠ 0) (F : MV ℂ) :
    (MvPolynomial.C a * F).totalDegree = F.totalDegree := by
  have hs : (MvPolynomial.C a * F).support = F.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul,mul_ne_zero_iff]
    exact ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
  unfold MvPolynomial.totalDegree
  rw [hs]

theorem complexSquare_scalar (a : ℂ) (ha : a ≠ 0) (F : MV ℂ) (S : ℝ) :
    complexSquarePoints (MvPolynomial.C a * F) S = complexSquarePoints F S := by
  ext p
  simp only [mem_complexSquarePoints,map_mul,MvPolynomial.eval_C,mul_eq_zero,ha,false_or]

theorem eval_complexify_int (R : MV ℝ) (p : ℤ × ℤ) :
    MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] (complexify R) = (peval R p.1 p.2 : ℂ) := by
  simpa only [Complex.ofReal_intCast,peval_eq_eval_pair] using complexify_eval R p.1 p.2

theorem complexSquare_complexify (R : MV ℝ) (S : ℝ) :
    complexSquarePoints (complexify R) S = polynomialSquarePoints R S := by
  ext p
  simp only [mem_complexSquarePoints,mem_polynomialSquarePoints,eval_complexify_int,Complex.ofReal_eq_zero]

theorem scalar_irreducible_iff (a : ℂ) (ha : a ≠ 0) (F : MV ℂ) :
    Irreducible (MvPolynomial.C a * F) ↔ Irreducible F :=
  irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

def complexIntPoint (p : ℤ × ℤ) : ℂ × ℂ := ((p.1 : ℂ),(p.2 : ℂ))

theorem complexIntPoint_injective : Function.Injective complexIntPoint := by
  intro p q hpq
  have h1 : (p.1 : ℂ) = (q.1 : ℂ) := congrArg Prod.fst hpq
  have h2 : (p.2 : ℂ) = (q.2 : ℂ) := congrArg Prod.snd hpq
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

end ErdosComplexCurveFactors

end

end J970

end OAI
end U35_3

section U35_4
namespace OAI

namespace TwoPointCorrelations

open Complex ArithmeticFunction
open scoped BigOperators Classical  ArithmeticFunction.Moebius

noncomputable def modFiveInverseConstant : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖

lemma modFiveInverseConstant_pos : 0 < modFiveInverseConstant := by
  unfold modFiveInverseConstant
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith

lemma modFive_twisted_moebius_norm (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma modFive_inverse_series_norm_le (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s‖ ≤
      modFiveInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (modFive_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ modFiveInverseConstant := by unfold modFiveInverseConstant; linarith

theorem modFive_LFunction_inv_norm (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ modFiveInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod 5)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact modFive_inverse_series_norm_le χ hs

noncomputable def modFiveNormalizedLFunction (χ : DirichletCharacter ℂ 5) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))

lemma modFiveNormalizedLFunction_zero (χ : DirichletCharacter ℂ 5) (t : ℝ) :
    modFiveNormalizedLFunction χ t 0 = 1 := by
  simp only [modFiveNormalizedLFunction, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))

lemma modFiveNormalizedLFunction_differentiable (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (modFiveNormalizedLFunction χ t) := by
  unfold modFiveNormalizedLFunction
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _

lemma modFiveNormalizedLFunction_norm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖modFiveNormalizedLFunction χ t z‖ ≤
      8 * modFiveInverseConstant * (|t| + 4) := by
  let s : ℂ := (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
  have hr : -(1 : ℝ) ≤ z.re := by
    have h := (abs_re_le_norm z).trans hz
    exact (abs_le.mp h).1
  have hs : (1 / 2 : ℝ) ≤ s.re := by
    norm_num [s, Complex.mul_re]
    linarith
  have hsbound : ‖s‖ ≤ |t| + 4 := by
    calc
      ‖s‖ ≤ ‖(2 : ℂ) + Complex.I * (t : ℂ)‖ + ‖(3 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖) + ‖(3 / 2 : ℂ) * z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 2 + |t| + (3 / 2 : ℝ) * ‖z‖ := by
        norm_num [norm_mul]
      _ ≤ |t| + 4 := by linarith
  have hn := modFive_LFunction_norm_halfPlane χ hχ hs
  have hi := modFive_LFunction_inv_norm χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold modFiveNormalizedLFunction
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul hn hi (norm_nonneg _) (by positivity)).trans (by
    nlinarith [modFiveInverseConstant_pos])

end TwoPointCorrelations

end OAI
end U35_4

section U35_5
namespace OAI

namespace TwoPointCorrelations

open Complex ArithmeticFunction
open scoped BigOperators Classical 

lemma modFive_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith

lemma modFive_phase_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

lemma modFive_twisted_phase_norm (χ : DirichletCharacter ℂ 5)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, modFive_phase_norm n hn t, mul_one]
  exact χ.norm_le_one _

lemma modFive_real_mangoldt_term (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]

lemma modFive_twisted_mangoldt_term (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (modFiveMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [modFiveMangoldtTwist, Complex.ofReal_mul]
  ring

lemma modFive_double_phase (χ : DirichletCharacter ℂ 5) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]

lemma modFive_mangoldt_term_positivity (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (modFiveMangoldtTwist χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (modFiveMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [modFive_real_mangoldt_term σ n hn,
    modFive_twisted_mangoldt_term χ σ t n hn,
    modFive_twisted_mangoldt_term (χ ^ 2) σ (2 * t) n hn,
    modFive_double_phase]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := modFive_three_four_one_nonneg (modFive_twisted_phase_norm χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]

theorem modFive_mangoldt_series_positivity (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (modFiveMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (modFiveMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (modFive_mangoldt_term_positivity χ σ t)

lemma modFive_twisted_series_logderiv (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (modFiveMangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

theorem modFive_logderiv_positivity (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := modFive_mangoldt_series_positivity χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    modFive_twisted_series_logderiv χ (by simpa using hσ),
    modFive_twisted_series_logderiv (χ ^ 2) (by simpa using hσ)] at h
  exact h

end TwoPointCorrelations

end OAI
end U35_5

section U35_6
namespace OAI

namespace TwoPointCorrelations

open Complex MeasureTheory Erdos970
open scoped BigOperators

lemma mrt_riesz_term_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * mrtRieszKernel x s =
      a n * mrtRieszKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold mrtRieszKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring

lemma mrt_riesz_term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [mrt_riesz_term_kernel a hn hx]
    exact (mrt_riesz_kernel_integrable (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)

lemma mrt_riesz_term_norm (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  exact congrArg (· * _) (by simp [LSeries.norm_term_eq])

theorem mrt_riesz_series_interchange (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    VerticalIntegral' (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑' n : ℕ, VerticalIntegral'
        (fun s => LSeries.term a s n * mrtRieszKernel x s) σ := by
  have hi := mrt_riesz_kernel_integrable hx hσ
  have hterms := fun n => mrt_riesz_term_integrable a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [mrt_riesz_term_norm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm

lemma mrt_riesz_term_value (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    VerticalIntegral' (fun s => LSeries.term a s n * mrtRieszKernel x s) σ =
      a n * mrtRieszSquare ((n : ℝ) / x) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * mrtRieszKernel x s) =
      fun s => a n * mrtRieszKernel (x / (n : ℝ)) s := by
    funext s
    exact mrt_riesz_term_kernel a hn hx s
  rw [hk]
  have hconst : VerticalIntegral' (fun s => a n * mrtRieszKernel (x / (n : ℝ)) s) σ =
      a n * VerticalIntegral' (mrtRieszKernel (x / (n : ℝ))) σ := by
    simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst, mrt_riesz_inversion (div_pos hx hn') hσ]
  congr 2
  field_simp

theorem mrt_riesz_finite_sum (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    VerticalIntegral' (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * mrtRieszSquare ((n : ℝ) / x) := by
  rw [mrt_riesz_series_interchange a hx hσ ha]
  have hz : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      VerticalIntegral' (fun s => LSeries.term a s n * mrtRieszKernel x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [VerticalIntegral', VerticalIntegral]
    · rw [mrt_riesz_term_value a hn0 hx hσ]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (Finset.mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hlarge
      have hquot : 1 ≤ (n : ℝ) / x := (le_div_iff₀ hx).mpr (by linarith)
      simp [mrtRieszSquare, max_eq_right (by linarith : 1 - (n : ℝ) / x ≤ 0)]
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro n hn
  exact mrt_riesz_term_value a (by have hh := (Finset.mem_Icc.mp hn).1; omega) hx hσ

end TwoPointCorrelations

end OAI
end U35_6

section U35_7
namespace OAI

namespace TwoPointCorrelations

lemma halasz_collision_algebra {k : ℕ} (hk : 0<k) {A B I C R : ℝ}
    (hA : 0<A) (hB : 0<B) (hC : 0≤C) (hR : C^2<R)
    (hdiag : R^k*B≤A) (hmoment : I^(2*k)≤A^(2*k-1)*B) : C*I<A := by
  by_contra hn
  have hAI : A≤C*I := le_of_not_gt hn
  have hpow := pow_le_pow_left₀ hA.le hAI (2*k)
  rw [mul_pow] at hpow
  have ha : A^(2*k) ≤ C^(2*k)*A^(2*k-1)*B := by
    calc
      A^(2*k) ≤ C^(2*k)*I^(2*k) := hpow
      _ ≤ C^(2*k)*(A^(2*k-1)*B) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hC _)
      _ = _ := by ring
  have hb := halasz_collision_power_absorb (by omega : 1≤2*k) hA ha
  have hRpow : C^(2*k)<R^k := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hR (sq_nonneg C) (by omega)
  have hstrict : C^(2*k)*B<R^k*B := mul_lt_mul_of_pos_right hRpow hB
  linarith

theorem halasz_collision_moment_small {s k N : ℕ} (hs : 0<s) (hk : 2≤k)
    {C : ℝ} (hC : 0≤C) (hN : C^2<N) :
    C*halaszCollisionMoment s k N < (halaszVinogradovCount (s+k) k N:ℝ) := by
  have hN0 : 0<N := by exact_mod_cast lt_of_le_of_lt (sq_nonneg C) hN
  have hJs : 0<(halaszVinogradovCount s k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0) (halasz_vinogradov_count_lower s k N)
  have hJ : 0<(halaszVinogradovCount (s+k) k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0)
      (halasz_vinogradov_count_lower (s+k) k N)
  have hdiag : (N:ℝ)^k*(halaszVinogradovCount s k N:ℝ) ≤
      (halaszVinogradovCount (s+k) k N:ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_comm k s] using
      halasz_vinogradov_diagonal_extension s k N)
  exact halasz_collision_algebra (by omega : 0<k) hJ hJs hC hN hdiag
    (halasz_collision_moment_bound hs hk N)

end TwoPointCorrelations

end OAI
end U35_7

section U35_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical ComplexConjugate

noncomputable def halaszCrossCount {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) : ℕ :=
  ((F×ˢG).filter (fun x => f x.1=g x.2)).card

theorem halasz_cross_integral {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (∫ α, halaszFinitePhase F f α * conj (halaszFinitePhase G g α)
      ∂halaszVinogradovHaar k) = (halaszCrossCount F G f g:ℂ) := by
  have hi (x : ι) (y : κ) : Integrable (fun α =>
      halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (g y) α))
      (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  unfold halaszFinitePhase
  simp_rw [map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum F (fun x _ => integrable_finsetSum G (fun y _ => hi x y))]
  simp_rw [integral_finsetSum G (fun y _ => hi _ y),halasz_vinogradov_character_inner]
  simp only [halaszCrossCount,card_eq_sum_ones,sum_filter,sum_product,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem halasz_cross_count_bound {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (halaszCrossCount F G f g:ℝ) ≤
      ∫ α, ‖halaszFinitePhase F f α‖ * ‖halaszFinitePhase G g α‖
        ∂halaszVinogradovHaar k := by
  have h := norm_integral_le_integral_norm
    (fun α => halaszFinitePhase F f α * conj (halaszFinitePhase G g α))
    (μ := halaszVinogradovHaar k)
  rw [halasz_cross_integral,Complex.norm_natCast] at h
  simpa only [norm_mul,Complex.norm_conj] using h

def halaszRepeatedFrequency (n k N : ℕ) (x : Fin N × (Fin n → Fin N)) : Fin k → ℤ :=
  fun j => 2*((x.1.val+1)^(j.val+1):ℕ)+halaszVinogradovFrequency k x.2 j

noncomputable def halaszRepeatedCount (n k N : ℕ) : ℕ :=
  halaszCrossCount univ univ (halaszRepeatedFrequency n k N)
    (halaszVinogradovFrequency (s := n+2) (N := N) k)

lemma halasz_repeated_phase (n k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase univ (halaszRepeatedFrequency n k N) α =
      halaszScaledPolynomial k N 2 α * (halaszVinogradovPolynomial k N α)^n := by
  let f (x : Fin N) : Fin k → ℤ := fun j => 2*((x.val+1)^(j.val+1):ℕ)
  let g (x : Fin N) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have h := halasz_finite_phase_product (univ : Finset (Fin N))
    (Fintype.piFinset (fun _ : Fin n => (univ : Finset (Fin N)))) f
    (fun x => ∑ i, g (x i)) α
  rw [halasz_finite_phase_power] at h
  have hf : (fun x : Fin N × (Fin n → Fin N) => f x.1+∑ i, g (x.2 i)) =
      halaszRepeatedFrequency n k N := by
    funext x j
    simp only [Pi.add_apply,Finset.sum_apply,halaszRepeatedFrequency,
      halaszVinogradovFrequency,f,g]
  rw [hf] at h
  simpa only [Fintype.piFinset_univ,univ_product_univ,halaszScaledPolynomial,
    halaszVinogradovPolynomial,halaszFinitePhase,f,g] using h

theorem halasz_repeated_count_bound {s k : ℕ} (hk : 2≤k) (N : ℕ) :
    (halaszRepeatedCount (s+k-2) k N:ℝ) ≤ halaszCollisionMoment s k N := by
  have hn : s+k-2+2=s+k := by omega
  have h := halasz_cross_count_bound (univ : Finset (Fin N × (Fin (s+k-2) → Fin N)))
    (univ : Finset (Fin (s+k-2+2) → Fin N)) (halaszRepeatedFrequency (s+k-2) k N)
    (halaszVinogradovFrequency k)
  simp_rw [halasz_repeated_phase,show ∀ α, halaszFinitePhase univ
      (halaszVinogradovFrequency (s := s+k-2+2) (N := N) k) α =
        (halaszVinogradovPolynomial k N α)^(s+k-2+2) by
    intro α
    exact (halasz_vinogradov_power_expand _ _ _ α).symm,
    norm_mul,norm_pow] at h
  change (halaszRepeatedCount (s+k-2) k N:ℝ) ≤ _ at h
  convert h using 1
  unfold halaszCollisionMoment
  apply integral_congr_ae
  filter_upwards [] with α
  rw [mul_comm,mul_assoc,← pow_add]
  congr 2
  omega

end TwoPointCorrelations

end OAI
end U35_8

section U35_9
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem halasz_fixed_residue_moment {s k N M p r : ℕ} [Fact p.Prime]
    (hkp : k<p) (hrk : r+1≤k) (hN : N<p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) (b : Fin p) :
    halaszFiberEnergy
      (Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x : Fin M => halaszResidueIndex (Fact.out : p.Prime).pos x=b)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1)) := by
  let F := Z×ˢFintype.piFinset (fun _ : Fin s =>
    univ.filter (fun x : Fin M => halaszResidueIndex (Fact.out : p.Prime).pos x=b))
  let q := halaszResidueTupleQuotient (s := s) (k := k) (N := N) (M := M) p
  let I := F.image q
  have hq : Set.InjOn q F := halasz_residue_tuple_quotient_injOn (Fact.out : p.Prime).pos Z b
  have hI : ∀ x∈I, Function.Injective (fun i => (((x.1 i).val+1:ℕ):ZMod p)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hZ y.1 (mem_product.mp hy).1
  have ha : p-1-b.val<p := by have := b.isLt; omega
  have he := halasz_fiber_energy_transfer F q hq
    (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j)
    (halaszCommonResidueFrequency p (p-1-b.val))
    (fun x hx => halasz_residue_tuple_trace (Fact.out : p.Prime).pos Z b x hx)
  have hb := halasz_common_residue_energy (a := p-1-b.val) (r := r)
    (s := s) (N := N) (Q := M/p+1) hkp hrk ha hN I hI
  apply he.trans_le
  convert hb using 1
  congr 1
  ext z
  simp only [I,mem_image]

theorem halasz_nonsingular_moment {s k N M p r : ℕ} [Fact p.Prime]
    (hs : 0<s) (hkp : k<p) (hrk : r+1≤k) (hN : N<p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) :
    halaszFiberEnergy (Z×ˢ(univ : Finset (Fin s → Fin M)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) ≤
      p^(2*s) * ((k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1))) := by
  let f (z : Fin k → Fin N) : Fin k → ℤ := fun j => halaszNatPowerFrequency k z j
  let g (x : Fin M) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have he (G : Finset (Fin M)) :
      halaszFiberEnergy (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) =
      halaszFiberEnergy (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) := by
    rw [← halasz_fiber_energy_natCast]
    congr 1
    funext x j
    simp only [f,g,Pi.add_apply,Finset.sum_apply,halaszNatPowerFrequency,Nat.cast_add,Nat.cast_sum]
  have hh := halasz_residue_average_energy hs Z (univ : Finset (Fin M))
    (halaszResidueIndex (Fact.out : p.Prime).pos) f g
    ((k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1)))
    (by
      intro b
      rw [he]
      exact halasz_fixed_residue_moment hkp hrk hN Z hZ b)
  rw [he] at hh
  simpa only [Fintype.piFinset_univ] using hh

end TwoPointCorrelations

end OAI
end U35_9

section U35_10
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_amplified_energy (Q R : ℝ → ℂ) (hQ : Continuous Q) (hR : Continuous R)
    (r : ℕ) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Q t‖) :
    (∫ t in E, ‖R t‖ ^ 2) ≤
      (∫ t in -T..T, ‖Q t ^ r * R t‖ ^ 2) / V ^ (2 * r) := by
  have hprod : Continuous (fun t => Q t ^ r * R t) := (hQ.pow r).mul hR
  have hi := mrt_continuous_square_integrable hprod hT hE
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∫ t in E, V ^ (2 * r) * ‖R t‖ ^ 2 := by
      rw [integral_const_mul]
      ring
    _ ≤ ∫ t in E, ‖Q t ^ r * R t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => by positivity) _ hi
      intro t ht
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm r 2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hV.le (hlarge t ht) _) (sq_nonneg _)
    _ ≤ _ := mrt_restricted_square_le_interval hprod hT hE

theorem mrt_large_prime_class_cofactor_energy (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤
      ‖mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtExponentialPolynomial M (fun m => b m / (m : ℂ))
      (fun m => -Real.log (m : ℝ)) t‖ ^ 2) ≤
      (16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3) / V ^ (2 * r) := by
  apply (mrt_amplified_energy _ _
    (mrtExponentialPolynomial_continuous _ _ _)
    (mrtExponentialPolynomial_continuous _ _ _) r hT.le hV hE hlarge).trans
  exact div_le_div_of_nonneg_right
    (mrt_mixed_prime_cofactor_mean_square P M hP hM a b ha hb r hL hLU hsupport hT)
    (pow_nonneg hV.le _)

end TwoPointCorrelations

end OAI
end U35_10

section U35_11
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

lemma major_arc_typical_dilation {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    {d : ℕ} (hd : 0 < d) (havoid : mrtPrimeAvoids (J.biUnion P) d)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    mrtTypicalCoefficient J P F n * dilate d (naturalCharacter χ) n =
      F d * dilationSequence d (mrtTypicalCoefficient J P (twistByCharacter F χ)) n := by
  by_cases hdn : d ∣ n
  · have hm : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
    have he : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    have ht := mrtTypical_mul_of_avoids J P hP havoid (n / d)
    simp only [dilate, dilationSequence, ite_eq_left hdn, naturalCharacter]
    unfold mrtTypicalCoefficient twistByCharacter
    rw [he] at ⊢
    rw [Nat.mul_div_cancel_left _ hd, ht, hF d (n / d) hd hm]
    split_ifs <;> simp [mul_assoc]
  · simp [dilate, dilationSequence, hdn]

lemma major_arc_typical_residue_identity {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (q b : ℕ) (hq : 0 < q)
    (havoid : mrtPrimeAvoids (J.biUnion P) (b.gcd q))
    {n : ℕ} (hn : 0 < n) :
    (if n % q = b % q then mrtTypicalCoefficient J P F n else 0) =
      F (b.gcd q) * ((q / b.gcd q).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          conj (naturalCharacter χ (b / b.gcd q)) *
            dilationSequence (b.gcd q)
              (mrtTypicalCoefficient J P (twistByCharacter F χ)) n := by
  have h := congrArg (fun z : ℂ => mrtTypicalCoefficient J P F n * z)
    (residue_indicator_eq_character_dilations q b n hq)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, ← mul_assoc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro χ _
  have hd := Nat.gcd_pos_of_pos_right b hq
  have hh := major_arc_typical_dilation J P hP F hF hd havoid χ hn
  calc
    _ = ((q / b.gcd q).totient : ℂ)⁻¹ *
        conj (naturalCharacter χ (b / b.gcd q)) *
        (mrtTypicalCoefficient J P F n * dilate (b.gcd q) (naturalCharacter χ) n) := by ring
    _ = _ := by rw [hh]; ring

lemma major_arc_typical_residue_window {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (q b v H : ℕ) (hq : 0 < q)
    (havoid : mrtPrimeAvoids (J.biUnion P) (b.gcd q)) :
    (∑ n ∈ Icc (v + 1) (v + H),
      if n % q = b % q then mrtTypicalCoefficient J P F n else 0) =
      F (b.gcd q) * ((q / b.gcd q).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          conj (naturalCharacter χ (b / b.gcd q)) *
            shortExponentialSum
              (dilationSequence (b.gcd q)
                (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v := by
  have he0 (n : ℕ) : additiveCharacter 0 n = 1 := by simp [additiveCharacter]
  simp_rw [shortExponentialSum_at_nat, he0, mul_one]
  have hi (n : ℕ) (hn : n ∈ Icc (v + 1) (v + H)) :=
    major_arc_typical_residue_identity J P hP F hF q b hq havoid
      (show 0 < n by have := (mem_Icc.mp hn).1; omega)
  rw [sum_congr rfl hi, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [mul_sum]

lemma major_arc_typical_residue_window_norm {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFb : OneBounded F) (q b v H : ℕ) (hq : 0 < q)
    (havoid : mrtPrimeAvoids (J.biUnion P) (b.gcd q)) :
    ‖∑ n ∈ Icc (v + 1) (v + H),
      if n % q = b % q then mrtTypicalCoefficient J P F n else 0‖ ≤
      ((q / b.gcd q).totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          ‖shortExponentialSum
            (dilationSequence (b.gcd q)
              (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖ := by
  rw [major_arc_typical_residue_window J P hP F hF q b v H hq havoid,
    mul_assoc, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right
    (hFb _ (Nat.gcd_pos_of_pos_right b hq)) (by positivity)).trans
  rw [one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro χ _
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

lemma major_arc_dilation_average (F : ℕ → ℂ) (hF : OneBounded F)
    (d X H : ℕ) (hd : 0 < d) :
    (∑ v ∈ range X, ‖shortExponentialSum (dilationSequence d F) H 0 v‖) ≤
      (d : ℝ) * shortExponentialIntegral F (X / d + 1) (H / d + 1) 0 + X := by
  calc
    _ ≤ ∑ v ∈ range X, (‖shortWindowSum F (H / d + 1) 0 (v / d)‖ + 1) := by
      apply sum_le_sum
      intro v _
      simpa using norm_shortExponentialSum_dilation_le F hF d H v hd 0
    _ = (∑ v ∈ range X, ‖shortWindowSum F (H / d + 1) 0 (v / d)‖) + X := by
      rw [sum_add_distrib]
      simp
    _ ≤ (d : ℝ) * (∑ m ∈ range (X / d + 1),
        ‖shortWindowSum F (H / d + 1) 0 m‖) + X := add_le_add (quotient_sample_sum_le _ (fun _ => norm_nonneg _) d X hd) le_rfl
    _ = _ := by
      rw [shortExponentialIntegral_eq_sum]
      simp_rw [norm_shortExponentialSum_eq_window]

theorem major_arc_typical_residue_average {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFb : OneBounded F) (q b X H : ℕ) (hq : 0 < q)
    (havoid : mrtPrimeAvoids (J.biUnion P) (b.gcd q)) :
    (∑ v ∈ range X, ‖∑ n ∈ Icc (v + 1) (v + H),
      if n % q = b % q then mrtTypicalCoefficient J P F n else 0‖) ≤
      ((q / b.gcd q).totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          ((b.gcd q : ℝ) * shortExponentialIntegral
            (mrtTypicalCoefficient J P (twistByCharacter F χ))
            (X / b.gcd q + 1) (H / b.gcd q + 1) 0 + X) := by
  calc
    _ ≤ ∑ v ∈ range X, ((q / b.gcd q).totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          ‖shortExponentialSum (dilationSequence (b.gcd q)
            (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖ :=
      sum_le_sum (fun v _ =>
        major_arc_typical_residue_window_norm J P hP F hF hFb q b v H hq havoid)
    _ = ((q / b.gcd q).totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / b.gcd q),
          ∑ v ∈ range X, ‖shortExponentialSum (dilationSequence (b.gcd q)
            (mrtTypicalCoefficient J P (twistByCharacter F χ))) H 0 v‖ := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ _
      exact major_arc_dilation_average _
        (mrtTypicalCoefficient_oneBounded J P _ (hFb.twistByCharacter χ))
        _ X H (Nat.gcd_pos_of_pos_right b hq)

end TwoPointCorrelations

end OAI
end U35_11

section U35_12
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem mrt_dilation_integral_quotient (G : ℕ → ℂ) (hG : OneBounded G)
    (d X H : ℕ) (hd : 0 < d) (α : ℝ) :
    shortExponentialIntegral (dilationSequence d G) X H α ≤
      (d : ℝ) * shortExponentialIntegral G (X / d + 1) (H / d + 1) (d * α) + X := by
  rw [shortExponentialIntegral_eq_sum]
  calc
    _ ≤ ∑ v ∈ range X, (‖shortWindowSum G (H / d + 1) (d * α) (v / d)‖ + 1) := by
      apply sum_le_sum
      intro v _
      exact norm_shortExponentialSum_dilation_le G hG d H v hd α
    _ = (∑ v ∈ range X, ‖shortWindowSum G (H / d + 1) (d * α) (v / d)‖) + X := by
      rw [sum_add_distrib]
      simp
    _ ≤ (d : ℝ) * (∑ m ∈ range (X / d + 1),
        ‖shortWindowSum G (H / d + 1) (d * α) m‖) + X := add_le_add (quotient_sample_sum_le _ (fun _ => norm_nonneg _) d X hd) le_rfl
    _ = _ := by
      rw [shortExponentialIntegral_eq_sum]
      simp_rw [norm_shortExponentialSum_eq_window]

theorem mrt_correction_quotient_tail (F : ℕ → ℂ) (hF : Multiplicative F)
    (hFb : OneBounded F) (hF1 : F 1 = 1) (X H W : ℕ) (hW : 0 < W)
    (hHX : H ≤ X) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      (∑ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖ *
        ((d : ℝ) * shortExponentialIntegral (mrtCompletePart F)
          (X / d + 1) (H / d + 1) (d * α) + X)) +
      2 * mrtCorrectionBound * X * H * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  apply (mrt_correction_short_integral_tail F hF hFb hF1 X H W hW hHX α).trans
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left
    (mrt_dilation_integral_quotient (mrtCompletePart F)
      (mrtCompletePart_oneBounded F hFb) d X H (mem_Icc.mp (mem_filter.mp hd).1).1 α)
    (norm_nonneg _)

theorem mrt_correction_typical_quotient_tail {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1 = 1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α : ℝ) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖ *
        ((d : ℝ) * shortExponentialIntegral (mrtTypicalCoefficient J P (mrtCompletePart F))
          (X / d + 1) (H / d + 1) (d * α) + X)) +
      2 * mrtCorrectionBound * X * H * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  apply (mrt_correction_typical_tail_below_primes J P hP F hF hFb hF1
    X H W hW hHX hlarge α).trans
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left
    (mrt_dilation_integral_quotient (mrtTypicalCoefficient J P (mrtCompletePart F))
      (mrtTypicalCoefficient_oneBounded J P _ (mrtCompletePart_oneBounded F hFb))
      d X H (mem_Icc.mp (mem_filter.mp hd).1).1 α) (norm_nonneg _)

lemma mrt_quotient_length_le_two {d A : ℕ} (hd : 0 < d) (hdA : d ≤ A) :
    ((A / d + 1 : ℕ) : ℝ) ≤ 2 * ((A : ℝ) / d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio : (1 : ℝ) ≤ (A : ℝ) / d :=
    (le_div_iff₀ hdr).mpr (by simpa only [one_mul] using (show (d : ℝ) ≤ A by exact_mod_cast hdA))
  have hdiv : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := Nat.cast_div_le
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

lemma mrt_small_correction_quotient_bound (F G : ℕ → ℂ)
    (hFb : OneBounded F) (hF1 : F 1 = 1) (X H W : ℕ)
    (hWH : W ≤ H) (hHX : H ≤ X) (α ε : ℝ) (hε : 0 ≤ ε)
    (hmean : ∀ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W),
      shortExponentialIntegral G (X / d + 1) (H / d + 1) (d * α) ≤
        ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ)) :
    (∑ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖ *
      ((d : ℝ) * shortExponentialIntegral G (X / d + 1) (H / d + 1) (d * α) + X)) ≤
      mrtCorrectionBound * ((4 * ε * X * H) + (W : ℝ) * X) := by
  let S := (Icc 1 (X + H)).filter (fun d => d ≤ W)
  have hmass : (∑ d ∈ S, ‖mrtCorrection F d‖ / (d : ℝ)) ≤ mrtCorrectionBound := by
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using
      mrt_correction_tail_bound F hFb hF1 (W := 1) (by omega) S
        (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
  have hsum : (∑ d ∈ S, ‖mrtCorrection F d‖ *
      ((d : ℝ) * shortExponentialIntegral G (X / d + 1) (H / d + 1) (d * α) + X)) ≤
      ((4 * ε * X * H) + (W : ℝ) * X) *
        (∑ d ∈ S, ‖mrtCorrection F d‖ / (d : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdI, hdW⟩ := mem_filter.mp hd
    have hd0 : 0 < d := (mem_Icc.mp hdI).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdH : d ≤ H := hdW.trans hWH
    have hdX : d ≤ X := hdH.trans hHX
    have hx := mrt_quotient_length_le_two hd0 hdX
    have hh := mrt_quotient_length_le_two hd0 hdH
    have hprod : ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ) ≤
        ε * (2 * ((X : ℝ) / d)) * (2 * ((H : ℝ) / d)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hx hε
      · exact hh
      · positivity
      · positivity
    have hi : (d : ℝ) * shortExponentialIntegral G
        (X / d + 1) (H / d + 1) (d * α) ≤ (4 * ε * X * H) / d := by
      calc
        _ ≤ (d : ℝ) * (ε * (2 * ((X : ℝ) / d)) * (2 * ((H : ℝ) / d))) :=
          mul_le_mul_of_nonneg_left ((hmean d hd).trans hprod) hdr.le
        _ = _ := by field_simp; ring
    have he : (X : ℝ) ≤ ((W : ℝ) * X) / d := by
      apply (le_div_iff₀ hdr).mpr
      have hdWr : (d : ℝ) ≤ W := by exact_mod_cast hdW
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdWr (Nat.cast_nonneg X)
    calc
      _ ≤ ‖mrtCorrection F d‖ * ((4 * ε * X * H) / d + ((W : ℝ) * X) / d) :=
        mul_le_mul_of_nonneg_left (add_le_add hi he) (norm_nonneg _)
      _ = _ := by ring
  apply hsum.trans
  calc
    _ ≤ ((4 * ε * X * H) + (W : ℝ) * X) * mrtCorrectionBound :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := mul_comm _ _

theorem mrt_correction_typical_quotient_mean {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1 = 1)
    (X H W : ℕ) (hW : 0 < W) (hWH : W ≤ H) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α ε : ℝ) (hε : 0 ≤ ε)
    (hmean : ∀ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W),
      shortExponentialIntegral (mrtTypicalCoefficient J P (mrtCompletePart F))
        (X / d + 1) (H / d + 1) (d * α) ≤ ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ)) :
    shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α ≤
      mrtCorrectionBound * X * H *
        (4 * ε + (W : ℝ) / H + 2 * (W : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hs := mrt_small_correction_quotient_bound F
    (mrtTypicalCoefficient J P (mrtCompletePart F)) hFb hF1
    X H W hWH hHX α ε hε hmean
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (hW.trans_le hWH).ne'
  calc
    _ ≤ _ := mrt_correction_typical_quotient_tail J P hP F hF hFb hF1
      X H W hW hHX hlarge α
    _ ≤ mrtCorrectionBound * ((4 * ε * X * H) + (W : ℝ) * X) +
        2 * mrtCorrectionBound * X * H * (W : ℝ) ^ (-(1 / 4 : ℝ)) := add_le_add hs le_rfl
    _ = _ := by field_simp

end TwoPointCorrelations

end OAI
end U35_12

section U35_13
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def minorArcRamareApprox (P : Finset ℕ) (A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then
    A p * B (n / p) / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0

lemma minor_arc_ramare_pointwise (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (C A B : ℕ → ℂ) (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖(if finitePrimeDivisorCount P n = 0 then 0 else C n) -
      minorArcRamareApprox P A B n‖ ≤ 3 * mrtPrimeSquareCount P n := by
  have he : (if finitePrimeDivisorCount P n = 0 then 0 else C n) -
      minorArcRamareApprox P A B n =
      mrtRamareCorrection P C n + mrtPrimeProductError P (fun _ _ => True) C A B n := by
    have hterm (p : ℕ) :
        (if p ∣ n ∧ True then
          (C n - A p * B (n / p)) / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ)
        else 0) =
        (if p ∣ n then C n / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0) -
        (if p ∣ n then A p * B (n / p) /
          ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0) := by
      by_cases hp : p ∣ n <;> simp [hp, sub_div]
    have hsum : mrtPrimeProductError P (fun _ _ => True) C A B n =
        ∑ p ∈ P,
          ((if p ∣ n then C n / ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0) -
          (if p ∣ n then A p * B (n / p) /
            ((finitePrimeDivisorCount P (n / p) + 1 : ℕ) : ℂ) else 0)) := by
      unfold mrtPrimeProductError
      apply sum_congr rfl
      intro p _
      simpa only [and_true] using hterm p
    rw [hsum, sum_sub_distrib]
    unfold minorArcRamareApprox mrtRamareCorrection
    ring
  rw [he]
  have hden := mrt_ramare_correction_oneBounded P hP C hC hn
  have hprod := mrt_prime_product_error_bound P hP (fun _ _ => True) C A B hC hA hB hproduct hn
  exact (norm_add_le _ _).trans (by linarith)

lemma minor_arc_typical_ramare_pointwise {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖mrtTypicalCoefficient J P F n -
      minorArcRamareApprox (P j) F (mrtTypicalCoefficient (J.erase j) P F) n‖ ≤
      3 * mrtPrimeSquareCount (P j) n := by
  have hh := minor_arc_ramare_pointwise (P j) (hP j hj)
    (mrtTypicalCoefficient J P F) F (mrtTypicalCoefficient (J.erase j) P F)
    (mrtTypicalCoefficient_oneBounded J P F hFb) hFb
    (mrtTypicalCoefficient_oneBounded (J.erase j) P F hFb)
    (fun p hp m hm hpm => mrtTypicalCoefficient_prime_mul_coprime J P hP hdis hj F hF hp hm hpm)
    hn
  simpa only [mrtTypicalCoefficient, mrtTypical_ramare_supported J P hj F] using hh

end TwoPointCorrelations

end OAI
end U35_13

section U35_14
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_prime_square_broad_coefficient_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * mrtPrimeSquareCount P n) :
    (∑ n ∈ Ioc N (4 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤
      (16 / (N : ℝ)) * ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
        (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (4 * N), ((2 * mrtPrimeSquareCount P n) / (N : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mul_nonneg (by norm_num) (mrtPrimeSquareCount_nonneg P n))
        (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Ioc N (4 * N), (mrtPrimeSquareCount P n) ^ 2 := by
      have he (n : ℕ) : ((2 * mrtPrimeSquareCount P n) / (N : ℝ)) ^ 2 =
          (4 * (N : ℝ)⁻¹ ^ 2) * (mrtPrimeSquareCount P n) ^ 2 := by ring
      simp_rw [he]
      rw [← mul_sum]
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ∑ n ∈ Icc 1 (4 * N), (mrtPrimeSquareCount P n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (4 * (N : ℝ)⁻¹ ^ 2) * ((4 * N : ℕ) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mrt_prime_square_count_second_moment P hP (4 * N))
        (by positivity)
    _ = _ := by
      push_cast
      field_simp
      ring

theorem mrt_prime_square_broad_mean (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (4 * N), ‖b n‖ ≤ 2 * mrtPrimeSquareCount P n)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial (Ioc N (4 * N))
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      512 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := mrt_dirichlet_mean_square_subset (Ioc N (4 * N)) (N := 4 * N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n / (n : ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + (4 * N : ℕ)) * ((16 / (N : ℝ)) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mrt_prime_square_broad_coefficient_mass P hP b hN hb)
        (by positivity)
    _ = 128 * Real.exp 1 * (T / (N : ℝ) + 4) *
        ((∑ p ∈ P, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have hc : 0 ≤ (∑ p ∈ P, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 := by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]

end TwoPointCorrelations

end OAI
end U35_14

section U35_15
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma sieve_power_cutoff_log {x : ℝ} (hx : 1 ≤ x)
    (hlog : 16 * Real.log 2 ≤ Real.log x) (hlarge : 4 ≤ x ^ (1 / 8 : ℝ)) :
    let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
    2 ≤ z ∧ (z : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      Real.log x / 16 ≤ Real.log z ∧ Real.log z ≤ Real.log x := by
  let y := x ^ (1 / 8 : ℝ)
  let z := ⌊y⌋₊
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hz2 : 2 ≤ z := (Nat.le_floor_iff hy0.le).mpr (by dsimp [y]; linarith)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hzy : (z : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyz : y / 2 ≤ (z : ℝ) := by
    have hf := Nat.lt_floor_add_one y
    change y < (z : ℝ) + 1 at hf
    dsimp [y] at *
    linarith
  have hlow := Real.log_le_log (div_pos hy0 (by norm_num)) hyz
  rw [Real.log_div hy0.ne' (by norm_num), show Real.log y = (1 / 8 : ℝ) * Real.log x from
    Real.log_rpow hx0 _] at hlow
  have hyx : y ≤ x := Real.rpow_le_self_of_one_le hx (by norm_num)
  exact ⟨hz2, hzy, by linarith, Real.log_le_log hz0 (hzy.trans hyx)⟩

lemma sieve_power_cutoff_error {x : ℝ} {z : ℕ} (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) (hz : (z : ℝ) ≤ x ^ (1 / 8 : ℝ))
    (hzlog : Real.log z ≤ Real.log x) (hzlog0 : 0 ≤ Real.log z)
    (hsmall : Real.log x ^ 6 ≤ (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ)) :
    (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤ x / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hy0 : 0 ≤ x ^ (1 / 8 : ℝ) := (zero_le_one.trans hy1)
  have hz2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz 2
  have hlogs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log z)
    (show 1 + Real.log z ≤ 2 * Real.log x by linarith) 4
  have h6 : Real.log x ^ 2 ≤ Real.log x ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
  have hy2 : x ^ (1 / 8 : ℝ) ≤ (x ^ (1 / 8 : ℝ)) ^ 2 := by nlinarith
  have hterm : (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤
      (x ^ (1 / 8 : ℝ)) ^ 2 * (16 * Real.log x ^ 4 + 2) := by
    have hp := mul_le_mul hz2 hlogs (by positivity) (by positivity)
    nlinarith
  have hpoly : (16 * Real.log x ^ 4 + 2) * Real.log x ^ 2 ≤ 18 * Real.log x ^ 6 := by
    nlinarith
  have hpow : (x ^ (1 / 8 : ℝ)) ^ 2 * x ^ (1 / 2 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    norm_num
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log x))).mpr
  calc
    _ ≤ ((x ^ (1 / 8 : ℝ)) ^ 2 * (16 * Real.log x ^ 4 + 2)) * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right hterm (sq_nonneg _)
    _ = (x ^ (1 / 8 : ℝ)) ^ 2 * ((16 * Real.log x ^ 4 + 2) * Real.log x ^ 2) := by ring
    _ ≤ (x ^ (1 / 8 : ℝ)) ^ 2 * (18 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
    _ ≤ (x ^ (1 / 8 : ℝ)) ^ 2 * (18 * ((1 / 32 : ℝ) * x ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (sq_nonneg _)
    _ = (18 / 32 : ℝ) * x ^ (3 / 4 : ℝ) := by rw [← hpow]; ring
    _ ≤ x ^ (3 / 4 : ℝ) := by nlinarith [Real.rpow_nonneg hx0.le (3 / 4 : ℝ)]
    _ ≤ x := Real.rpow_le_self_of_one_le hx (by norm_num)

theorem sieve_power_cutoff_eventually (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
      2 ≤ z ∧ A ≤ Real.log z ∧ Real.log x ≤ 16 * Real.log z ∧
        (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤ x / Real.log x ^ 2 := by
  have hl := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (max (16 * A) (16 * Real.log 2))))
  have hy := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hs := (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hy, hs] with x hx hl hy hs
  have hlog : 1 ≤ Real.log x := (le_max_left _ _).trans hl
  have hA : 16 * A ≤ Real.log x := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have h2 : 16 * Real.log 2 ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  obtain ⟨hz, hzx, hlow, hhigh⟩ := sieve_power_cutoff_log hx h2 hy
  have hsmall : Real.log x ^ 6 ≤ (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [show Real.log x ^ (6 : ℝ) = Real.log x ^ (6 : ℕ) from Real.rpow_natCast _ _] at hs
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ Real.log x ^ (6 : ℕ)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (1 / 2 : ℝ))] using hs
  refine ⟨hx, hlog, hz, by linarith, by linarith, ?_⟩
  exact sieve_power_cutoff_error hx hlog hzx hhigh
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x ^ (1 / 8 : ℝ)⌋₊ by omega))) hsmall

end TwoPointCorrelations

end OAI
end U35_15

section U35_16
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma halasz_eventually_numeric_scale (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ 1 ≤ Real.log (Real.log x) ∧
      2 ≤ Real.log x ^ 4 ∧ Real.log x ^ 16 ≤ x / 2 ∧ B ≤ Real.log x ^ 8 := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 16)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 B))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlog, hloglog, hsmall] with x hx hl hll hs
  have hl2 : 2 ≤ Real.log x := (le_max_left _ _).trans hl
  have hl1 : 1 ≤ Real.log x := by linarith
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log x) 16),
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)] at hs
  refine ⟨hx, hll, ?_, by linarith, ?_⟩
  · exact hl2.trans (le_self_pow₀ hl1 (by norm_num : (4 : ℕ) ≠ 0))
  · exact ((le_max_right _ _).trans hl).trans (le_self_pow₀ hl1 (by norm_num : (8 : ℕ) ≠ 0))

lemma halasz_smoothing_integer {N : ℕ} (hN : 2 ≤ N)
    (hlog : 2 ≤ Real.log (N : ℝ) ^ 4) (hsmall : Real.log (N : ℝ) ^ 4 ≤ N) :
    let m := ⌈(N : ℝ) / Real.log (N : ℝ) ^ 4⌉₊
    0 < m ∧ m ≤ N ∧ (N : ℝ) / Real.log (N : ℝ) ^ 4 ≤ m ∧
      (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4) ∧
      ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4 := by
  let L := Real.log (N : ℝ) ^ 4
  let m := ⌈(N : ℝ) / L⌉₊
  have hL : 0 < L := by dsimp [L]; linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr (by simpa [L] using hsmall)
  have hratioHigh : (N : ℝ) / L ≤ (N : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
  have hmlo : (N : ℝ) / L ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) < (N : ℝ) / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmp : (0 : ℝ) < m := by linarith
  have hmNat : 0 < m := by exact_mod_cast hmp
  have hmN : m ≤ N := by exact_mod_cast (show (m : ℝ) ≤ N by linarith)
  refine ⟨hmNat, hmN, hmlo, by linarith, ?_⟩
  apply (div_le_iff₀ hmp).mpr
  have hmul : (N : ℝ) ≤ (m : ℝ) * L := (div_le_iff₀ hL).mp hmlo
  dsimp [L] at hmul ⊢
  nlinarith

end TwoPointCorrelations

end OAI
end U35_16

section U35_17
namespace OAI

namespace TwoPointCorrelations

open Finset

noncomputable def halaszDenominatorConstant : ℝ :=
  -Real.log (Real.log 2) + 2 * halaszMertensConstant / Real.log 2

theorem halasz_double_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N L‖ + (N : ℝ) *
        (Real.log L + Real.log 2 + 3 * halaszMertensConstant +
          halaszPrimePowerConstant + 1 + halaszInnerErrorConstant *
            (Real.log (Real.log N) + halaszDenominatorConstant)) := by
  have hmass := halasz_denominator_prime_mass hL hLN
  have hm := halasz_double_convolution_error f hf hmul N hL
  have hC : 0 ≤ halaszInnerErrorConstant * (N : ℝ) :=
    mul_nonneg halaszInnerErrorConstant_nonneg (Nat.cast_nonneg _)
  have herr : ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2) -
      halaszDoubleConvolution f N L‖ ≤
      halaszInnerErrorConstant * (N : ℝ) *
        (Real.log (Real.log N) + halaszDenominatorConstant) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [halaszDenominatorConstant, sub_eq_add_neg, add_assoc] using hmass
  have hn := norm_add_le (halaszDoubleConvolution f N L)
    (halaszPrimeBandConvolution f N L ((N : ℝ) / 2) - halaszDoubleConvolution f N L)
  rw [add_sub_cancel] at hn
  have ht := halasz_truncated_convolution_mean_bound f hf hmul N hL hLN
  nlinarith

noncomputable def halaszDoubleErrorConstant : ℝ :=
  4 + (Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1) +
    halaszInnerErrorConstant * (1 + |halaszDenominatorConstant|)

lemma halaszDoubleErrorConstant_nonneg : 0 ≤ halaszDoubleErrorConstant := by
  have hm := halaszMertensConstant_nonneg
  have hp := halaszPrimePowerConstant_nonneg
  have hi := halaszInnerErrorConstant_nonneg
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold halaszDoubleErrorConstant
  positivity

theorem halasz_double_mean_log_fourth (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hlog : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hL : 1 ≤ Real.log (N : ℝ) ^ 4)
    (hLN : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N (Real.log (N : ℝ) ^ 4)‖ +
        halaszDoubleErrorConstant * (N : ℝ) * Real.log (Real.log N) := by
  have hb := halasz_double_mean_bound f hf hmul N hL hLN
  have hpow : Real.log (Real.log (N : ℝ) ^ 4) = 4 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow] at hb
  have hA : 0 ≤ Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1 := by
    have hm := halaszMertensConstant_nonneg
    have hp := halaszPrimePowerConstant_nonneg
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hi := halaszInnerErrorConstant_nonneg
  have hsmall := mul_le_mul_of_nonneg_left hlog hA
  have hD : halaszDenominatorConstant ≤ |halaszDenominatorConstant| *
      Real.log (Real.log (N : ℝ)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hD hi
  have hscalar : 4 * Real.log (Real.log (N : ℝ)) + Real.log 2 +
      3 * halaszMertensConstant + halaszPrimePowerConstant + 1 +
      halaszInnerErrorConstant * (Real.log (Real.log N) + halaszDenominatorConstant) ≤
      halaszDoubleErrorConstant * Real.log (Real.log N) := by
    unfold halaszDoubleErrorConstant
    nlinarith
  have hmulN := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith

theorem halasz_double_mean_log_sixteenth (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hlog : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hL : 1 ≤ Real.log (N : ℝ) ^ 16)
    (hLN : Real.log (N : ℝ) ^ 16 ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N (Real.log (N : ℝ) ^ 16)‖ +
        (halaszDoubleErrorConstant + 12) * (N : ℝ) * Real.log (Real.log N) := by
  have hb := halasz_double_mean_bound f hf hmul N hL hLN
  have hpow : Real.log (Real.log (N : ℝ) ^ 16) = 16 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow] at hb
  have hA : 0 ≤ Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1 := by
    have hm := halaszMertensConstant_nonneg
    have hp := halaszPrimePowerConstant_nonneg
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hi := halaszInnerErrorConstant_nonneg
  have hsmall := mul_le_mul_of_nonneg_left hlog hA
  have hD : halaszDenominatorConstant ≤ |halaszDenominatorConstant| *
      Real.log (Real.log (N : ℝ)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hD hi
  have hscalar : 16 * Real.log (Real.log (N : ℝ)) + Real.log 2 +
      3 * halaszMertensConstant + halaszPrimePowerConstant + 1 +
      halaszInnerErrorConstant * (Real.log (Real.log N) + halaszDenominatorConstant) ≤
      (halaszDoubleErrorConstant + 12) * Real.log (Real.log N) := by
    unfold halaszDoubleErrorConstant
    nlinarith
  have hmulN := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith

end TwoPointCorrelations

end OAI
end U35_17

section U35_18
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem halasz_exceptional_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ B u : ℝ, 0 ≤ B → B ≤ L^(1/1000:ℝ) →
      L^(1/16:ℝ)/2 ≤ |u| →
      C*B*((min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|))+1)*
        Real.exp (-min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|)))+Real.log L/L) ≤
      L^(-1/40:ℝ) := by
  have hK : 0 < C+1 := by linarith
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/250 by norm_num)).bound
    (show (0:ℝ)<1/(4*(C+1)) by positivity)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/250 by norm_num)).eventually
    (eventually_ge_atTop (4*(C+1)))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with L hb hp hL hlog
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hlog0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hlogbound : (C+1)*Real.log L ≤ (1/4:ℝ)*L^(1/250:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hb hK.le
    field_simp at hh
    nlinarith
  have hconst : C+1 ≤ (1/4:ℝ)*L^(1/250:ℝ) := by linarith
  have hcommon : C*((3/100:ℝ)*Real.log L+1) ≤ (1/2:ℝ)*L^(1/250:ℝ) := by
    have hh : C*((3/100:ℝ)*Real.log L+1) ≤ (C+1)*(Real.log L+1) := by nlinarith
    nlinarith
  have hlogC : C*Real.log L ≤ (1/2:ℝ)*L^(1/250:ℝ) := by nlinarith
  intro B u hB hBL hu
  have hbase : 0 < L^(1/16:ℝ)/2 := by positivity
  have hlogu := Real.log_le_log hbase (hu.trans (by linarith : |u| ≤ 1+|u|))
  rw [Real.log_div (by positivity : L^(1/16:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_rpow hL0] at hlogu
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hmin : min ((3/100:ℝ)*Real.log L) (Real.log (1+|u|)) =
      (3/100:ℝ)*Real.log L := min_eq_left (by linarith)
  rw [hmin]
  have he : Real.exp (-((3/100:ℝ)*Real.log L)) = L^(-3/100:ℝ) := by
    rw [Real.rpow_def_of_pos hL0]
    congr 1
    ring
  rw [he]
  have hprod : L^(1/1000:ℝ)*L^(-3/100:ℝ) = L^(-29/1000:ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hquot : L^(1/1000:ℝ)/L = L^(-999/1000:ℝ) := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hL0]
    norm_num
  calc
    _ ≤ C*L^(1/1000:ℝ)*(((3/100:ℝ)*Real.log L+1)*L^(-3/100:ℝ)+Real.log L/L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBL hC) (by positivity)
    _ = C*((3/100:ℝ)*Real.log L+1)*(L^(1/1000:ℝ)*L^(-3/100:ℝ))+
        (C*Real.log L)*(L^(1/1000:ℝ)/L) := by ring
    _ = C*((3/100:ℝ)*Real.log L+1)*L^(-29/1000:ℝ)+
        (C*Real.log L)*L^(-999/1000:ℝ) := by rw [hprod,hquot]
    _ ≤ ((1/2:ℝ)*L^(1/250:ℝ))*L^(-29/1000:ℝ)+
        ((1/2:ℝ)*L^(1/250:ℝ))*L^(-999/1000:ℝ) := by gcongr
    _ = (1/2:ℝ)*L^(-1/40:ℝ)+(1/2:ℝ)*L^(-199/200:ℝ) := by
      simp only [mul_assoc,← Real.rpow_add hL0]
      norm_num
    _ ≤ L^(-1/40:ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hL (show (-199/200:ℝ) ≤ -1/40 by norm_num)
      linarith

end TwoPointCorrelations

end OAI
end U35_18

section U35_19
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_typical_pointwise_error {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖F n - mrtTypicalCoefficient J P F n‖ ≤
      if ¬mrtTypical J P n then (1 : ℝ) else 0 := by
  unfold mrtTypicalCoefficient
  by_cases h : mrtTypical J P n
  · simp [h]
  · simpa [h] using hF n hn

lemma minor_arc_typical_error_sum {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) :
    shortExponentialIntegral F X H α ≤
      shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α +
        (H : ℝ) * ∑ n ∈ range (X + H),
          if ¬mrtTypical J P (n + 1) then (1 : ℝ) else 0 := by
  have herr := window_error_from_density F (mrtTypicalCoefficient J P F)
    (fun n => if ¬mrtTypical J P n then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> positivity)
    (fun n hn => minor_arc_typical_pointwise_error J P F hF hn) H X α
  simp only [shortExponentialIntegral_eq_sum, norm_shortExponentialSum_eq_window]
  calc
    _ ≤ ∑ v ∈ range X,
        (‖shortWindowSum (mrtTypicalCoefficient J P F) H α v‖ +
          ‖shortWindowSum F H α v -
            shortWindowSum (mrtTypicalCoefficient J P F) H α v‖) := by
      apply sum_le_sum
      intro v _
      calc
        _ = ‖shortWindowSum (mrtTypicalCoefficient J P F) H α v +
            (shortWindowSum F H α v -
              shortWindowSum (mrtTypicalCoefficient J P F) H α v)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl herr

lemma minor_arc_typical_density_sum {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (N : ℕ) [NeZero N] :
    (∑ n ∈ range N, if ¬mrtTypical J P (n + 1) then (1 : ℝ) else 0) =
      (N : ℝ) * (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical J P (1 + n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average uniformFiniteLaw
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_one_div_cancel hN, one_mul]
  symm
  apply sum_bij (fun n _ => n.val)
  · intro n _
    exact mem_range.mpr n.isLt
  · intro n _ m _ he
    exact Fin.ext he
  · intro n hn
    exact ⟨⟨n, mem_range.mp hn⟩, mem_univ _, rfl⟩
  · intro n _
    simp only [Nat.add_comm 1]

theorem minor_arc_remove_typical {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) [NeZero (X + H)] (α δ : ℝ)
    (hdensity : (uniformFiniteLaw (Fin (X + H))).probability
      (fun n => ¬mrtTypical J P (1 + n.val)) ≤ δ) :
    shortExponentialIntegral F X H α ≤
      shortExponentialIntegral (mrtTypicalCoefficient J P F) X H α +
        (H : ℝ) * (X + H) * δ := by
  apply (minor_arc_typical_error_sum J P F hF X H α).trans
  rw [minor_arc_typical_density_sum]
  apply add_le_add le_rfl
  calc
    _ ≤ (H : ℝ) * ((X + H : ℕ) * δ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg _)) (Nat.cast_nonneg H)
    _ = _ := by push_cast; ring

end TwoPointCorrelations

end OAI
end U35_19

section U35_20
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical ComplexConjugate

lemma mrt_log_lipschitz_half {a b : ℝ} (ha : 1/2≤a) (hb : 1/2≤b) :
    |Real.log a-Real.log b|≤2*|a-b| := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have upper {x y : ℝ} (hx : 0<x) (hy : 1/2≤y) :
      Real.log x-Real.log y≤2*|x-y| := by
    have hy0 : 0<y := by linarith
    calc
      _ = Real.log (x/y) := (Real.log_div (ne_of_gt hx) (ne_of_gt hy0)).symm
      _ ≤ x/y-1 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hy0)
      _ ≤ 2*|x-y| := (div_le_iff₀ hy0).mpr (by nlinarith [abs_nonneg (x-y)])
  apply abs_le.mpr
  constructor
  · have hh := upper hb0 ha
    rw [abs_sub_comm b a] at hh
    linarith
  · exact upper ha0 hb

lemma mrt_local_euler_log_lipschitz {z w : ℂ}
    (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-Real.log ‖(1-w)⁻¹‖|≤2*‖z-w‖ := by
  have hza : 1/2≤‖(1:ℂ)-z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hh
    linarith
  have hwa : 1/2≤‖(1:ℂ)-w‖ := by
    have hh := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at hh
    linarith
  have hn : |‖(1:ℂ)-z‖-‖(1:ℂ)-w‖|≤‖z-w‖ := by
    have hh := abs_norm_sub_norm_le ((1:ℂ)-z) ((1:ℂ)-w)
    rw [show (1-z)-(1-w)=w-z by ring, norm_sub_rev w z] at hh
    exact hh
  calc
    _ = |Real.log ‖(1:ℂ)-z‖-Real.log ‖(1:ℂ)-w‖| := by
      rw [norm_inv,norm_inv,Real.log_inv,Real.log_inv,neg_sub_neg,abs_sub_comm]
    _ ≤ 2*|‖(1:ℂ)-z‖-‖(1:ℂ)-w‖| := mrt_log_lipschitz_half hza hwa
    _ ≤ 2*‖z-w‖ := mul_le_mul_of_nonneg_left hn (by norm_num)

noncomputable def mrtCharacterShiftedEuler {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t δ : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-(characterTwist χ t p/(p:ℂ))*
    (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹

lemma mrt_character_euler_shift_local {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖-
      Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
          2*δ*(Real.log (p:ℝ)/(p:ℝ)) := by
  let z : ℂ := characterTwist χ t p/(p:ℂ)
  let r : ℝ := Real.exp (-δ*Real.log (p:ℝ))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  have hr0 : 0≤r := (Real.exp_pos _).le
  have hr1 : r≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : 1-r≤δ*Real.log (p:ℝ) := by
    have hh := Real.add_one_le_exp (-δ*Real.log (p:ℝ))
    dsimp only [r]
    linarith
  have hz : ‖z‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) hp0.le
  have hz2 : ‖z‖≤1/2 := hz.trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hzr : ‖z*(r:ℂ)‖≤1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right (norm_nonneg z) hr1).trans hz2
  have hd : ‖z-z*(r:ℂ)‖≤δ*(Real.log (p:ℝ)/(p:ℝ)) := by
    calc
      _ = ‖z‖*(1-r) := by
        rw [show z-z*(r:ℂ)=z*(1-(r:ℂ)) by ring, norm_mul,
          ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr1)]
      _ ≤ (1/(p:ℝ))*(δ*Real.log (p:ℝ)) :=
        mul_le_mul hz hr (sub_nonneg.mpr hr1) (by positivity)
      _ = _ := by ring
  exact (mrt_local_euler_log_lipschitz hz2 hzr).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2))

theorem mrt_character_euler_shift_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) (X : ℕ) (S : Finset ℕ)
    (hS : S⊆primesUpTo X) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      Real.log ‖mrtCharacterShiftedEuler χ t δ S‖| ≤
        2*δ*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) := by
  have hp (p : ℕ) (hh : p∈S) : p.Prime := (mem_filter.mp (hS hh)).2
  have hz (p : ℕ) (hh : p∈S) : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    have h2 : (2:ℝ)≤p := by exact_mod_cast (hp p hh).two_le
    exact (div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hr (p : ℕ) (hh : p∈S) :
      0≤Real.exp (-δ*Real.log (p:ℝ)) ∧ Real.exp (-δ*Real.log (p:ℝ))≤1 := by
    refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    have h1 : (1:ℝ)≤p := by exact_mod_cast (hp p hh).one_le
    nlinarith [Real.log_nonneg h1]
  have hne {z : ℂ} (hh : ‖z‖≤1/2) : 1-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    rw [he',norm_one] at hh
    norm_num at hh
  have hns (p : ℕ) (hh : p∈S) :
      1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-δ*Real.log (p:ℝ)):ℂ)≠0 := by
    apply hne
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr p hh).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr p hh).2).trans (hz p hh)
  have hlog1 : Real.log ‖mrtCharacterPrimeEuler χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖ := by
    rw [mrtCharacterPrimeEuler,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hne (hz p hh))))
  have hlog2 : Real.log ‖mrtCharacterShiftedEuler χ t δ S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
    rw [mrtCharacterShiftedEuler,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hns p hh)))
  rw [hlog1,hlog2,← sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun p hh => mrt_character_euler_shift_local χ t hδ (hp p hh)))

theorem mrt_character_euler_logarithmic_shift {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {X : ℕ}
    (hX : 1≤Real.log (X:ℝ)) (S : Finset ℕ) (hS : S⊆primesUpTo X) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) S‖| ≤
        2+2*halaszMertensConstant := by
  have hl0 : 0<Real.log (X:ℝ) := by linarith
  have hX1 : (1:ℝ)≤X := by
    by_contra hh
    have hh' : (X:ℝ)<1 := lt_of_not_ge hh
    have hnatlt : X<1 := by exact_mod_cast hh'
    have hnat : X=0 := by omega
    norm_num [hnat] at hX
  have hs : (∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ))≤
      Real.log (X:ℝ)+halaszMertensConstant := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hS ?_)
    · simpa only [mrt_sievePrimesUpTo_nat] using halasz_prime_prefix_mass_le hX1
    · intro p hp _
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)
  calc
    _ ≤ 2*(1/Real.log (X:ℝ))*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) :=
      mrt_character_euler_shift_bound χ t (by positivity) X S hS
    _ ≤ 2*(1/Real.log (X:ℝ))*(Real.log (X:ℝ)+halaszMertensConstant) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2+2*halaszMertensConstant/Real.log (X:ℝ) := by
      field_simp [ne_of_gt hl0]
    _ ≤ 2+2*halaszMertensConstant := by
      have hh := div_le_self
        (mul_nonneg (by norm_num : (0:ℝ)≤2) halaszMertensConstant_nonneg) hX
      linarith

end TwoPointCorrelations

end OAI
end U35_20

section U35_21
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma minor_arc_natAbs_fiber (S : Finset ℤ) (k : ℕ) :
    (S.filter (fun n => n.natAbs = k)).card ≤ 2 := by
  have hs : S.filter (fun n => n.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := by
    intro n hn
    have ha : |n| = (k : ℤ) := by
      rw [← Int.natCast_natAbs, (mem_filter.mp hn).2]
    have he : |n| = |(k : ℤ)| := by simpa only [abs_of_nonneg (Int.natCast_nonneg k)] using ha
    rcases abs_eq_abs.mp he with he | he
    · simp only [mem_insert, mem_singleton]
      exact Or.inl he
    · simp only [mem_insert, mem_singleton]
      exact Or.inr he
  exact (card_le_card hs).trans card_le_two

theorem minor_arc_signed_kernel (N q : ℕ) (α V : ℝ) (a : ℤ)
    (hq : 2 ≤ q) (hV : 0 ≤ V) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), minorArcGeometricBound V ((n : ℝ) * α)) ≤
      2 * (3 * ((N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  let S := Icc (-(N : ℤ)) (N : ℤ)
  have hmap : ∀ n ∈ S, n.natAbs ∈ range (N + 1) := by
    intro n hn
    have hb : (n.natAbs : ℤ) ≤ (N : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr (mem_Icc.mp hn)
    have hbN : n.natAbs ≤ N := by exact_mod_cast hb
    exact mem_range.mpr (by omega)
  have he := minor_arc_fiber_sum S (range (N + 1)) Int.natAbs
    (fun n => minorArcGeometricBound V ((n : ℝ) * α)) 2 hmap
    (fun n _ => minor_arc_geometric_nonneg hV _)
    (fun n _ => by
      convert (Nat.cast_le (α := ℝ)).mpr (minor_arc_natAbs_fiber S n) using 1
      apply congrArg (fun T : Finset ℤ => (T.card : ℝ))
      ext z
      simp only [mem_filter])
  have hs : (∑ n ∈ S, minorArcGeometricBound V ((n.natAbs : ℝ) * α)) =
      ∑ n ∈ S, minorArcGeometricBound V ((n : ℝ) * α) :=
    sum_congr rfl (fun n _ => minor_arc_geometric_natAbs V α n)
  rw [hs] at he
  have hv := minor_arc_vinogradov (N + 1) q α V a hq hV hcop happrox
  have htwice := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Nat.cast_add, Nat.cast_one] at htwice
  exact he.trans (by nlinarith [htwice])

end TwoPointCorrelations

end OAI
end U35_21

section U35_22
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_telescoping_weights (w : ℕ → ℝ) (H : ℕ) :
    (∑ n∈range H,(w n-w (n+1)))=w 0-w H := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ,ih]; ring

theorem halasz_weighted_prefix (f : ℕ → ℂ) (w : ℕ → ℝ) (H : ℕ) (B : ℝ)
    (hw : ∀ n≤H,0≤w n) (hdec : ∀ n<H,w (n+1)≤w n)
    (hB : ∀ n≤H,‖∑ i∈range n,f i‖≤B) :
    ‖∑ n∈range H,(w n:ℂ)*f n‖≤w 0*B := by
  have hB0 : 0≤B := by simpa only [sum_range_zero,norm_zero] using hB 0 (Nat.zero_le H)
  by_cases hH : H=0
  · subst H
    simpa only [sum_range_zero,norm_zero] using mul_nonneg (hw 0 le_rfl) hB0
  have hlast : H-1≤H := Nat.sub_le H 1
  have heq := sum_range_by_parts w f H
  simp only [Complex.real_smul,Complex.ofReal_sub] at heq
  rw [heq]
  calc
    _ ≤ ‖(w (H-1):ℂ)*(∑ n∈range H,f n)‖+
        ‖∑ n∈range (H-1),((w (n+1):ℂ)-(w n:ℂ))*(∑ i∈range (n+1),f i)‖ := norm_sub_le _ _
    _ ≤ w (H-1)*B+∑ n∈range (H-1),(w n-w (n+1))*B := by
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _ hlast)]
        exact mul_le_mul_of_nonneg_left (hB H le_rfl) (hw _ hlast)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro n hn
        have hnH : n<H := by have := mem_range.mp hn; omega
        have hdiff : 0≤w n-w (n+1) := sub_nonneg.mpr (hdec n hnH)
        rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hdec n hnH)),neg_sub]
        exact mul_le_mul_of_nonneg_left (hB (n+1) (by omega)) hdiff
    _ = w 0*B := by rw [← sum_mul,halasz_telescoping_weights]; ring

lemma halasz_cpow_real_phase {x : ℝ} (hx : 0<x) (s : ℂ) :
    (x:ℂ)^(-s)=(x^(-s.re):ℝ)*
      Complex.exp (Complex.I*((-s.im*Real.log x:ℝ):ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Real.rpow_def_of_pos hx,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.ofReal_log hx.le]
  congr 1
  apply Complex.ext <;> simp [mul_comm]

theorem halasz_weighted_log_prefix {x : ℝ} (hx : 0<x) (s : ℂ) (hσ : 0≤s.re)
    (H : ℕ) (B : ℝ)
    (hB : ∀ n≤H,‖∑ i∈range n,Complex.exp
      (Complex.I*((-s.im*Real.log (x+i):ℝ):ℂ))‖≤B) :
    ‖∑ n∈range H,((x+n:ℝ):ℂ)^(-s)‖≤x^(-s.re)*B := by
  have heq : (∑ n∈range H,((x+n:ℝ):ℂ)^(-s))=
      ∑ n∈range H,((x+n)^(-s.re):ℝ)*Complex.exp
        (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)) := by
    apply sum_congr rfl
    intro n _
    exact halasz_cpow_real_phase (by positivity) s
  rw [heq]
  have h := halasz_weighted_prefix
    (fun n => Complex.exp (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)))
    (fun n => (x+n)^(-s.re)) H B
    (fun n _ => Real.rpow_nonneg (by positivity) _)
    (fun n _ => Real.rpow_le_rpow_of_nonpos (by positivity)
      (by push_cast; linarith) (neg_nonpos.mpr hσ)) hB
  simpa only [Nat.cast_zero,add_zero] using h

end TwoPointCorrelations

end OAI
end U35_22
