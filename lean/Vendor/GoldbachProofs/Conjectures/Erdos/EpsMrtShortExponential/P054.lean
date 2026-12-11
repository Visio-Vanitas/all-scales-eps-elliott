import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P040
import Conjectures.Erdos.EpsMrtShortExponential.P050
import Conjectures.Erdos.EpsMrtShortExponential.P051
import Conjectures.Erdos.EpsMrtShortExponential.P052
import Conjectures.Erdos.EpsMrtShortExponential.P053

section U54_0
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem mrt_no_small_card_at_scale :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ S : Finset ℝ,
    (∀ t ∈ S, |t| ≤ T) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∀ t ∈ S, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (S.card:ℝ) ≤ Real.exp ((249/500:ℝ)*L) := by
  filter_upwards [mrt_no_small_final_samples,mrt_final_bin_count] with L hs hk
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU S hfreq hsep hno
  exact halasz_no_small_card_budget
    (hs V F hF J j hj P Q hQ hres hp hrange hlo hhi T hT hTU S hfreq hsep hno)
    (hk P Q (1/100) hP hPQ hQ (by norm_num) j hhi)

end TwoPointCorrelations

end OAI
end U54_0

section U54_1
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_single_band_not_typical (P : Finset ℕ) (n : ℕ) :
    ¬mrtTypical ({()} : Finset Unit) (fun _ => P) n ↔ mrtPrimeAvoids P n := by
  simp [mrtTypical, mrtPrimeAvoids]

lemma mrt_supported_eq_single_band (P : Finset ℕ) (F : ℕ → ℂ) :
    mrtSupportedCoefficient P F =
      mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F := by
  funext n
  have hz : finitePrimeDivisorCount P n=0 ↔ mrtPrimeAvoids P n := by
    rw [finitePrimeDivisorCount_eq_card, card_eq_zero]
    simp only [eq_empty_iff_forall_notMem, mem_filter, not_and, mrtPrimeAvoids]
  have ht := mrt_single_band_not_typical P n
  by_cases h : mrtTypical ({()} : Finset Unit) (fun _ => P) n
  · have ha : ¬mrtPrimeAvoids P n := fun ha => (ht.mpr ha) h
    simp [mrtSupportedCoefficient, mrtTypicalCoefficient, hz, ha, h]
  · have ha : mrtPrimeAvoids P n := ht.mp h
    simp [mrtSupportedCoefficient, mrtTypicalCoefficient, hz, ha, h]

lemma mrt_avoiding_dyadic_density (P : Finset ℕ) {N : ℕ} [NeZero N]
    (δ : ℝ) (hδ : (uniformFiniteLaw (Fin N)).probability
      (fun n => mrtPrimeAvoids P (N+1+n.val)) ≤ δ) :
    (((Ioc N (2*N)).filter (fun n => mrtPrimeAvoids P n)).card:ℝ)/N ≤ δ := by
  have hh := halasz_typical_dyadic_density_bound ({()} : Finset Unit)
    (fun _ => P) δ (by simpa only [mrt_single_band_not_typical] using hδ)
  simpa only [mrt_single_band_not_typical] using hh

theorem mrt_extra_missing_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (F : ℕ → ℂ), OneBounded F →
    ∀ (N : ℕ), Real.exp L ≤ N → ∀ T : ℝ, 0 < T →
      (∫ t in -T..T, ‖mrtDyadicPolynomial F N t -
        mrtDyadicPolynomial (mrtSupportedCoefficient
          (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F) N t‖^2) ≤
        C*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
  obtain ⟨C,hC,hprob⟩ := mrt_extra_prime_avoidance
  refine ⟨16*Real.exp 1*C,by positivity,?_⟩
  filter_upwards [hprob,Filter.eventually_ge_atTop (1:ℝ)] with L hprob hL
  intro F hF N hN T hT
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hNn : 0 < N := by exact_mod_cast hN0
  let : NeZero N := ⟨hNn.ne'⟩
  let P := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let d : ℝ := (((Ioc N (2*N)).filter (fun n => mrtPrimeAvoids P n)).card:ℝ)/N
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd : d ≤ C*(Real.log L/L^(1/80:ℝ)) := by
    exact mrt_avoiding_dyadic_density P _ (by
      simpa only [mul_div_assoc] using hprob (N+1) N hN)
  have hh := halasz_exceptional_dyadic_energy ({()} : Finset Unit)
    (fun _ => P) F hF hNn hT
  rw [← mrt_supported_eq_single_band] at hh
  simp only [mrt_single_band_not_typical] at hh
  change (∫ t in -T..T, ‖mrtDyadicPolynomial F N t -
    mrtDyadicPolynomial (mrtSupportedCoefficient P F) N t‖^2) ≤ _
  have hr : 0 ≤ T/(N:ℝ) := div_nonneg hT.le hN0.le
  calc
    _ ≤ 8*Real.exp 1*(T/N+2)*d := by
      simpa only [d,mul_div_assoc] using hh
    _ ≤ 16*Real.exp 1*(T/N+1)*d := by
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le hd0) hr]
    _ ≤ 16*Real.exp 1*(T/N+1)*(C*(Real.log L/L^(1/80:ℝ))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U54_1

section U54_2
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

lemma mrt_quotient_band_target :
    ∀ᶠ L : ℝ in atTop, (400*Real.log L+1)^3 ≤ Real.sqrt L/2 := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).bound
    (show (0:ℝ)<1/1600 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).eventually
    (eventually_ge_atTop (4:ℝ))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ)] with L hb hp hL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hh : 400*Real.log L+1 ≤ L^(1/6:ℝ)/2 := by linarith
  calc
    _ ≤ (L^(1/6:ℝ)/2)^3 := pow_le_pow_left₀ (by positivity) hh 3
    _ = Real.sqrt L/8 := by
      rw [div_pow,← Real.rpow_natCast,← Real.rpow_mul hL0.le,Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg L]

lemma mrt_quotient_band_dichotomy :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      400*Real.log L+1 ≤ Real.log P ∨
        Real.log (mrtBandUpper Q 2) ≤ Real.sqrt L/2 := by
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<249/500 by norm_num)).eventually
    (eventually_ge_atTop (2048:ℝ))
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hp hL hlogL
  have hL0 : 0 < L := by linarith
  intro P Q hQ hbudget
  by_cases hfirst : 400*Real.log L+1 ≤ Real.log P
  · exact Or.inl hfirst
  right
  have hnot : Real.log P < 400*Real.log L+1 := lt_of_not_ge hfirst
  have hsmall : Real.log (Real.log Q) ≤ Real.log L/1000 := by linarith
  have hQ0 : 0 < Real.log Q := by linarith
  have hq : Real.log Q ≤ L^(1/1000:ℝ) := by
    calc
      _ = Real.exp (Real.log (Real.log Q)) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp (Real.log L/1000) := Real.exp_le_exp.mpr hsmall
      _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hu : Real.log (mrtBandUpper Q 2) ≤ 1024*L^(1/500:ℝ) := by
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log Q) hq 2
    have he : (L^(1/1000:ℝ))^2=L^(1/500:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [he] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1024)
    have heq : Real.log (mrtBandUpper Q 2)=1024*(Real.log Q)^2 := by
      norm_num [mrtBandUpper]
    rw [heq]
    exact hm
  apply hu.trans
  calc
    1024*L^(1/500:ℝ) ≤ (L^(249/500:ℝ)/2)*L^(1/500:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL0.le _)
    _ = Real.sqrt L/2 := by
      rw [div_mul_eq_mul_div,← Real.rpow_add hL0,Real.sqrt_eq_rpow]
      norm_num

lemma mrt_quotient_dyadic_log {X n : ℕ} (hX : 2 ≤ X)
    (hn : ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n) :
    Real.log (X:ℝ)/2 ≤ Real.log (n:ℝ) ∧
      Real.sqrt (Real.log (X:ℝ))/2 ≤ Real.sqrt (Real.log (n:ℝ)) := by
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hnr : Real.sqrt (X:ℝ) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : 0 < (n:ℝ) := (Real.sqrt_pos.2 hX0).trans_le hnr
  have hsq : (X:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith [Real.sq_sqrt hX0.le,Real.sqrt_nonneg (X:ℝ)]
  have hl := Real.log_le_log hX0 hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hLX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hln : 0 ≤ Real.log (n:ℝ) := by linarith
  refine ⟨by linarith,?_⟩
  nlinarith [Real.sq_sqrt hLX,Real.sq_sqrt hln,
    Real.sqrt_nonneg (Real.log (X:ℝ)),Real.sqrt_nonneg (Real.log (n:ℝ))]

theorem mrt_quotient_common_final_band :
    ∀ᶠ X : ℕ in atTop, ∀ P Q : ℝ,
      1 ≤ Real.log P → 1 ≤ Real.log Q →
      Real.log Q ≤ Real.sqrt (Real.log X)/2 →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      ∃ J : ℕ, 1 ≤ J ∧
        200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) ∧
        Real.sqrt (Real.log X)/2 < Real.log (mrtBandUpper Q (J+1)) ∧
        (∀ i ∈ Icc 1 J, Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log X)/2) ∧
        ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 4*X →
          200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log n)) := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually mrt_quotient_band_target,
    hlog.eventually mrt_quotient_band_dichotomy,
    hlog.eventually (eventually_ge_atTop (2:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (4:ℕ)] with X htarget halt hL hLL hX
  change 1 ≤ Real.log (Real.log (X:ℝ)) at hLL
  intro P Q hP hQ hQU hbudget
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hLX : 0 < Real.log (X:ℝ) := by linarith
  have hlog4 : Real.log 4 ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hdouble : Real.log (4*(X:ℝ)) ≤ 2*Real.log (X:ℝ) := by
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hX0.ne']
    linarith
  have hll4 : Real.log (Real.log (4*(X:ℝ))) ≤ 2*Real.log (Real.log (X:ℝ)) := by
    have hpositive : 0 < Real.log (4*(X:ℝ)) := by
      rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hX0.ne']
      linarith [Real.log_nonneg (show (1:ℝ)≤4 by norm_num)]
    have hh := Real.log_le_log hpositive hdouble
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hLX.ne'] at hh
    linarith
  obtain ⟨J,hJ,hlo,hnext,hup⟩ := mrt_maximal_band_lower hP hQ hQU htarget
    (halt P Q hQ hbudget)
  have hlow : 200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) := by
    linarith
  refine ⟨J,hJ,hlow,hnext,hup,?_⟩
  intro n hn hnX
  obtain ⟨hln,hroot⟩ := mrt_quotient_dyadic_log (by omega : 2≤X) hn
  have hn0 : 0 < Real.log (n:ℝ) := by linarith
  have hnpos : 0 < (n:ℝ) :=
    (Real.sqrt_pos.2 hX0).trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hl4 : Real.log (n:ℝ) ≤ Real.log (4*(X:ℝ)) :=
    Real.log_le_log hnpos (by exact_mod_cast hnX)
  refine ⟨(by linarith [Real.log_le_log hn0 hl4]),?_⟩
  intro i hi
  have he := Real.exp_le_exp.mpr ((hup i hi).trans hroot)
  rwa [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _)] at he

end TwoPointCorrelations

end OAI
end U54_2

section U54_3
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem mrt_short_mean_half_rate (A : ℕ) (hA : 500000 ≤ A) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C L₀ H₀ : ℝ, 0<C ∧ 1 ≤ L₀ ∧ 1 ≤ H₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ H : ℝ, H₀ ≤ H → ∀ M : ℝ,
      Real.sqrt ((139968/(2*Real.pi)) *
        (12*(C₁*((Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))^2+
            Real.exp (-M)+Real.log L/L^(1/100:ℝ)) +
          33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)) +
          512*Real.exp 1/H^2)) +
        C₂*(Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))  ≤
      C*(Real.log (Real.log H)/Real.log H + Real.exp (-M/2)+L^(-1/700:ℝ)) := by
  obtain ⟨C,L₀,H₀,hC,hL₀,hH₀,hmean⟩ := mrt_short_mean_rate A hA C₁ C₂ hC₁ hC₂
  obtain ⟨H₁,hH₁⟩ := eventually_atTop.mp (mrt_first_kernel_square_rate A hA)
  refine ⟨2*C,L₀,max H₀ H₁,by positivity,hL₀,hH₀.trans (le_max_left _ _),?_⟩
  intro L hL H hH M
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hH0 : H₀ ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := hH₀.trans hH0
  have hHpos : 0 < H := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hm := hmean L hL H hH0 M
  have hr := (hH₁ H ((le_max_right _ _).trans hH)).2.1
  let R := Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H)
  let B := 12*(C₁*(R^2+Real.exp (-M)+Real.log L/L^(1/100:ℝ)) +
    33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
    1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H))
  have hQ : 0 ≤ minorArcFirstUpper H := by dsimp [minorArcFirstUpper]; positivity
  have hP : 0 ≤ (minorArcFirstLower A H)⁻¹ := by dsimp [minorArcFirstLower]; positivity
  have hres : 0 ≤ (mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹ := by dsimp [mrtBaseResolution]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ (139968/(2*Real.pi):ℝ) := by positivity
  have henergy : (139968/(2*Real.pi))*(B+512*Real.exp 1/H^2) ≤
      4*((139968/(2*Real.pi))*(B+128*Real.exp 1/H^2)) := by
    calc
      _ ≤ (139968/(2*Real.pi))*(B+512*Real.exp 1/H^2) +
          3*((139968/(2*Real.pi))*B) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg hK hB))
      _ = _ := by ring
  have hroot : Real.sqrt ((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2)) ≤
      2*Real.sqrt ((139968/(2*Real.pi))*(B+128*Real.exp 1/H^2)) := by
    apply (Real.sqrt_le_sqrt henergy).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hR : 0 ≤ C₂*R := mul_nonneg hC₂ hr
  change Real.sqrt ((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2))+C₂*R ≤ _
  change Real.sqrt ((139968/(2*Real.pi))*(B+128*Real.exp 1/H^2))+C₂*R ≤ _ at hm
  calc
    _ ≤ 2*(Real.sqrt ((139968/(2*Real.pi))*(B+128*Real.exp 1/H^2))+C₂*R) := by
      linarith
    _ ≤ 2*(C*(Real.log (Real.log H)/Real.log H+Real.exp (-M/2)+L^(-1/700:ℝ))) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U54_3

section U54_4
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_small_cofactor_integral (A : Finset ℕ) (B : ℕ → ℂ)
    (hB : OneBounded B) (N : ℕ) {a T θ : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) (hT : 0 ≤ T) (Q : ℝ → ℂ) (hQ : Continuous Q)
    {E : Set ℝ} (hE : MeasurableSet E) (hET : E ⊆ Set.Ioc (-T) T)
    (hcost : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ E) →
      (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
      (S.card:ℝ)*halaszSparseKernelError ((N:ℝ)/a) T ≤ (N:ℝ)/a)
    (hsmall : ∀ t ∈ E, ‖Q t‖ ≤ θ) :
    (∫ t in E, ‖Q t*mrtCofactorPolynomial A B N a t‖^2) ≤ 1190408*θ^2 := by
  have hh := mrt_set_integral_of_samples
    (fun t => ‖Q t*mrtCofactorPolynomial A B N a t‖^2)
    ((hQ.mul (mrtCofactorPolynomial_continuous A B N a)).norm.pow 2)
    (fun _ => sq_nonneg _) hE hT hET (B := 297602*θ^2) (by
      intro S hS hsep
      have hfreq : ∀ t ∈ S, |t| ≤ T := by
        intro t ht
        obtain ⟨hl,hu⟩ := hET (hS t ht)
        exact abs_le.mpr ⟨by linarith,hu⟩
      have he := halasz_sparse_cofactor_bounded A B hB N ha hx hT S hfreq hsep
        (hcost S hS hsep)
      calc
        _ ≤ ∑ t ∈ S, θ^2*‖mrtCofactorPolynomial A B N a t‖^2 := by
          apply sum_le_sum
          intro t ht
          rw [norm_mul,mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hsmall t (hS t ht)) 2) (sq_nonneg _)
        _ = θ^2*∑ t ∈ S, ‖mrtCofactorPolynomial A B N a t‖^2 := (mul_sum _ _ _).symm
        _ ≤ θ^2*297602 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = _ := by ring)
  linarith

theorem mrt_extra_small_integral :
    ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ T : ℝ, 1 < T → T ≤ Real.exp L → ∀ N : ℕ, Real.exp L ≤ N →
    ∀ B : ℕ → ℂ, OneBounded B → ∀ k ∈
      mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L),
    ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioc (-T) T →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (∀ t ∈ E, ‖mrtLogPrimePolynomial
      (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
        (mrtExtraPrimeResolution L) k t‖ ≤ L^(-100:ℝ)) →
    (∫ t in E, ‖mrtLogPrimePolynomial
      (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
        (mrtExtraPrimeResolution L) k t *
      mrtCofactorPolynomial (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
        B N (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) t‖^2) ≤
      1190408*(L^(-100:ℝ))^2 := by
  filter_upwards [mrt_no_small_card_at_scale,halasz_sparse_sample_cost,
    mrt_extra_band_geometry,Filter.eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1000:ℝ))]
    with L hcard hcost hg hL hlog
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU N hN B hB k hk
    E hE hET hno hsmall
  let A := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let H := mrtExtraPrimeResolution L
  let a := mrtPrimeLogLower H k
  have hL0 : 0 ≤ L := by linarith
  have hH : 0 < H := by change 0 < mrtExtraPrimeResolution L; linarith [hg.1]
  have ha : 1 ≤ a := mrt_prime_log_lower_one hH k
  have ha0 : 0 < a := by linarith
  have haU : a ≤ Real.exp (L/Real.log L) := by
    exact mrt_prime_log_lower_le_upper hH (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2
  have hM := halasz_extra_cofactor_length hL0 hlog ha0 haU hN
  have hM2 : 2 ≤ (N:ℝ)/a := by
    have hh := Real.add_one_le_exp ((999/1000:ℝ)*L)
    linarith
  apply mrt_small_cofactor_integral A B hB N ha hM2 (by linarith : 0 ≤ T)
    (mrtLogPrimePolynomial A F H k) (mrt_log_prime_polynomial_continuous A F H k) hE hET
  · intro S hS hsep
    have hfreq : ∀ t ∈ S, |t| ≤ T := by
      intro t ht
      obtain ⟨hl,hu⟩ := hET (hS t ht)
      exact abs_le.mpr ⟨by linarith,hu⟩
    have hc := hcard V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi T hT hTU
      S hfreq hsep (fun t ht => hno t (hS t ht))
    exact hcost ((N:ℝ)/a) T S.card hM (by linarith) hTU (Nat.cast_nonneg _) hc
  · exact hsmall

end TwoPointCorrelations

end OAI
end U54_4

section U54_5
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtExtraCoarsePolynomial {ι : Type*} (L : ℝ)
    (J : Finset ι) (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  let A := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let H := mrtExtraPrimeResolution L
  ∑ k ∈ mrtLogBins H (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L),
    mrtLogPrimePolynomial A F H k t *
      mrtCofactorPolynomial A (mrtTypicalCoefficient J P F) N (mrtPrimeLogLower H k) t

lemma mrt_extra_coarse_continuous {ι : Type*} (L : ℝ) (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ) :
    Continuous (mrtExtraCoarsePolynomial L J P F N) := by
  apply continuous_finsetSum
  intro k _
  exact (mrt_log_prime_polynomial_continuous _ _ _ _).mul
    (mrtCofactorPolynomial_continuous _ _ _ _)

theorem mrt_extra_factorization_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in Filter.atTop, ∀ {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ),
      (∀ j ∈ J, ∀ p ∈ P j, p.Prime) →
      (∀ j ∈ J, ∀ p ∈ P j, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ T : ℝ, 0 < T →
      (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t -
        mrtExtraCoarsePolynomial L J P F N t‖^2) ≤
        C*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
  obtain ⟨C,hC,hmissing⟩ := mrt_extra_missing_energy
  refine ⟨2*C+16896*Real.exp 1,by positivity,?_⟩
  filter_upwards [hmissing,mrt_extra_band_geometry,mrt_extra_band_disjoint,
    Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hmissing hg hdis hL hlog
  intro ι J P hp hmax F hF hFb N hN T hT
  let A := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let H := mrtExtraPrimeResolution L
  let B := mrtTypicalCoefficient J P F
  let K := mrtLogBins H (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  have hB : OneBounded B := mrtTypicalCoefficient_oneBounded J P F hFb
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hL0 : 0 < L := by linarith
  have hH : 2 ≤ H := hg.1
  have hH0 : 0 < H := by linarith
  have hA : ∀ p ∈ A, p.Prime := fun _ hp => mrtPrimeBand_prime hp
  have hAout : Disjoint A (J.biUnion P) := by
    apply Disjoint.symm
    apply hdis
    intro p hp'
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp'
    exact hmax j hj p hpj
  have hrange : ∀ p ∈ A, mrtExtraPrimeLower L ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtExtraPrimeUpper L := by
    intro p hp'
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp'
    exact ⟨hh.1.le,hh.2⟩
  have hd := mrt_log_bin_prime_data A hH (Real.exp_pos _) hA hrange
  have hw := mrt_prime_log_width hH
  have hm := mrt_extra_prime_mean_square J P hp A hA hAout K (mrtPrimeLogBin H)
    hd.1 (mrtPrimeLogLower H) hNn hw.1 hw.2.1 hd.2 F hF hFb hT
  change (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtSupportedCoefficient A B) N t -
    mrtExtraCoarsePolynomial L J P F N t‖^2) ≤ _ at hm
  have hHP : H ≤ mrtExtraPrimeLower L := by
    calc
      H ≤ Real.sqrt L := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ Real.exp (Real.sqrt L) := by linarith [Real.add_one_le_exp (Real.sqrt L)]
      _ ≤ mrtExtraPrimeLower L := hg.2.1.le
  have herr := mrt_prime_extraction_error A hH hHP (fun p hp' => (hrange p hp').1)
  have hs : (∑ p ∈ A, 1/(p:ℝ)^2)+(∑ p ∈ A, 1/(p:ℝ)^2)^2+
      (Real.exp (1/H)-1) ≤ 6/H := by linarith [hw.2.2]
  have hnorm : 1/H ≤ Real.log L/L^(1/80:ℝ) := by
    change 1/H ≤ Real.log L/H
    exact div_le_div_of_nonneg_right hlog hH0.le
  have hfactor : 0 ≤ 1408*Real.exp 1*(T/(N:ℝ)+1) := by positivity
  have hm' : (∫ t in -T..T, ‖mrtDyadicPolynomial (mrtSupportedCoefficient A B) N t -
      mrtExtraCoarsePolynomial L J P F N t‖^2) ≤
        (8448*Real.exp 1)*(T/N+1)*(Real.log L/L^(1/80:ℝ)) := by
    apply hm.trans
    calc
      _ ≤ 1408*Real.exp 1*(T/(N:ℝ)+1)*(6/H) :=
        mul_le_mul_of_nonneg_left hs hfactor
      _ = (8448*Real.exp 1)*(T/N+1)*(1/H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hm'':= hmissing B hB N hN T hT
  have hD : Continuous (mrtDyadicPolynomial B N) := mrtExponentialPolynomial_continuous _ _ _
  have hS : Continuous (mrtDyadicPolynomial (mrtSupportedCoefficient A B) N) :=
    mrtExponentialPolynomial_continuous _ _ _
  have hG := mrt_extra_coarse_continuous L J P F N
  have hh := mrt_restricted_energy_split
    (fun t => mrtDyadicPolynomial B N t-mrtExtraCoarsePolynomial L J P F N t)
    (fun t => mrtDyadicPolynomial (mrtSupportedCoefficient A B) N t-
      mrtExtraCoarsePolynomial L J P F N t)
    (hD.sub hG) (hS.sub hG) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t : ℝ) :
      (mrtDyadicPolynomial B N t-mrtExtraCoarsePolynomial L J P F N t)-
      (mrtDyadicPolynomial (mrtSupportedCoefficient A B) N t-
        mrtExtraCoarsePolynomial L J P F N t) =
      mrtDyadicPolynomial B N t-mrtDyadicPolynomial (mrtSupportedCoefficient A B) N t := by ring
  simp only [he,← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hh
  apply hh.trans
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hm'' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2))
  convert hsum using 1
  ring

end TwoPointCorrelations

end OAI
end U54_5

section U54_6
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

private lemma mrt_working_prime_parameters_aux (K : ℕ) (hK : K = 500000) :
    ∀ᶠ W : ℝ in atTop, 2 ≤ W ∧ ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      let P := W^K
      let Q := (majorArcWorkingLength H W:ℝ)/W^3
      2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ mrtBaseResolution P Q (1/100) ∧
        2 ≤ mrtBaseResolution P Q (1/100) := by
  filter_upwards [major_arc_working_length_power (K + 3),eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))]
    with W hpower hW hlog
  refine ⟨hW,?_⟩
  intro H hH hLH hWH
  let P := W^K
  let Q := (majorArcWorkingLength H W:ℝ)/W^3
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hlarge := hpower H hH hLH hWH
  have hK0 : K ≠ 0 := by omega
  have hP : 2 ≤ P := hW.trans (le_self_pow₀ hW1 hK0)
  have hPQ : P ≤ Q := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    change W^K*W^3 ≤ (majorArcWorkingLength H W:ℝ)
    simpa only [← pow_add] using hlarge
  have hLP : 2 ≤ Real.log P := by
    change 2 ≤ Real.log (W^K)
    rw [Real.log_pow, hK]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hP0 : (0 : ℝ) < P := by linarith only [hP]
  have hLQ : 1 ≤ Real.log Q := by
    have hlogPQ : Real.log P ≤ Real.log Q := Real.log_le_log hP0 hPQ
    linarith only [hLP, hlogPQ]
  have hQ : 1 < Q := by linarith only [hP, hPQ]
  have hQH : Q ≤ (majorArcWorkingLength H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  have hbudget := major_arc_working_band_budget K (by omega) hlog hW0 hQ hQH
  have hres := major_arc_working_band_resolution K (by omega) hW1 hQ hQH
  exact ⟨hP,hPQ,hLP,hLQ,hbudget,hres,
    (hW.trans (le_self_pow₀ hW1 (by decide))).trans hres⟩

theorem mrt_working_prime_parameters :
    ∀ᶠ W : ℝ in atTop, 2 ≤ W ∧ ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      let P := W^(500000:ℕ)
      let Q := (majorArcWorkingLength H W:ℝ)/W^3
      2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ mrtBaseResolution P Q (1/100) ∧
        2 ≤ mrtBaseResolution P Q (1/100) :=
  mrt_working_prime_parameters_aux 500000 rfl

theorem mrt_working_outer_parameters :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 2 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) → ∀ H : ℕ,
      let Q := (majorArcWorkingLength H W:ℝ)/W^3
      0 < Q → Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧
        2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<623/1250 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hlog.eventually hp,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    mrt_working_length_add_two_below_sqrt] with X hp hL hlength
  change 2 ≤ (Real.log (X:ℝ))^(623/1250:ℝ) at hp
  intro W hW hWX H
  dsimp only
  intro hQ
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hroot : W^(1/5:ℝ) ≤ Real.sqrt (Real.log X)/2 := by
    have he : (Real.log (X:ℝ))^(1/625:ℝ)*
        (Real.log (X:ℝ))^(623/1250:ℝ)=Real.sqrt (Real.log X) := by
      rw [← Real.rpow_add hL0,Real.sqrt_eq_rpow]
      norm_num
    have hm := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg hL0.le (1/625))
    rw [he] at hm
    have hw : W^(1/5:ℝ) ≤ (Real.log (X:ℝ))^(1/625:ℝ) := by
      calc
        _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^(1/5:ℝ) :=
          Real.rpow_le_rpow hW0.le hWX (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hL0.le]; norm_num
    linarith
  have hQH : (majorArcWorkingLength H W:ℝ)/W^3 ≤ (majorArcWorkingLength H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  constructor
  · have hh := Real.log_le_log hQ
      (hQH.trans (major_arc_working_length_exp_upper H hW0.le))
    rw [Real.log_exp] at hh
    exact hh.trans hroot
  · have hW3 : (2:ℝ) ≤ W^3 := hW.trans (le_self_pow₀ hW1 (by decide))
    have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg (majorArcWorkingLength H W))
      (by norm_num : (0:ℝ)<2) hW3
    have hc : (majorArcWorkingLength H W:ℝ)+2 ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
      exact_mod_cast hlength W hW1 hWX H
    linarith

theorem mrt_working_parameters :
    ∃ W₀ : ℝ, ∃ X₀ : ℕ, ∀ W : ℝ, W₀ ≤ W →
    ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
    ∀ X : ℕ, X₀ ≤ X → W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      let P := W^(500000:ℕ)
      let Q := (majorArcWorkingLength H W:ℝ)/W^3
      (2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ mrtBaseResolution P Q (1/100) ∧ 2 ≤ mrtBaseResolution P Q (1/100)) ∧
      (Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧ 2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ)) ∧
      ∃ J : ℕ, 1 ≤ J ∧
        200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) ∧
        Real.sqrt (Real.log X)/2 < Real.log (mrtBandUpper Q (J+1)) ∧
        (∀ i ∈ Icc 1 J, Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log X)/2) ∧
        ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 4*X →
          200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log n)) := by
  obtain ⟨W₀,hW₀⟩ := Filter.eventually_atTop.mp mrt_working_prime_parameters
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp
    (mrt_working_outer_parameters.and mrt_quotient_common_final_band)
  refine ⟨W₀,X₀,?_⟩
  intro W hW H hH hLH hWH X hX hWX
  have hw := hW₀ W hW
  have hb := hw.2 H hH hLH hWH
  let P := W^(500000:ℕ)
  let Q := (majorArcWorkingLength H W:ℝ)/W^3
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (hb.1.trans hb.2.1)
  have hx := hX₀ X hX
  have ho := hx.1 W hw.1 hWX H hQ
  refine ⟨hb,ho,?_⟩
  exact hx.2 P Q ((show (1:ℝ)≤2 by norm_num).trans hb.2.2.1)
    hb.2.2.2.1 ho.1 hb.2.2.2.2.1

end TwoPointCorrelations

end OAI
end U54_6

section U54_7
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem mrt_short_mean_quarter_rate (A : ℕ) (hA : 500000 ≤ A) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C L₀ H₀ : ℝ, 0<C ∧ 1 ≤ L₀ ∧ 1 ≤ H₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ H : ℝ, H₀ ≤ H → ∀ M : ℝ,
      Real.sqrt ((139968/(2*Real.pi)) *
        (12*(C₁*((Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))^2+
            Real.exp (-M)+Real.log L/L^(1/100:ℝ)) +
          33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
          1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
            (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H)) +
          2048*Real.exp 1/H^2)) +
        C₂*(Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H))  ≤
      C*(Real.log (Real.log H)/Real.log H + Real.exp (-M/2)+L^(-1/700:ℝ)) := by
  obtain ⟨C,L₀,H₀,hC,hL₀,hH₀,hmean⟩ := mrt_short_mean_half_rate A hA C₁ C₂ hC₁ hC₂
  obtain ⟨H₁,hH₁⟩ := eventually_atTop.mp (mrt_first_kernel_square_rate A hA)
  refine ⟨2*C,L₀,max H₀ H₁,by positivity,hL₀,hH₀.trans (le_max_left _ _),?_⟩
  intro L hL H hH M
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hH0 : H₀ ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := hH₀.trans hH0
  have hHpos : 0 < H := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hm := hmean L hL H hH0 M
  have hr := (hH₁ H ((le_max_right _ _).trans hH)).2.1
  let R := Real.log (minorArcFirstLower A H)/Real.log (minorArcFirstUpper H)
  let B := 12*(C₁*(R^2+Real.exp (-M)+Real.log L/L^(1/100:ℝ)) +
    33792*Real.exp 1*(mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹ + 2*(minorArcFirstLower A H)⁻¹ +
    1024*Real.exp 2*(mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹*(1+minorArcFirstUpper H/H))
  have hQ : 0 ≤ minorArcFirstUpper H := by dsimp [minorArcFirstUpper]; positivity
  have hP : 0 ≤ (minorArcFirstLower A H)⁻¹ := by dsimp [minorArcFirstLower]; positivity
  have hres : 0 ≤ (mrtBaseResolution (minorArcFirstLower A H)
      (minorArcFirstUpper H) (1/100))⁻¹ := by dsimp [mrtBaseResolution]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ (139968/(2*Real.pi):ℝ) := by positivity
  have henergy : (139968/(2*Real.pi))*(B+2048*Real.exp 1/H^2) ≤
      4*((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2)) := by
    calc
      _ ≤ (139968/(2*Real.pi))*(B+2048*Real.exp 1/H^2) +
          3*((139968/(2*Real.pi))*B) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg hK hB))
      _ = _ := by ring
  have hroot : Real.sqrt ((139968/(2*Real.pi))*(B+2048*Real.exp 1/H^2)) ≤
      2*Real.sqrt ((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2)) := by
    apply (Real.sqrt_le_sqrt henergy).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hR : 0 ≤ C₂*R := mul_nonneg hC₂ hr
  change Real.sqrt ((139968/(2*Real.pi))*(B+2048*Real.exp 1/H^2))+C₂*R ≤ _
  change Real.sqrt ((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2))+C₂*R ≤ _ at hm
  calc
    _ ≤ 2*(Real.sqrt ((139968/(2*Real.pi))*(B+512*Real.exp 1/H^2))+C₂*R) := by
      linarith
    _ ≤ 2*(C*(Real.log (Real.log H)/Real.log H+Real.exp (-M/2)+L^(-1/700:ℝ))) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U54_7

section U54_8
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_product_energy_split (Q R : ℝ → ℂ) (hQ : Continuous Q) (hR : Continuous R)
    {T θ A B : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T)
    (hsmall : (∫ t in E \ {t | θ ≤ ‖Q t‖}, ‖Q t*R t‖^2) ≤ A)
    (hlarge : (∫ t in E ∩ {t | θ ≤ ‖Q t‖}, ‖Q t*R t‖^2) ≤ B) :
    (∫ t in E, ‖Q t*R t‖^2) ≤ A+B := by
  have hset : MeasurableSet {t | θ ≤ ‖Q t‖} :=
    (isClosed_le continuous_const hQ.norm).measurableSet
  have hi := mrt_continuous_square_integrable (hQ.mul hR) hT hET
  have he := integral_inter_add_sdiff hset hi
  simp only [Pi.mul_apply] at he
  linarith

lemma mrt_bin_sum_energy {ι : Type*} (K : Finset ι) (G : ι → ℝ → ℂ)
    (hG : ∀ k ∈ K, Continuous (G k)) {T : ℝ} (hT : 0 ≤ T)
    {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖∑ k ∈ K, G k t‖^2) ≤
      (K.card:ℝ)*∑ k ∈ K, (∫ t in E, ‖G k t‖^2) := by
  have hh := mrt_restricted_product_sum_energy_local K (fun _ _ => (1:ℂ)) G hG
    (fun _ => (1:ℝ)) hT hET (by intros; simp)
  simpa only [one_mul,one_pow] using hh

lemma mrt_extra_small_bin_cost {L : ℝ} (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) :
    (((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L)).card:ℝ)^2)*(L^(-100:ℝ))^2 ≤ 4*L^(-1/80:ℝ) := by
  have hL0 : 0 < L := by linarith
  have hH : mrtExtraPrimeResolution L ≤ L := by
    exact (Real.rpow_le_rpow_of_exponent_le hL (show (1/80:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one L)
  have hc := mrt_extra_bin_card hL hlog
  have hratio : L/Real.log L ≤ L := div_le_self hL0.le hlog
  have hcard : ((mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L)).card:ℝ) ≤ 2*L^2 := by
    calc
      _ ≤ 2*mrtExtraPrimeResolution L*(L/Real.log L) := by simpa only [mul_div_assoc] using hc
      _ ≤ 2*L*L := mul_le_mul (by linarith) hratio (by positivity) (by positivity)
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg (L^(-100:ℝ)))
  have he : (2*L^2)^2*(L^(-100:ℝ))^2 = 4*L^(-196:ℝ) := by
    have hpow : (L^(-100:ℝ))^2 = L^(-200:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [show (2*L^2)^2=4*L^4 by ring]
    rw [hpow]
    rw [show L^(4:ℕ)=L^(4:ℝ) from (Real.rpow_natCast L 4).symm]
    rw [mul_assoc,← Real.rpow_add hL0]
    norm_num
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (show (-196:ℝ) ≤ -1/80 by norm_num))
    (by norm_num))

theorem mrt_extra_coarse_energy {ι : Type*} {L T C₀ C₁ : ℝ}
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hT : 0 ≤ T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (J : Finset ι) (P : ι → Finset ℕ) (F : ℕ → ℂ) (N : ℕ)
    {E : Set ℝ} (hET : E ⊆ Set.Ioc (-T) T)
    (hlow : ∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L), L^(79/80:ℝ) ≤ Real.log (mrtPrimeLogLower (mrtExtraPrimeResolution L) k))
    (hbin : ∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
      (mrtExtraPrimeUpper L),
      (∫ t in E, ‖mrtLogPrimePolynomial
        (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
          (mrtExtraPrimeResolution L) k t *
        mrtCofactorPolynomial (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
          (mrtTypicalCoefficient J P F) N (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) t‖^2) ≤
        C₀*(L^(-100:ℝ))^2 + C₁*(L^(-1/40:ℝ))^2 /
          (mrtExtraPrimeResolution L*(Real.log (mrtPrimeLogLower (mrtExtraPrimeResolution L) k))^2)) :
    (∫ t in E, ‖mrtExtraCoarsePolynomial L J P F N t‖^2) ≤
      (4*C₀+4*C₁)*L^(-1/80:ℝ) := by
  let K := mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let A := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let H := mrtExtraPrimeResolution L
  let G := fun k t => mrtLogPrimePolynomial A F H k t *
    mrtCofactorPolynomial A (mrtTypicalCoefficient J P F) N (mrtPrimeLogLower H k) t
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := Real.rpow_pos_of_pos hL0 _
  have hg := mrt_bin_sum_energy K G (fun k _ =>
    (mrt_log_prime_polynomial_continuous _ _ _ _).mul
      (mrtCofactorPolynomial_continuous _ _ _ _)) hT hET
  change (∫ t in E, ‖mrtExtraCoarsePolynomial L J P F N t‖^2) ≤ _ at hg
  have hb : ∀ k ∈ K, (∫ t in E, ‖G k t‖^2) ≤
      C₀*(L^(-100:ℝ))^2 + C₁*(L^(-1/40:ℝ))^2/(H*(L^(79/80:ℝ))^2) := by
    intro k hk
    apply (hbin k hk).trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hH0.le
    exact pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) (hlow k hk) 2
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum hb) (Nat.cast_nonneg K.card)
  have hs := mrt_extra_small_bin_cost hL hlog
  have hl := mrt_extra_bin_saved_cost hL hlog
  have hcs := mul_le_mul_of_nonneg_left hs hC₀
  have hcl := mul_le_mul_of_nonneg_left hl hC₁
  calc
    _ ≤ (K.card:ℝ)*∑ k ∈ K, (∫ t in E, ‖G k t‖^2) := hg
    _ ≤ (K.card:ℝ)*∑ _k ∈ K,
        (C₀*(L^(-100:ℝ))^2+C₁*(L^(-1/40:ℝ))^2/(H*(L^(79/80:ℝ))^2)) := hsum
    _ = C₀*((K.card:ℝ)^2*(L^(-100:ℝ))^2)+
        C₁*((L^(-1/40:ℝ))^2*((K.card:ℝ)^2/(H*(L^(79/80:ℝ))^2))) := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ C₀*(4*L^(-1/80:ℝ))+C₁*(4*L^(-1/80:ℝ)) := add_le_add hcs hcl
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U54_8

section U54_9
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical

theorem mrt_actual_band_interval_density :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (P Q : ℝ) (J : ℕ), 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
        Real.exp (Real.sqrt (Real.log (X:ℝ))/2)) →
      ∀ (A N : ℕ) [NeZero N], X ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
          (A+n.val)) ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C,hC,hd⟩ := mrt_typical_density
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [hlog.eventually hd,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X hd hL hX
  intro P Q J hP hPQ hQ hu A N _ hXN
  have hXp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hu' : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
      Real.exp ((Real.log (X:ℝ))^(99/100:ℝ)) := by
    intro j hj
    apply (hu j hj).trans (Real.exp_le_exp.mpr ?_)
    exact (by nlinarith [Real.sqrt_nonneg (Real.log (X:ℝ))] :
      Real.sqrt (Real.log (X:ℝ))/2 ≤ Real.sqrt (Real.log (X:ℝ))).trans
      (mrt_common_density_power hL)
  have hsize : (1/2:ℝ)*Real.exp ((Real.log (X:ℝ))^(199/200:ℝ)) ≤ N := by
    calc
      _ ≤ Real.exp ((Real.log (X:ℝ))^(199/200:ℝ)) := by
        nlinarith [Real.exp_pos ((Real.log (X:ℝ))^(199/200:ℝ))]
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hL (by norm_num))
      _ = (X:ℝ) := Real.exp_log hXp
      _ ≤ N := by exact_mod_cast hXN
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have heq (n:ℕ) : mrtTypical univ
      (fun j : {j:ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) n ↔
      mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hd P Q J hP hPQ hQ hu' A N hsize
  change (uniformFiniteLaw (Fin N)).probability
    (fun n => ¬mrtTypical univ
      (fun j : {j:ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) (A+n.val)) ≤ _ at hp
  simpa only [heq] using hp

theorem mrt_working_interval_density :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
      ∀ W : ℝ, W₀ ≤ W → ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      ∀ X : ℕ, X₀ ≤ X → ∀ J : ℕ,
      let P := W^(500000:ℕ)
      let Q := (majorArcWorkingLength H W:ℝ)/W^3
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
        Real.exp (Real.sqrt (Real.log (X:ℝ))/2)) →
      ∀ (A N : ℕ) [NeZero N], X ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
          (A+n.val)) ≤ C*majorArcWorkingError W := by
  obtain ⟨C,hC,hd⟩ := mrt_actual_band_interval_density
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp hd
  have hw := (mrt_working_prime_parameters.and
    ((major_arc_working_length_power 6).and major_arc_working_cap_log))
  obtain ⟨W₀,hW₀⟩ := Filter.eventually_atTop.mp hw
  refine ⟨C*(8*500000),by positivity,W₀,X₀,?_⟩
  intro W hW H hH hLH hWH X hX J
  dsimp only
  intro hu A N _ hXN
  have hw := hW₀ W hW
  have hp := hw.1.2 H hH hLH hWH
  have hb := major_arc_working_band_density 500000 hw.1.1 hLH hWH
    (hw.2.1 H hH hLH hWH) hw.2.2
  have hd := hX₀ X hX (W^(500000:ℕ))
    ((majorArcWorkingLength H W:ℝ)/W^3) J hp.1 hp.2.1 hp.2.2.2.1 hu A N hXN
  calc
    _ ≤ C*Real.log (W^(500000:ℕ))/
        Real.log ((majorArcWorkingLength H W:ℝ)/W^3) := hd
    _ = C*(Real.log (W^(500000:ℕ))/
        Real.log ((majorArcWorkingLength H W:ℝ)/W^3)) := by ring
    _ ≤ C*(8*(500000:ℝ)*majorArcWorkingError W) :=
      mul_le_mul_of_nonneg_left hb hC.le
    _ = _ := by ring

end TwoPointCorrelations

end OAI
end U54_9

section U54_10
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_no_small_coarse_energy (hprime : HalaszPrimeSparseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), OneBounded F →
    ∀ J j : ℕ, j < J → ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), p.Prime) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ E : Set ℝ,
    MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
        (mrtExtraPrimeUpper L), ∀ t ∈ E,
      L^(-100:ℝ) ≤ ‖mrtLogPrimePolynomial
        (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
          (mrtExtraPrimeResolution L) k t‖ →
      ‖mrtCofactorPolynomial (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
        (mrtTypicalCoefficient (Icc 1 J) V F) N
        (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) t‖ ≤ 2*L^(-1/40:ℝ)) →
    (∫ t in E, ‖mrtExtraCoarsePolynomial L (Icc 1 J) V F N t‖^2) ≤ C*L^(-1/80:ℝ) := by
  obtain ⟨C,B₀,hC,hB₀,hlarge⟩ := hprime.large_prime_product_energy
  refine ⟨4*1190408+4*(4*C),by positivity,?_⟩
  filter_upwards [hlarge,mrt_extra_small_integral,mrt_extra_band_geometry,
    (tendsto_rpow_atTop (show (0:ℝ)<1/80 by norm_num)).eventually
      (Filter.eventually_ge_atTop B₀),
    Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hlarge hsmall hg hHlarge hL hlog
  intro V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi N hN E hE hET hno hpoint
  let A := mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  let H := mrtExtraPrimeResolution L
  let B := mrtTypicalCoefficient (Icc 1 J) V F
  let K := mrtLogBins H (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)
  have hL0 : 0 < L := by linarith
  have hH : 2 ≤ H := hg.1
  have hH0 : 0 < H := by linarith
  have hB : OneBounded B := mrtTypicalCoefficient_oneBounded _ _ _ hF
  have hT : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL0
  apply mrt_extra_coarse_energy hL hlog (Real.exp_pos L).le
    (by norm_num : (0:ℝ) ≤ 1190408) (show 0 ≤ 4*C by positivity) (Icc 1 J) V F N hET
    (fun k hk => (hg.2.2.2.2 k hk).2.1)
  intro k hk
  let Y := mrtPrimeLogLower H k
  let Qk := mrtLogPrimePolynomial A F H k
  let Rk := mrtCofactorPolynomial A B N Y
  let D := {t | L^(-100:ℝ) ≤ ‖Qk t‖}
  have hQc : Continuous Qk := mrt_log_prime_polynomial_continuous _ _ _ _
  have hRc : Continuous Rk := mrtCofactorPolynomial_continuous _ _ _ _
  have hD : MeasurableSet D := (isClosed_le continuous_const hQc.norm).measurableSet
  have hS : (∫ t in E \ D, ‖Qk t*Rk t‖^2) ≤ 1190408*(L^(-100:ℝ))^2 := by
    apply hsmall V F hF J j hj P Q hP hPQ hQ hres hp hrange hlo hhi
      (Real.exp L) hT le_rfl N hN B hB k hk (E \ D) (hE.diff hD)
      (fun t ht => hET ht.1) (fun t ht => hno t ht.1)
    intro t ht
    exact (lt_of_not_ge ht.2).le
  have hY := hg.2.2.2.2 k hk
  have hY0 : 0 < Y := by change 0 < mrtPrimeLogLower H k; exact lt_trans zero_lt_one hY.1
  have hlogY : 1 ≤ Real.log Y :=
    (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 79/80)).trans hY.2.1
  have hY2 : 2 ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY0]
  have hHY : H^2 ≤ Y := by
    have he : H^2=L^(1/40:ℝ) := by
      change (L^(1/80:ℝ))^2=L^(1/40:ℝ)
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [he]
    calc
      _ ≤ L^(79/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ Real.log Y := hY.2.1
      _ ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY0]
  have hdata (p : ℕ) (hp' : p ∈ A.filter (fun p => mrtPrimeLogBin H p=k)) :
      p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y := by
    have hpp := mrtPrimeBand_prime (mem_filter.mp hp').1
    have hh := mrt_prime_log_bin_bounds hH0 hpp.one_lt.le
    rw [(mem_filter.mp hp').2] at hh
    refine ⟨hpp,hh.1,hh.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mrt_prime_log_width hH).2.1 hY0.le
  have hwindow (p : ℕ) (hp' : p ∈ A.filter (fun p => mrtPrimeLogBin H p=k)) :
      Real.log Y ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log Y+1/H := by
    have hpp := (hdata p hp').1
    have hh := mrt_prime_log_bin_bounds hH0 hpp.one_lt.le
    rw [(mem_filter.mp hp').2] at hh
    refine ⟨Real.log_le_log hY0 hh.1,?_⟩
    have hu := Real.log_le_log (by exact_mod_cast hpp.pos) hh.2
    change Real.log (p:ℝ) ≤ Real.log (Real.exp (1/H)*Y) at hu
    simpa only [Real.log_mul (Real.exp_ne_zero _) hY0.ne',Real.log_exp,add_comm] using hu
  have hG := hlarge H Y hHlarge hY2 hHY hY.2.1 hY.2.2 hlogY
    (A.filter (fun p => mrtPrimeLogBin H p=k)) F hdata hwindow hF
    A B N Y (2*L^(-1/40:ℝ)) (by positivity) E hE hET (hpoint k hk)
  have hh := mrt_product_energy_split Qk Rk hQc hRc (Real.exp_pos L).le hET hS hG
  convert hh using 1
  ring

end TwoPointCorrelations

end OAI
end U54_10

section U54_11
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_no_small_energy_sharp (hprime : HalaszPrimeSparseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), Multiplicative F → OneBounded F →
    ∀ J j : ℕ, j < J →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime) →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ E : Set ℝ,
    MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
        (mrtExtraPrimeUpper L), ∀ t ∈ E,
      L^(-100:ℝ) ≤ ‖mrtLogPrimePolynomial
        (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
          (mrtExtraPrimeResolution L) k t‖ →
      ‖mrtCofactorPolynomial (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
        (mrtTypicalCoefficient (Icc 1 J) V F) N
        (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) t‖ ≤ 2*L^(-1/40:ℝ)) →
    (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2) ≤
      C*Real.log L/L^(1/80:ℝ) := by
  obtain ⟨C₀,hC₀,hcoarse⟩ := mrt_no_small_coarse_energy hprime
  obtain ⟨C₁,hC₁,hfactor⟩ := mrt_extra_factorization_energy
  refine ⟨2*C₀+4*C₁,by positivity,?_⟩
  filter_upwards [hcoarse,hfactor,Filter.eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with L hcoarse hfactor hL hlog
  intro V F hF hFb J j hj hp hmax P Q hP hPQ hQ hres hrange hlo hhi N hN E hE hET hno hpoint
  have hmem : j+1 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := hcoarse V F hFb J j hj P Q hP hPQ hQ hres (hp (j+1) hmem)
    hrange hlo hhi N hN E hE hET hno hpoint
  have hf := hfactor (Icc 1 J) V hp hmax F hF hFb N hN (Real.exp L) (Real.exp_pos L)
  have hN0 : (0:ℝ) < N := (Real.exp_pos L).trans_le hN
  have hratio : Real.exp L/(N:ℝ)+1 ≤ 2 := by
    have hh := (div_le_one hN0).mpr hN
    linarith
  have hL0 : 0 < L := by linarith
  have hd : 0 ≤ Real.log L/L^(1/80:ℝ) := by positivity
  have hf' : (∫ t in -Real.exp L..Real.exp L,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t-
        mrtExtraCoarsePolynomial L (Icc 1 J) V F N t‖^2) ≤
      2*C₁*(Real.log L/L^(1/80:ℝ)) := by
    apply hf.trans
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio hC₁.le) hd
    convert hh using 1
    ring
  have hpower : L^(-1/80:ℝ) ≤ Real.log L/L^(1/80:ℝ) := by
    calc
      _ ≤ L^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = 1/L^(1/80:ℝ) := by
        rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg hL0.le]
        simp only [one_div]
      _ ≤ _ := div_le_div_of_nonneg_right hlog (by positivity)
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hpower hC₀.le)
  have hs := mrt_restricted_energy_split
    (mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N)
    (mrtExtraCoarsePolynomial L (Icc 1 J) V F N)
    (mrtExponentialPolynomial_continuous _ _ _)
    (mrt_extra_coarse_continuous _ _ _ _ _) (Real.exp_pos L).le hET
  apply hs.trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2))
  convert hh using 1
  ring

lemma mrt_sharp_log_error_le {L : ℝ} (hL : 1 ≤ L) :
    Real.log L/L^(1/80:ℝ) ≤ Real.log L/L^(1/100:ℝ) := by
  apply div_le_div_of_nonneg_left (Real.log_nonneg hL)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _)
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem mrt_no_small_energy (hprime : HalaszPrimeSparseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ (V : ℕ → Finset ℕ) (F : ℕ → ℂ), Multiplicative F → OneBounded F →
    ∀ J j : ℕ, j < J →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime) →
    (∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L)) →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
    2 ≤ mrtBaseResolution P Q (1/100) →
    (∀ p ∈ V (j+1), mrtBandLower P Q (j+1) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ mrtBandUpper Q (j+1)) →
    200*Real.log L+1 ≤ Real.log (mrtBandLower P Q (j+1)) →
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.sqrt L →
    ∀ N : ℕ, Real.exp L ≤ N → ∀ E : Set ℝ,
    MeasurableSet E → E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) →
    (∀ t ∈ E, t ∈ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
      (mrtLogFamilyPolynomial V F P Q (1/100))
      (mrtLogFamilyThreshold P Q (1/100)) J) →
    (∀ k ∈ mrtLogBins (mrtExtraPrimeResolution L) (mrtExtraPrimeLower L)
        (mrtExtraPrimeUpper L), ∀ t ∈ E,
      L^(-100:ℝ) ≤ ‖mrtLogPrimePolynomial
        (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L)) F
          (mrtExtraPrimeResolution L) k t‖ →
      ‖mrtCofactorPolynomial (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
        (mrtTypicalCoefficient (Icc 1 J) V F) N
        (mrtPrimeLogLower (mrtExtraPrimeResolution L) k) t‖ ≤ 2*L^(-1/40:ℝ)) →
    (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J) V F) N t‖^2) ≤
      C*Real.log L/L^(1/100:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := mrt_no_small_energy_sharp hprime
  refine ⟨C,hC,?_⟩
  filter_upwards [henergy,Filter.eventually_ge_atTop (1:ℝ)] with L henergy hL
  intro V F hF hFb J j hj hp hmax P Q hP hPQ hQ hres hrange hlo hhi N hN E hE hET hno hpoint
  apply (henergy V F hF hFb J j hj hp hmax P Q hP hPQ hQ hres hrange hlo hhi
    N hN E hE hET hno hpoint).trans
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (mrt_sharp_log_error_le hL) hC.le

end TwoPointCorrelations

end OAI
end U54_11

section U54_12
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtNoSmallOffCenter (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) (τ : ℝ) : Set ℝ :=
  (Set.Ioc (-(N:ℝ)) N ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
    (mrtLogFamilyPolynomial
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (mrtLogFamilyThreshold P Q (1/100)) J) ∩
    {t | (Real.log N)^(1/16:ℝ) ≤ |t-τ|}

lemma mrt_no_small_off_center_measurable (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) (τ : ℝ) :
    MeasurableSet (mrtNoSmallOffCenter P Q J N F τ) := by
  apply MeasurableSet.inter
  · exact measurableSet_Ioc.inter (mrt_no_small_band_measurable _ _ _
      (fun _ _ => mrt_log_prime_polynomial_continuous _ _ _ _) J)
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet

theorem mrt_no_small_off_center_energy_sharp
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      2 ≤ mrtBaseResolution P Q (1/100) →
    ∀ J : ℕ, 1 ≤ J →
      200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
    ∀ τ : ℝ, |τ| ≤ 2*N →
      (∀ v : ℝ, |v| ≤ 2*N → squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
    (∫ t in mrtNoSmallOffCenter P Q J N F τ,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
      C*Real.log (Real.log N)/(Real.log N)^(1/80:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := mrt_no_small_energy_sharp hprime
  refine ⟨C,hC,?_⟩
  have hlog : Filter.Tendsto (fun N:ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually henergy,hhigh.extra_cofactor,
    hlog.eventually mrt_extra_band_geometry,Filter.eventually_ge_atTop 2,
    hlog.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with N henergy hcofactor hg hN hL1
  intro F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper τ hτ hmin
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let L := Real.log (N:ℝ)
  let E := mrtNoSmallOffCenter P Q J N F τ
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hLL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hp : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime := fun _ _ _ hp => mrtPrimeBand_prime hp
  have hupperlog : Real.log (mrtBandUpper Q J) ≤ Real.sqrt L := by
    calc
      _ ≤ Real.log (Real.exp (Real.sqrt L)) :=
        Real.log_le_log (show 0 < mrtBandUpper Q J from Real.exp_pos _) hupper
      _ = _ := Real.log_exp _
  have hmax : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L) := by
    intro i hi p hp'
    have hpU := (mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp').2
    have hu := (mrt_band_upper_log_mono hQ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).trans hupperlog
    have he := Real.exp_le_exp.mpr hu
    rw [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _)] at he
    exact hpU.trans he
  have hj : J-1 < J := by omega
  have hji : J-1+1=J := by omega
  have hET : E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) := by
    rw [Real.exp_log hN0]
    exact fun _ ht => ht.1.1
  apply henergy V F hFm hFb J (J-1) hj hp hmax P Q hP hPQ hQ hres
  · intro p hp'
    rw [hji] at hp' ⊢
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp'
    exact ⟨hh.1.le,hh.2⟩
  · simpa only [hji] using hlo
  · simpa only [hji] using hupperlog
  · exact (Real.exp_log hN0).le
  · exact mrt_no_small_off_center_measurable P Q J N F τ
  · exact hET
  · exact fun _ ht => ht.1.2
  · intro k hk t ht _hlarge
    let H := mrtExtraPrimeResolution L
    let a := mrtPrimeLogLower H k
    have hH : 0 < H := by change 0 < mrtExtraPrimeResolution L; linarith [hg.1]
    have ha : 1 ≤ a := mrt_prime_log_lower_one hH k
    have haU : a ≤ Real.exp (L/Real.log L) :=
      mrt_prime_log_lower_le_upper hH (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2
    exact hcofactor F hF1 hFm hFb P Q J hQ hupper
      (mrtPrimeBand (mrtExtraPrimeLower L) (mrtExtraPrimeUpper L))
      (fun _ hp' => mrtPrimeBand_prime hp') a ha haU t τ
      (abs_le.mpr ⟨ht.1.1.1.le,ht.1.1.2⟩) hτ hmin ht.2

theorem mrt_no_small_off_center_energy
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      2 ≤ mrtBaseResolution P Q (1/100) →
    ∀ J : ℕ, 1 ≤ J →
      200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
    ∀ τ : ℝ, |τ| ≤ 2*N →
      (∀ v : ℝ, |v| ≤ 2*N → squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N)) →
    (∫ t in mrtNoSmallOffCenter P Q J N F τ,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
      C*Real.log (Real.log N)/(Real.log N)^(1/100:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := mrt_no_small_off_center_energy_sharp hprime hhigh
  refine ⟨C,hC,?_⟩
  have hlog : Filter.Tendsto (fun N:ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [henergy,hlog.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with N henergy hL
  intro F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper τ hτ hmin
  apply (henergy F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper τ hτ hmin).trans
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (mrt_sharp_log_error_le hL) hC.le

end TwoPointCorrelations

end OAI
end U54_12

section U54_13
namespace OAI

namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtActualNoSmall (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) : Set ℝ :=
  Set.Ioc (-(N:ℝ)) N ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
    (mrtLogFamilyPolynomial
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (mrtLogFamilyThreshold P Q (1/100)) J

lemma mrt_actual_no_small_measurable (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) :
    MeasurableSet (mrtActualNoSmall P Q J N F) :=
  measurableSet_Ioc.inter (mrt_no_small_band_measurable _ _ _
    (fun _ _ => mrt_log_prime_polynomial_continuous _ _ _ _) J)

lemma mrt_no_small_off_center_eq (P Q : ℝ) (J N : ℕ) (F : ℕ → ℂ) (τ : ℝ) :
    mrtNoSmallOffCenter P Q J N F τ = mrtActualNoSmall P Q J N F ∩
      {t | (Real.log N)^(1/16:ℝ) ≤ |t-τ|} := rfl

lemma mrt_actual_bands_bounded {P Q B : ℝ} (hQ : 1 ≤ Real.log Q) (J : ℕ)
    (hupper : mrtBandUpper Q J ≤ B) :
    ∀ i ∈ Icc 1 J, ∀ p ∈ mrtPrimeBand (mrtBandLower P Q i) (mrtBandUpper Q i),
      (p:ℝ) ≤ B := by
  intro i hi p hp
  have hpU := (mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp).2
  have hu := mrt_band_upper_log_mono hQ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have he := Real.exp_le_exp.mpr hu
  rw [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _),
    Real.exp_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)] at he
  exact hpU.trans (he.trans hupper)

theorem mrt_no_small_full_energy_sharp (hprime : HalaszPrimeSparseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      2 ≤ mrtBaseResolution P Q (1/100) →
    ∀ J : ℕ, 1 ≤ J →
      200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
    (∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t : ℝ, |t| ≤ N →
      ‖mrtCofactorPolynomial
        (mrtPrimeBand (mrtExtraPrimeLower (Real.log N)) (mrtExtraPrimeUpper (Real.log N)))
        (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ)) →
    (∫ t in mrtActualNoSmall P Q J N F,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
      C*Real.log (Real.log N)/(Real.log N)^(1/80:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := mrt_no_small_energy_sharp hprime
  refine ⟨C,hC,?_⟩
  have hlog : Filter.Tendsto (fun N:ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually henergy,hlog.eventually mrt_extra_band_geometry,
    Filter.eventually_ge_atTop 2,hlog.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with N henergy hg hN hL1
  intro F hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper hcap
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let L := Real.log (N:ℝ)
  let E := mrtActualNoSmall P Q J N F
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hp : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, p.Prime := fun _ _ _ hp => mrtPrimeBand_prime hp
  have hmax : ∀ i ∈ Icc 1 J, ∀ p ∈ V i, (p:ℝ) ≤ Real.exp (Real.sqrt L) :=
    mrt_actual_bands_bounded hQ J hupper
  have hupperlog : Real.log (mrtBandUpper Q J) ≤ Real.sqrt L := by
    calc
      _ ≤ Real.log (Real.exp (Real.sqrt L)) :=
        Real.log_le_log (show 0 < mrtBandUpper Q J from Real.exp_pos _) hupper
      _ = _ := Real.log_exp _
  have hj : J-1 < J := by omega
  have hji : J-1+1=J := by omega
  have hET : E ⊆ Set.Ioc (-Real.exp L) (Real.exp L) := by
    rw [Real.exp_log hN0]
    exact fun _ ht => ht.1
  apply henergy V F hFm hFb J (J-1) hj hp hmax P Q hP hPQ hQ hres
  · intro p hp'
    rw [hji] at hp' ⊢
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp'
    exact ⟨hh.1.le,hh.2⟩
  · simpa only [hji] using hlo
  · simpa only [hji] using hupperlog
  · exact (Real.exp_log hN0).le
  · exact mrt_actual_no_small_measurable P Q J N F
  · exact hET
  · exact fun _ ht => ht.2
  · intro k hk t ht _hlarge
    let H := mrtExtraPrimeResolution L
    let a := mrtPrimeLogLower H k
    have hH : 0 < H := by change 0 < mrtExtraPrimeResolution L; linarith [hg.1]
    exact hcap a (mrt_prime_log_lower_one hH k)
      (mrt_prime_log_lower_le_upper hH (Real.one_le_exp (by positivity)) (mem_Icc.mp hk).2)
      t (abs_le.mpr ⟨ht.1.1.le,ht.1.2⟩)

theorem mrt_no_small_full_energy (hprime : HalaszPrimeSparseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ P Q : ℝ, 1 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      2 ≤ mrtBaseResolution P Q (1/100) →
    ∀ J : ℕ, 1 ≤ J →
      200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
      mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
    (∀ a : ℝ, 1 ≤ a → a ≤ Real.exp (Real.log N/Real.log (Real.log N)) →
      ∀ t : ℝ, |t| ≤ N →
      ‖mrtCofactorPolynomial
        (mrtPrimeBand (mrtExtraPrimeLower (Real.log N)) (mrtExtraPrimeUpper (Real.log N)))
        (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N a t‖ ≤
        2*(Real.log N)^(-1/40:ℝ)) →
    (∫ t in mrtActualNoSmall P Q J N F,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
      C*Real.log (Real.log N)/(Real.log N)^(1/100:ℝ) := by
  obtain ⟨C,hC,henergy⟩ := mrt_no_small_full_energy_sharp hprime
  refine ⟨C,hC,?_⟩
  have hlog : Filter.Tendsto (fun N:ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [henergy,hlog.eventually (Filter.eventually_ge_atTop (1:ℝ))]
    with N henergy hL
  intro F hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper hcap
  apply (henergy F hFm hFb P Q hP hPQ hQ hres J hJ hlo hupper hcap).trans
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (mrt_sharp_log_error_le hL) hC.le

end TwoPointCorrelations

end OAI
end U54_13

section U54_14
namespace OAI

namespace TwoPointCorrelations

open Filter Finset MeasureTheory
open scoped Classical

theorem halasz_original_no_small_energy
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
        2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
        200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
        (∀ v : ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      (∫ t in mrtActualNoSmall P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+
          Real.log (Real.log N)/(Real.log N)^(1/100:ℝ)) := by
  obtain ⟨C₁,hC₁,hnear⟩ := halasz_sharp_near_original_restriction
  obtain ⟨C₂,hC₂,hoff⟩ := mrt_no_small_off_center_energy hprime hhigh
  obtain ⟨C₃,hC₃,hfull⟩ := mrt_no_small_full_energy hprime
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnear,hoff,hfull,halasz_large_minimum_extra_cofactor,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hnear hoff hfull hlarge hL hLL
  intro F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hlo hu X hNX hXN M hM hd
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := mrtTypicalCoefficient (Icc 1 J) V F
  let E := mrtActualNoSmall P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4)
  let G := fun t:ℝ => ‖mrtDyadicPolynomial B N t‖^2
  let δ := Real.log (Real.log N)/(Real.log N)^(1/100:ℝ)
  let R := (Real.log P/Real.log Q)^2
  have hR : 0 ≤ R := sq_nonneg _
  have hδ : 0 ≤ δ := div_nonneg (by exact hLL.trans' (by norm_num)) (by positivity)
  have hE : E ⊆ Set.Ioc (-(N:ℝ)) N := fun _ ht => ht.1.1
  have hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj
    have hh := Real.exp_le_exp.mpr (mrt_band_upper_log_mono hQ
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    rw [Real.exp_log (show 0 < mrtBandUpper Q j from Real.exp_pos _),
      Real.exp_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)] at hh
    exact hh.trans hu
  have hGc : Continuous G := (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hGi : IntegrableOn G (Set.Ioc (-(N:ℝ)) N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) N])).mp
      (hGc.intervalIntegrable _ _)
  obtain ⟨τ,hτ,hmin⟩ := halasz_minimizing_twist F (2*N)
  have hτ' : |τ| ≤ 2*(N:ℝ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hτ
  have hmin' : ∀ v:ℝ, |v| ≤ 2*N →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  by_cases hsmall : squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
      Real.log (Real.log (2*N:ℕ))/10
  · let I := Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ))
    have hn := hnear P Q J hP hPQ hQ hJ hmax X hNX hXN
      F hF1 hFm hFb τ M hM hd hsmall (E∩I)
      (fun _ ht => ht.1.2) Set.inter_subset_right
    have ho := hoff F hF1 hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu τ hτ' hmin'
    have hsub : E \ I ⊆ mrtNoSmallOffCenter P Q J N F τ := by
      intro t ht
      refine ⟨ht.1.1,?_⟩
      change (Real.log N)^(1/16:ℝ) ≤ |t-τ|
      have hout := ht.2
      change ¬(τ-(Real.log N)^(1/16:ℝ) < t ∧ t ≤ τ+(Real.log N)^(1/16:ℝ)) at hout
      by_cases htlo : τ-(Real.log N)^(1/16:ℝ) < t
      · have hhi : τ+(Real.log N)^(1/16:ℝ) < t := by
          push Not at hout
          exact hout htlo
        rw [abs_of_nonneg (by
          have hp := Real.rpow_nonneg (show 0≤Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
      · have hle : t ≤ τ-(Real.log N)^(1/16:ℝ) := le_of_not_gt htlo
        rw [abs_of_nonpos (by
          have hp := Real.rpow_nonneg (show 0≤Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
    have hOff : mrtNoSmallOffCenter P Q J N F τ ⊆ Set.Ioc (-(N:ℝ)) N :=
      fun _ ht => ht.1.1
    have ho₀ : (∫ t in mrtNoSmallOffCenter P Q J N F τ, G t) ≤ C₂*δ := by
      simpa only [G,B,V,δ,mul_div_assoc] using ho
    have ho' : (∫ t in E \ I, G t) ≤ C₂*δ := by
      apply le_trans _ ho₀
      exact setIntegral_mono_set (hGi.mono_set hOff)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have hpow : (Real.log N)^(-1/32:ℝ) ≤ δ := by
      calc
        _ ≤ (Real.log N)^(-1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = 1/(Real.log N)^(1/100:ℝ) := by
          rw [show (-1/100:ℝ)=-(1/100:ℝ) by ring,Real.rpow_neg (by linarith : 0≤Real.log (N:ℝ))]
          simp only [one_div]
        _ ≤ δ := div_le_div_of_nonneg_right hLL (by positivity)
    have hn' : (∫ t in E∩I, G t) ≤ C₁*(R+Real.exp (-M)+δ) := by
      apply hn.trans
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      dsimp only [R]
      linarith
    have hsplit := integral_inter_add_sdiff (f := G) (s := E) (t := I)
      measurableSet_Ioc (hGi.mono_set hE)
    change (∫ t in E, G t) ≤ _
    rw [← hsplit]
    have hs := add_le_add hn' ho'
    have he : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
    nlinarith [mul_nonneg hC₂.le (add_nonneg hR he),
      mul_nonneg hC₃.le (add_nonneg (add_nonneg hR he) hδ)]
  · have hminlarge : ∀ v:ℝ, |v| ≤ 2*N →
        (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
          squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
      intro v hv
      have hh := hmin' v hv
      linarith
    have hb := hlarge F hF1 hFm hFb hminlarge P Q J hQ hu
      (mrtPrimeBand (mrtExtraPrimeLower (Real.log N)) (mrtExtraPrimeUpper (Real.log N)))
      (fun _ hp => mrtPrimeBand_prime hp)
    have hh := hfull F hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu hb
    change (∫ t in E, G t) ≤ _
    have hh' : (∫ t in E, G t) ≤ C₃*δ := by
      apply le_trans _ (show (∫ t in mrtActualNoSmall P Q J N F,G t) ≤ C₃*δ by
        simpa only [G,B,V,δ,mul_div_assoc] using hh)
      exact setIntegral_mono_set
        (hGi.mono_set (fun _ ht => ht.1))
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun _ ht => ht.1))
    have he : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
    nlinarith [mul_nonneg (add_nonneg hC₁.le hC₂.le) hδ,
      mul_nonneg (show 0≤C₁+C₂+C₃ by positivity) (add_nonneg hR he)]

end TwoPointCorrelations

end OAI
end U54_14

section U54_15
namespace OAI

namespace TwoPointCorrelations

open Filter Finset MeasureTheory
open scoped Classical

theorem halasz_original_typical_no_small_energy_sharp
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0<a → 0<b → F (a*b)=F a*F b) → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ Real.log Q →
        2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
        200*Real.log (Real.log N)+1 ≤ Real.log (mrtBandLower P Q J) →
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ X : ℕ, N ≤ 2*X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
        (∀ v : ℝ, |v| ≤ (N:ℝ)/2 → M ≤ squaredDistance F (mrtArchimedeanTwist v) X) →
      (∫ t in mrtActualNoSmall P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4),
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) N t‖^2) ≤
        C*(Real.exp (-4*M/5)+
          Real.log (Real.log N)/(Real.log N)^(1/80:ℝ)) := by
  obtain ⟨C₁,hC₁,hnear⟩ := halasz_typical_near_original_restriction
  obtain ⟨C₂,hC₂,hoff⟩ := mrt_no_small_off_center_energy_sharp hprime hhigh
  obtain ⟨C₃,hC₃,hfull⟩ := mrt_no_small_full_energy_sharp hprime
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnear,hoff,hfull,halasz_large_minimum_extra_cofactor,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hnear hoff hfull hlarge hL hLL
  intro F hF1 hFc hFb P Q hP hPQ hlogP hQ hres J hJ hlo hu X hNX hXN M hM hd
  have hFm : Multiplicative F := fun a b ha hb _ => hFc a b ha hb
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := mrtTypicalCoefficient (Icc 1 J) V F
  let E := mrtActualNoSmall P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4)
  let G := fun t:ℝ => ‖mrtDyadicPolynomial B N t‖^2
  let δ := Real.log (Real.log N)/(Real.log N)^(1/80:ℝ)
  let R : ℝ := 0
  have hR : 0 ≤ R := le_rfl
  have hδ : 0 ≤ δ := div_nonneg (by exact hLL.trans' (by norm_num)) (by positivity)
  have hE : E ⊆ Set.Ioc (-(N:ℝ)) N := fun _ ht => ht.1.1
  have hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj
    have hh := Real.exp_le_exp.mpr (mrt_band_upper_log_mono hQ
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    rw [Real.exp_log (show 0 < mrtBandUpper Q j from Real.exp_pos _),
      Real.exp_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)] at hh
    exact hh.trans hu
  have hGc : Continuous G := (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hGi : IntegrableOn G (Set.Ioc (-(N:ℝ)) N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) N])).mp
      (hGc.intervalIntegrable _ _)
  obtain ⟨τ,hτ,hmin⟩ := halasz_minimizing_twist F (2*N)
  have hτ' : |τ| ≤ 2*(N:ℝ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hτ
  have hmin' : ∀ v:ℝ, |v| ≤ 2*N →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  by_cases hsmall : squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
      Real.log (Real.log (2*N:ℕ))/10
  · let I := Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ))
    have hn := hnear P Q J hP hPQ hlogP hJ hmax X hNX hXN
      F hF1 hFc hFb τ M hM hd hsmall (E∩I)
      (fun _ ht => ht.1.2) Set.inter_subset_right
    have ho := hoff F hF1 hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu τ hτ' hmin'
    have hsub : E \ I ⊆ mrtNoSmallOffCenter P Q J N F τ := by
      intro t ht
      refine ⟨ht.1.1,?_⟩
      change (Real.log N)^(1/16:ℝ) ≤ |t-τ|
      have hout := ht.2
      change ¬(τ-(Real.log N)^(1/16:ℝ) < t ∧ t ≤ τ+(Real.log N)^(1/16:ℝ)) at hout
      by_cases htlo : τ-(Real.log N)^(1/16:ℝ) < t
      · have hhi : τ+(Real.log N)^(1/16:ℝ) < t := by
          push Not at hout
          exact hout htlo
        rw [abs_of_nonneg (by
          have hp := Real.rpow_nonneg (show 0≤Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
      · have hle : t ≤ τ-(Real.log N)^(1/16:ℝ) := le_of_not_gt htlo
        rw [abs_of_nonpos (by
          have hp := Real.rpow_nonneg (show 0≤Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
    have hOff : mrtNoSmallOffCenter P Q J N F τ ⊆ Set.Ioc (-(N:ℝ)) N :=
      fun _ ht => ht.1.1
    have ho₀ : (∫ t in mrtNoSmallOffCenter P Q J N F τ, G t) ≤ C₂*δ := by
      simpa only [G,B,V,δ,mul_div_assoc] using ho
    have ho' : (∫ t in E \ I, G t) ≤ C₂*δ := by
      apply le_trans _ ho₀
      exact setIntegral_mono_set (hGi.mono_set hOff)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have hpow : (Real.log N)^(-1/32:ℝ) ≤ δ := by
      calc
        _ ≤ (Real.log N)^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = 1/(Real.log N)^(1/80:ℝ) := by
          rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg (by linarith : 0≤Real.log (N:ℝ))]
          simp only [one_div]
        _ ≤ δ := div_le_div_of_nonneg_right hLL (by positivity)
    have hn' : (∫ t in E∩I, G t) ≤ C₁*(R+Real.exp (-4*M/5)+δ) := by
      apply hn.trans
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      dsimp only [R]
      linarith
    have hsplit := integral_inter_add_sdiff (f := G) (s := E) (t := I)
      measurableSet_Ioc (hGi.mono_set hE)
    change (∫ t in E, G t) ≤ _
    rw [← hsplit]
    have hs := add_le_add hn' ho'
    have he : 0 ≤ Real.exp (-4*M/5) := (Real.exp_pos _).le
    dsimp [R] at *
    nlinarith [mul_nonneg hC₂.le (add_nonneg hR he),
      mul_nonneg hC₃.le (add_nonneg (add_nonneg hR he) hδ)]
  · have hminlarge : ∀ v:ℝ, |v| ≤ 2*N →
        (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
          squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
      intro v hv
      have hh := hmin' v hv
      linarith
    have hb := hlarge F hF1 hFm hFb hminlarge P Q J hQ hu
      (mrtPrimeBand (mrtExtraPrimeLower (Real.log N)) (mrtExtraPrimeUpper (Real.log N)))
      (fun _ hp => mrtPrimeBand_prime hp)
    have hh := hfull F hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu hb
    change (∫ t in E, G t) ≤ _
    have hh' : (∫ t in E, G t) ≤ C₃*δ := by
      apply le_trans _ (show (∫ t in mrtActualNoSmall P Q J N F,G t) ≤ C₃*δ by
        simpa only [G,B,V,δ,mul_div_assoc] using hh)
      exact setIntegral_mono_set
        (hGi.mono_set (fun _ ht => ht.1))
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun _ ht => ht.1))
    have he : 0 ≤ Real.exp (-4*M/5) := (Real.exp_pos _).le
    dsimp [R] at *
    nlinarith [mul_nonneg (add_nonneg hC₁.le hC₂.le) hδ,
      mul_nonneg (show 0≤C₁+C₂+C₃ by positivity) (add_nonneg hR he)]

end TwoPointCorrelations

end OAI
end U54_15

section U54_16
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_original_kernel_bound
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
        2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u:ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      ∀ k ∈ ({N,2*N}:Finset ℕ), ∀ v:ℝ, 0 ≤ v → v ≤ (k:ℝ)/4 →
      (∫ t in Set.Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
          (mrtLogFamilyPolynomial
            (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
          (mrtLogFamilyThreshold P Q (1/100)) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) k t‖^2) ≤
        C*((Real.log P/Real.log Q)^2+Real.exp (-M)+
          Real.log (Real.log N)/(Real.log N)^(1/100:ℝ))*(v/k+1) := by
  obtain ⟨C,hC,henergy⟩ := halasz_original_no_small_energy hprime hhigh
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp henergy
  refine ⟨2*C,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hNN hN2 hL hLL
  intro F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hband X hNX hXN M hM hd k hk v hv hvk
  have hNk : N ≤ k := by simp only [mem_insert,mem_singleton] at hk; omega
  have hkN : k ≤ 2*N := by simp only [mem_insert,mem_singleton] at hk; omega
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  obtain ⟨hlo,hu⟩ := hband k hk
  have he := hN₀ k (hNN.trans hNk) F hF1 hFm hFb P Q hP hPQ hQ hres J hJ hlo hu
    X (by omega) (hXN.trans (by gcongr)) M hM
    (fun u hu => hd u (hu.trans (by
      have hh : (k:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hkN
      have hNXr : (N:ℝ) ≤ X := by exact_mod_cast hNX
      linarith)))
  let B := mrtTypicalCoefficient (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  let G := fun t:ℝ => ‖mrtDyadicPolynomial B k t‖^2
  let E := Set.Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
    (mrtLogFamilyPolynomial
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (mrtLogFamilyThreshold P Q (1/100)) J
  let E₀ := mrtActualNoSmall P Q J k F ∩ Set.Ioc (-((k:ℝ)/4)) ((k:ℝ)/4)
  have hsub : E ⊆ E₀ := by
    intro t ht
    refine ⟨⟨⟨?_,?_⟩,ht.2⟩,⟨?_,?_⟩⟩ <;> linarith [ht.1.1,ht.1.2]
  have hGc : Continuous G := (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hGi : IntegrableOn G E₀ := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(k:ℝ)≤k)).mp
      (hGc.intervalIntegrable (-(k:ℝ)) k)).mono_set
    exact fun _ ht => ht.1.1
  have htrunc : (∫ t in E,G t) ≤ ∫ t in E₀,G t :=
    setIntegral_mono_set hGi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have hδ := mrt_dyadic_log_error hN2 hL hLL hNk hkN
  let R := (Real.log P/Real.log Q)^2+Real.exp (-M)
  let δ := Real.log (Real.log N)/(Real.log N)^(1/100:ℝ)
  have hR : 0 ≤ R := add_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := div_nonneg (zero_le_one.trans hLL) (by positivity)
  have hb : (∫ t in E,G t) ≤ (2*C)*(R+δ) := by
    apply htrunc.trans (he.trans ?_)
    dsimp only [R,δ] at ⊢
    nlinarith [mul_le_mul_of_nonneg_left hδ hC.le, mul_nonneg hC.le hR]
  change (∫ t in E,G t) ≤ _
  apply hb.trans
  change (2*C)*(R+δ) ≤ (2*C)*(R+δ)*(v/k+1)
  exact le_mul_of_one_le_right (by positivity) (by
    have hh : 0 ≤ v/(k:ℝ) := div_nonneg hv hk0.le
    linarith)

end TwoPointCorrelations

end OAI
end U54_16

section U54_17
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma halasz_dyadic_log_error_sharp {N k : ℕ} (hN : 2 ≤ N)
    (hL : 1 ≤ Real.log (N:ℝ)) (hLL : 1 ≤ Real.log (Real.log (N:ℝ)))
    (hNk : N ≤ k) (hk : k ≤ 2*N) :
    Real.log (Real.log (k:ℝ))/(Real.log k)^(1/80:ℝ) ≤
      2*(Real.log (Real.log (N:ℝ))/(Real.log N)^(1/80:ℝ)) := by
  obtain ⟨hlow,_,hu⟩ := mrt_dyadic_log_comparison hN hL hLL hNk hk
  have hLN0 : 0 < Real.log (N:ℝ) := by linarith
  have hlpow := Real.rpow_le_rpow hLN0.le hlow (show (0:ℝ)≤1/80 by norm_num)
  calc
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log k)^(1/80:ℝ) :=
      div_le_div_of_nonneg_right hu (by positivity)
    _ ≤ (2*Real.log (Real.log (N:ℝ)))/(Real.log N)^(1/80:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlpow
    _ = _ := by ring

theorem halasz_typical_kernel_bound_sharp
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0<a → 0<b → F (a*b)=F a*F b) → OneBounded F →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 1 < Real.log P → 1 ≤ Real.log Q →
        2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u:ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      ∀ k ∈ ({N,2*N}:Finset ℕ), ∀ v:ℝ, 0 ≤ v → v ≤ (k:ℝ)/4 →
      (∫ t in Set.Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
          (mrtLogFamilyPolynomial
            (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
          (mrtLogFamilyThreshold P Q (1/100)) J,
        ‖mrtDyadicPolynomial (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) k t‖^2) ≤
        C*(Real.exp (-4*M/5)+
          Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))*(v/k+1) := by
  obtain ⟨C,hC,henergy⟩ := halasz_original_typical_no_small_energy_sharp hprime hhigh
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp henergy
  refine ⟨2*C,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hNN hN2 hL hLL
  intro F hF1 hFm hFb P Q hP hPQ hlogP hQ hres J hJ hband X hNX hXN M hM hd k hk v hv hvk
  have hNk : N ≤ k := by simp only [mem_insert,mem_singleton] at hk; omega
  have hkN : k ≤ 2*N := by simp only [mem_insert,mem_singleton] at hk; omega
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  obtain ⟨hlo,hu⟩ := hband k hk
  have he := hN₀ k (hNN.trans hNk) F hF1 hFm hFb P Q hP hPQ hlogP hQ hres J hJ hlo hu
    X (by omega) (hXN.trans (by gcongr)) M hM
    (fun u hu => hd u (hu.trans (by
      have hh : (k:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hkN
      have hNXr : (N:ℝ) ≤ X := by exact_mod_cast hNX
      linarith)))
  let B := mrtTypicalCoefficient (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  let G := fun t:ℝ => ‖mrtDyadicPolynomial B k t‖^2
  let E := Set.Ioc (-v) v ∩ mrtNoSmallBand (mrtLogFamilyBins P Q (1/100))
    (mrtLogFamilyPolynomial
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F P Q (1/100))
    (mrtLogFamilyThreshold P Q (1/100)) J
  let E₀ := mrtActualNoSmall P Q J k F ∩ Set.Ioc (-((k:ℝ)/4)) ((k:ℝ)/4)
  have hsub : E ⊆ E₀ := by
    intro t ht
    refine ⟨⟨⟨?_,?_⟩,ht.2⟩,⟨?_,?_⟩⟩ <;> linarith [ht.1.1,ht.1.2]
  have hGc : Continuous G := (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hGi : IntegrableOn G E₀ := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(k:ℝ)≤k)).mp
      (hGc.intervalIntegrable (-(k:ℝ)) k)).mono_set
    exact fun _ ht => ht.1.1
  have htrunc : (∫ t in E,G t) ≤ ∫ t in E₀,G t :=
    setIntegral_mono_set hGi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  have hδ := halasz_dyadic_log_error_sharp hN2 hL hLL hNk hkN
  let R := Real.exp (-4*M/5)
  let δ := Real.log (Real.log N)/(Real.log N)^(1/80:ℝ)
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hδ0 : 0 ≤ δ := div_nonneg (zero_le_one.trans hLL) (by positivity)
  have hb : (∫ t in E,G t) ≤ (2*C)*(R+δ) := by
    apply htrunc.trans (he.trans ?_)
    dsimp only [R,δ] at ⊢
    nlinarith [mul_le_mul_of_nonneg_left hδ hC.le, mul_nonneg hC.le hR]
  change (∫ t in E,G t) ≤ _
  apply hb.trans
  change (2*C)*(R+δ) ≤ (2*C)*(R+δ)*(v/k+1)
  exact le_mul_of_one_le_right (by positivity) (by
    have hh : 0 ≤ v/(k:ℝ) := div_nonneg hv hk0.le
    linarith)

end TwoPointCorrelations

end OAI
end U54_17

section U54_18
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_original_short_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 →
      ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u:ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H 0 x‖)/((N:ℝ)*H) ≤
        Real.sqrt ((139968/(2*Real.pi)) *
          (12*(C₁*((Real.log P/Real.log Q)^2+Real.exp (-M)+
              Real.log (Real.log N)/(Real.log N)^(1/100:ℝ)) +
            33792*Real.exp 1*(mrtBaseResolution P Q (1/100))⁻¹ + 2*P⁻¹ +
            1024*Real.exp 2*(mrtBaseResolution P Q (1/100))⁻¹*(1+Q/H)) +
            2048*Real.exp 1/(H:ℝ)^2)) + C₂*(Real.log P/Real.log Q) := by
  obtain ⟨C₁,hC₁,hkernel⟩ := halasz_original_kernel_bound hprime hhigh
  obtain ⟨C₂,hC₂,hdensity⟩ := mrt_typical_density
  refine ⟨C₁,2*C₂,hC₁,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hkernel,hlog.eventually hdensity,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop 2]
    with N hkernel hdensity hL hN2
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands X hNX hXN H hH2 hHN hsize F hF1 hFm hFb M hM hd
  have hH : 0 < H := by omega
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let δ := C₁*((Real.log P/Real.log Q)^2+Real.exp (-M)+
    Real.log (Real.log N)/(Real.log N)^(1/100:ℝ))
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hR : 0 ≤ Real.log P/Real.log Q :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hLL : 0 ≤ Real.log (Real.log (N:ℝ)) := Real.log_nonneg hL
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hmax := (hbands N (by simp)).2
  have hk := hkernel F hF1 hFm hFb P Q hP hPQ hlQ hres J hJ
    (fun k hk => ⟨(hbands k hk).1,(hbands k hk).2 J (mem_Icc.mpr ⟨hJ,le_rfl⟩)⟩)
    X hNX hXN M hM hd
  have hprimeV : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime :=
    fun _ _ _ hp => mrtPrimeBand_prime hp
  have hdis : Set.PairwiseDisjoint (Icc 1 J : Set ℕ) V :=
    halasz_actual_bands_disjoint P Q J hP hPQ (by linarith)
  have hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j := by
    intro j _ p hp
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact ⟨hh.1.le,hh.2⟩
  have henergy := mrt_log_short_energy_quarter V J hprimeV hdis (by linarith) (by linarith)
    hlP hlQ (Real.log_le_log (by linarith) hPQ) (by norm_num : (0:ℝ)<1/100)
    (by norm_num : (1/100:ℝ)≤1/12) hbudget hres hrange hH2 hHN hsize F hFm hFb hδ
    (fun k hk' v hv hvk => hk k hk' v
      ((div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg H)).trans hv) hvk)
  have : NeZero (N+H) := ⟨by omega⟩
  have hscale : (1/2:ℝ)*Real.exp ((Real.log N)^(199/200:ℝ)) ≤ (N+H:ℕ) := by
    have hp := Real.rpow_le_self_of_one_le hL (show (199/200:ℝ)≤1 by norm_num)
    have he := Real.exp_le_exp.mpr hp
    rw [Real.exp_log hN0] at he
    have hn : (N:ℝ) ≤ (N+H:ℕ) := by exact_mod_cast (Nat.le_add_right N H)
    nlinarith [Real.exp_pos ((Real.log N)^(199/200:ℝ))]
  have hcut : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp ((Real.log N)^(99/100:ℝ)) :=
    mrt_common_density_cutoff hL J hmax
  have heq (n:ℕ) :
      mrtTypical univ (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) n ↔
        mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hdensity P Q J hP hPQ hlQ hcut (N+1) (N+H) hscale
  change (uniformFiniteLaw (Fin (N+H))).probability
    (fun n => ¬mrtTypical univ
      (fun j:{j:ℕ // j∈(Icc 1 J:Finset ℕ)} => V j) (N+1+n.val)) ≤ _ at hp
  have hp' : (uniformFiniteLaw (Fin (N+H))).probability
      (fun n => ¬mrtTypical (Icc 1 J) V (N+1+n.val)) ≤ C₂*(Real.log P/Real.log Q) := by
    simpa only [heq,mul_div_assoc] using hp
  have hmean := halasz_short_mean_transfer (Icc 1 J) V F hFb hH hHN
    (mul_nonneg hC₂.le hR) hp' henergy
  simpa only [δ,mul_assoc] using hmean

end TwoPointCorrelations

end OAI
end U54_18

section U54_19
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_typical_short_energy_sharp
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 → ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) H 0 x‖^2)/
        ((N:ℝ)*(H:ℝ)^2)  ≤
      (139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+
        Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))+
        33792*Real.exp 1*(mrtBaseResolution P Q (1/100))⁻¹+2*P⁻¹+
        1024*Real.exp 2*(mrtBaseResolution P Q (1/100))⁻¹*(1+Q/H))+
        2048*Real.exp 1/(H:ℝ)^2) := by
  obtain ⟨C,hC,hkernel⟩ := halasz_typical_kernel_bound_sharp hprime hhigh
  refine ⟨C,hC,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hkernel,hl] with N hkernel hL
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands X hNX hXN H hH hHN hsize F hF1 hFc hFb M hM hd
  have hFm : Multiplicative F := fun a b ha hb _ => hFc a b ha hb
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let δ := C*(Real.exp (-4*M/5)+Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))
  have hδ : 0 ≤ δ := by
    have hLL : 0 ≤ Real.log (Real.log (N:ℝ)) := Real.log_nonneg hL
    dsimp [δ]
    positivity
  have hk := hkernel F hF1 hFc hFb P Q hP hPQ (by linarith) hlQ hres J hJ
    (fun k hk => ⟨(hbands k hk).1,(hbands k hk).2 J (mem_Icc.mpr ⟨hJ,le_rfl⟩)⟩)
    X hNX hXN M hM hd
  have hprimeV : ∀ j ∈ Icc 1 J, ∀ p ∈ V j, p.Prime := fun _ _ _ hp => mrtPrimeBand_prime hp
  have hdis : Set.PairwiseDisjoint (Icc 1 J : Set ℕ) V :=
    halasz_actual_bands_disjoint P Q J hP hPQ (by linarith)
  have hrange : ∀ j ∈ Icc 1 J, ∀ p ∈ V j,
      mrtBandLower P Q j ≤ (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q j := by
    intro j _ p hp
    have hh := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact ⟨hh.1.le,hh.2⟩
  exact mrt_log_short_energy_quarter V J hprimeV hdis (by linarith) (by linarith)
    hlP hlQ (Real.log_le_log (by linarith) hPQ) (by norm_num : (0:ℝ) < 1/100)
    (by norm_num : (1/100:ℝ) ≤ 1/12) hbudget hres hrange hH hHN hsize F hFm hFb hδ
    (fun k hk' v hv hvk => hk k hk' v
      ((div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg H)).trans hv) hvk)

end TwoPointCorrelations

end OAI
end U54_19
