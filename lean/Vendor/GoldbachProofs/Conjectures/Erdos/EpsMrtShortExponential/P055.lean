import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.EpsMrtShortExponential.P013
import Conjectures.Erdos.EpsMrtShortExponential.P025
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P034
import Conjectures.Erdos.EpsMrtShortExponential.P035
import Conjectures.Erdos.EpsMrtShortExponential.P036
import Conjectures.Erdos.EpsMrtShortExponential.P037
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P039
import Conjectures.Erdos.EpsMrtShortExponential.P040
import Conjectures.Erdos.EpsMrtShortExponential.P044
import Conjectures.Erdos.EpsMrtShortExponential.P045
import Conjectures.Erdos.EpsMrtShortExponential.P048
import Conjectures.Erdos.EpsMrtShortExponential.P049
import Conjectures.Erdos.EpsMrtShortExponential.P051
import Conjectures.Erdos.EpsMrtShortExponential.P053
import Conjectures.Erdos.EpsMrtShortExponential.P054

section U55_0
namespace OAI

namespace TwoPointCorrelations

open Filter Finset MeasureTheory
open scoped Classical

theorem halasz_first_original_short_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput)
    (A : ℕ) (hA : 500000 ≤ A) :
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ X : ℕ, N ≤ X → X ≤ N^3 →
      ∀ H : ℕ, H₀ ≤ H → (H:ℝ) ≤ Real.exp (Real.sqrt (Real.log N)) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u:ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum F H 0 x‖)/((N:ℝ)*H) ≤
        C*(Real.log (Real.log H)/Real.log H + Real.exp (-M/2)+(Real.log N)^(-1/700:ℝ)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmean⟩ := halasz_original_short_mean hprime hhigh
  obtain ⟨C₀,L₀,H₀,hC₀,hL₀,hH₀,hrate⟩ := mrt_short_mean_quarter_rate A hA C₁ C₂ hC₁.le hC₂.le
  obtain ⟨H₁,hscale⟩ := eventually_atTop.mp
    ((minor_arc_first_band_scale A 0 (by omega)).and (minor_arc_first_band_budget_eventually A hA))
  refine ⟨C₀,max H₀ H₁,hC₀,
    hH₀.trans (le_max_left _ _),?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmean,mrt_common_final_band_from_budget,
    hlog.eventually (eventually_ge_atTop L₀),eventually_ge_atTop 2]
    with N hmean hband hLN hN2
  intro X hNX hXN H hH₀' hHN F hF1 hFm hFb M hM hd
  obtain ⟨hs,hbudget⟩ := hscale H ((le_max_right _ _).trans hH₀')
  obtain ⟨hH4,hLH,hLL,hP4,_,_,hPQ,hQU,_,hlQ⟩ := hs
  let P := minorArcFirstLower A H
  let Q := minorArcFirstUpper H
  have hL : 1 ≤ Real.log (N:ℝ) := hL₀.trans hLN
  have hHr : 0 < (H:ℝ) := by linarith
  have hH : 0 < H := by exact_mod_cast hHr
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hQ0 : 0 < Q := by dsimp [Q]; linarith
  have hQH : Q ≤ (H:ℝ) := hQU.trans
    (div_le_self hHr.le (one_le_pow₀ (by linarith : (1:ℝ)≤Real.log H)))
  have hlogH : Real.log (H:ℝ) ≤ Real.sqrt (Real.log N) := by
    have hh := Real.log_le_log hHr hHN
    simpa only [Real.log_exp] using hh
  have hlogQ : Real.log Q ≤ Real.sqrt (Real.log N) :=
    (Real.log_le_log hQ0 hQH).trans hlogH
  have hPN : 2 ≤ Real.log P := by
    dsimp [P]
    rw [minor_arc_first_lower_log]
    have hAr : (500000:ℝ) ≤ A := by exact_mod_cast hA
    nlinarith
  have hsqrt : Real.sqrt (Real.log N) ≤ Real.log N := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith,by nlinarith⟩
  have hHN' : H ≤ N := by
    have hh := hHN.trans (Real.exp_le_exp.mpr hsqrt)
    rw [Real.exp_log hN0] at hh
    exact_mod_cast hh
  have hsize : 2*Q ≤ (N:ℝ) := by
    have hp : (2:ℝ) ≤ Real.log (H:ℝ)^5 := hLH.trans
      (le_self_pow₀ (by linarith : (1:ℝ)≤Real.log H) (by norm_num : (5:ℕ)≠0))
    have hh := (le_div_iff₀ (pow_pos (by linarith : 0<Real.log (H:ℝ)) 5)).mp hQU
    have hn : (H:ℝ) ≤ N := by exact_mod_cast hHN'
    nlinarith
  have hres : 2 ≤ mrtBaseResolution P Q (1/100) := by
    have hh := mrt_first_resolution_lower A hA (by linarith) (by linarith)
      (by dsimp [Q] at hQ0 ⊢; linarith [hP4,hPQ]) hQH
    have hp : (2:ℝ) ≤ Real.log (H:ℝ)^100 := hLH.trans
      (le_self_pow₀ (by linarith : (1:ℝ)≤Real.log H) (by norm_num : (100:ℕ)≠0))
    exact hp.trans hh
  obtain ⟨J,hJ,_,hbands⟩ := hband P Q (by linarith) hlQ hlogQ hbudget
  have hm := hmean P Q (by dsimp [P]; linarith) hPQ hPN hlQ hbudget hres J hJ hbands
    X hNX hXN H (by exact_mod_cast (show (4:ℝ)≤H by linarith)) hHN' hsize F hF1 hFm hFb M hM hd
  exact hm.trans (hrate (Real.log N) hLN H ((le_max_left _ _).trans hH₀') M)

end TwoPointCorrelations

end OAI
end U55_0

section U55_1
namespace OAI

namespace TwoPointCorrelations

lemma major_arc_three_term_root {B s t r : ℝ}
    (hB : 0 ≤ B) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Real.sqrt (B*(s^2+t^2+r^2)) ≤ (B+1)*(s+t+r) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hcoef : B ≤ (B+1)^2 := by nlinarith [sq_nonneg B]
  have hsum : s^2+t^2+r^2 ≤ (s+t+r)^2 := by
    nlinarith [mul_nonneg hs ht,mul_nonneg hs hr,mul_nonneg ht hr]
  calc
    _ ≤ (B+1)^2*(s^2+t^2+r^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ (B+1)^2*(s+t+r)^2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

noncomputable def majorArcEnergyConstant (C : ℝ) : ℝ :=
  (139968/(2*Real.pi))*(12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)+1

lemma major_arc_energy_constant_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < majorArcEnergyConstant C := by
  unfold majorArcEnergyConstant
  positivity

lemma major_arc_short_energy_root {C W R P H Q M δ : ℝ}
    (hC : 0 ≤ C) (hW : 1 ≤ W) (hR : W^9 ≤ R) (hP : W^2 ≤ P)
    (hH : W ≤ H) (hQ : Q/H ≤ W^7) (hδ : 0 ≤ δ) :
    Real.sqrt ((139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+δ)+
      33792*Real.exp 1*R⁻¹+2*P⁻¹+1024*Real.exp 2*R⁻¹*(1+Q/H))+
      2048*Real.exp 1/H^2)) ≤
      majorArcEnergyConstant C*(Real.exp (-2*M/5)+Real.sqrt δ+W⁻¹) := by
  have hW0 : 0 < W := by linarith
  have hR0 : 0 < R := (pow_pos hW0 9).trans_le hR
  have hP0 : 0 < P := (pow_pos hW0 2).trans_le hP
  have hH0 : 0 < H := hW0.trans_le hH
  have hW5 : 1 ≤ W^7 := one_le_pow₀ hW
  have hRR : R⁻¹ ≤ (W^2)⁻¹ := by
    apply inv_anti₀ (pow_pos hW0 2)
    exact (pow_le_pow_right₀ hW (by omega : 2 ≤ 9)).trans hR
  have hPP : P⁻¹ ≤ (W^2)⁻¹ := inv_anti₀ (pow_pos hW0 2) hP
  have hHH : 1/H^2 ≤ (W^2)⁻¹ := by
    simpa only [one_div] using inv_anti₀ (pow_pos hW0 2) (pow_le_pow_left₀ hW0.le hH 2)
  have hRQ : R⁻¹*(1+Q/H) ≤ 2*(W^2)⁻¹ := by
    have hi : R⁻¹ ≤ (W^9)⁻¹ := inv_anti₀ (pow_pos hW0 9) hR
    calc
      _ ≤ R⁻¹*(2*W^7) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR0.le)
      _ ≤ (W^9)⁻¹*(2*W^7) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by field_simp
  let B := (139968/(2*Real.pi))*(12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)
  let S := Real.exp (-4*M/5)+δ+(W^2)⁻¹
  have hterm : Real.exp (-4*M/5)+δ ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg W))
  have hinv : (W^2)⁻¹ ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_left (add_nonneg (Real.exp_pos _).le hδ)
  have hbounds :
      C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
        1024*Real.exp 2*R⁻¹*(1+Q/H) ≤
      (C+33792*Real.exp 1+2+2048*Real.exp 2)*S := by
    have ha := mul_le_mul_of_nonneg_left hterm hC
    have hb := mul_le_mul_of_nonneg_left (hRR.trans hinv) (show 0 ≤ 33792*Real.exp 1 by positivity)
    have hc := mul_le_mul_of_nonneg_left (hPP.trans hinv) (show (0:ℝ) ≤ 2 by norm_num)
    have hd := mul_le_mul_of_nonneg_left (hRQ.trans (mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ)≤2)))
      (show 0 ≤ 1024*Real.exp 2 by positivity)
    nlinarith only [ha,hb,hc,hd]
  have he : (139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+δ)+
      33792*Real.exp 1*R⁻¹+2*P⁻¹+1024*Real.exp 2*R⁻¹*(1+Q/H))+
      2048*Real.exp 1/H^2) ≤ B*S := by
    have ht := mul_le_mul_of_nonneg_left (hHH.trans hinv) (show 0 ≤ 2048*Real.exp 1 by positivity)
    have hi : 12*(C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
        1024*Real.exp 2*R⁻¹*(1+Q/H))+2048*Real.exp 1/H^2 ≤
      (12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)*S := by
      calc
        _ = 12*(C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
            1024*Real.exp 2*R⁻¹*(1+Q/H))+2048*Real.exp 1*(1/H^2) := by ring
        _ ≤ 12*((C+33792*Real.exp 1+2+2048*Real.exp 2)*S)+2048*Real.exp 1*S := add_le_add (mul_le_mul_of_nonneg_left hbounds (by norm_num)) ht
        _ = _ := by ring
    simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_left hi (show 0 ≤ 139968/(2*Real.pi) by positivity)
  have hs : S=(Real.exp (-2*M/5))^2+(Real.sqrt δ)^2+(W⁻¹)^2 := by
    dsimp [S]
    rw [Real.sq_sqrt hδ,inv_pow]
    have hx : (Real.exp (-2*M/5))^2=Real.exp (-4*M/5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hx]
  calc
    _ ≤ Real.sqrt (B*S) := Real.sqrt_le_sqrt he
    _ ≤ (B+1)*(Real.exp (-2*M/5)+Real.sqrt δ+W⁻¹) := by
      rw [hs]
      exact major_arc_three_term_root (by dsimp [B]; positivity)
        (Real.exp_pos _).le (Real.sqrt_nonneg _) (inv_nonneg.mpr hW0.le)
    _ = _ := rfl

end TwoPointCorrelations

end OAI
end U55_1

section U55_2
namespace OAI

namespace TwoPointCorrelations

lemma halasz_dyadic_original_scale {X N : ℕ} (hX : 2 ≤ X)
    (hN : Real.sqrt (X:ℝ) ≤ N) :
    X ≤ N^3 ∧ Real.log (X:ℝ)/2 ≤ Real.log N := by
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hN0 : 0 < (N:ℝ) := (Real.sqrt_pos.2 hX0).trans_le hN
  have hn : 1 ≤ N := by exact_mod_cast (show 0<N by exact_mod_cast hN0)
  have hsq : (X:ℝ) ≤ (N:ℝ)^2 := by
    nlinarith [Real.sq_sqrt hX0.le,Real.sqrt_nonneg (X:ℝ)]
  have hsqN : X ≤ N^2 := by exact_mod_cast hsq
  refine ⟨hsqN.trans (pow_le_pow_right₀ hn (by norm_num : 2≤3)),?_⟩
  have hl := Real.log_le_log hX0 hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith

lemma halasz_dyadic_error_comparison {L l : ℝ} (hL : 0 < L) (hlo : L/2 ≤ l) :
    l^(-1/700:ℝ) ≤ 2*L^(-1/700:ℝ) := by
  have htwo : (2:ℝ)^(1/700:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤2 by norm_num) (show (1/700:ℝ)≤1 by norm_num)
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0<L/2) hlo
    (show (-1/700:ℝ)≤0 by norm_num)
  have he : (2:ℝ)^(-1/700:ℝ)=((2:ℝ)^(1/700:ℝ))⁻¹ := by
    rw [show (-1/700:ℝ)=-(1/700:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [Real.div_rpow hL.le (by norm_num : (0:ℝ)≤2),he,div_inv_eq_mul] at hh
  exact hh.trans (by nlinarith only
    [mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hL.le (-1/700))])

lemma halasz_dyadic_short_height {L l : ℝ} (hL : 0 ≤ L) (hlo : L/2 ≤ l) :
    Real.sqrt L/2 ≤ Real.sqrt l := by
  have hl : 0 ≤ l := by linarith
  nlinarith [Real.sq_sqrt hL,Real.sq_sqrt hl,Real.sqrt_nonneg L,Real.sqrt_nonneg l]

lemma halasz_log_le_two_sqrt {X : ℝ} (hX : 0 < X) : Real.log X ≤ 2*Real.sqrt X := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hh := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hX.le] at hh
  linarith

lemma halasz_sqrt_cutoff_error {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) :
    (⌈Real.sqrt X⌉₊:ℝ)/X ≤ 4*(Real.log X)^(-1/700:ℝ) ∧
    1 ≤ 2*(Real.log X)^(-1/700:ℝ)*(⌈Real.sqrt X⌉₊:ℝ) := by
  have hX0 : 0 < X := by linarith
  have hlog0 : 0 < Real.log X := by linarith
  have hs : 1 ≤ Real.sqrt X := (Real.one_le_sqrt).2 hX
  have hs0 : 0 < Real.sqrt X := by linarith
  have hwlo : Real.sqrt X ≤ (⌈Real.sqrt X⌉₊:ℝ) := Nat.le_ceil _
  have hwhi : (⌈Real.sqrt X⌉₊:ℝ) ≤ 2*Real.sqrt X := by
    have hh := Nat.ceil_lt_add_one (Real.sqrt_nonneg X)
    linarith
  have hlog := halasz_log_le_two_sqrt hX0
  have hp : 1/Real.log X ≤ (Real.log X)^(-1/700:ℝ) := by
    simpa only [Real.rpow_neg_one,one_div] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1:ℝ)≤-1/700)
  constructor
  · have hh : (⌈Real.sqrt X⌉₊:ℝ)/X ≤ 4/Real.log X := by
      apply (div_le_div_iff₀ hX0 hlog0).mpr
      have hm := mul_le_mul_of_nonneg_right hlog (by positivity : 0≤2*Real.sqrt X)
      nlinarith [Real.sq_sqrt hX0.le,mul_le_mul_of_nonneg_right hwhi hlog0.le]
    apply hh.trans
    calc
      4/Real.log X = 4*(1/Real.log X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  · have hh : Real.log X ≤ 2*(⌈Real.sqrt X⌉₊:ℝ) := by linarith
    have hd : 1 ≤ 2*(⌈Real.sqrt X⌉₊:ℝ)/Real.log X :=
      (le_div_iff₀ hlog0).mpr (by simpa only [one_mul] using hh)
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*(⌈Real.sqrt X⌉₊:ℝ))
    apply hd.trans
    convert hm using 1 <;> ring

end TwoPointCorrelations

end OAI
end U55_2

section U55_3
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory

theorem halasz_typical_short_mean_sharp
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 → ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ W : ℝ, 1 ≤ W → W^9 ≤ mrtBaseResolution P Q (1/100) →
        W^2 ≤ P → W ≤ (H:ℝ) → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖shortExponentialSum (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) H 0 x‖)/((N:ℝ)*H) ≤
      K*(Real.exp (-2*M/5)+Real.sqrt
        (Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))+W⁻¹) := by
  obtain ⟨C,hC,henergy⟩ := halasz_typical_short_energy_sharp hprime hhigh
  refine ⟨majorArcEnergyConstant C,major_arc_energy_constant_pos hC.le,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [henergy,hl,eventually_ge_atTop 1] with N henergy hl hN
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands X hNX hXN H hH hHN hsize
    W hW hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  have he := henergy P Q hP hPQ hlP hlQ hbudget hres J hJ hbands
    X hNX hXN H hH hHN hsize F hF1 hFc hFb M hM hd
  have hs := halasz_short_mean_square (mrtTypicalCoefficient (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
    (show 0 < N by omega) (show 0 < H by omega) 0
  have hmean := Real.le_sqrt_of_sq_le (hs.trans he)
  apply hmean.trans
  exact major_arc_short_energy_root hC.le hW hWR hWP hWH hWQ
    (div_nonneg (Real.log_nonneg hl) (Real.rpow_nonneg (by linarith) _))

end TwoPointCorrelations

end OAI
end U55_3

section U55_4
namespace OAI

namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem halasz_typical_global_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X Y H K : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → Y ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K → 4 ≤ H → H ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → 2*n ≤ Y → ∀ k ∈ ({n,2*n}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ mrtBaseResolution P Q (1/100) →
        W^2 ≤ P → W ≤ H → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y H 0 ≤
        C*(Y:ℝ)*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+2*(K:ℝ)*H := by
  obtain ⟨C,hC,hmean⟩ := halasz_typical_short_mean_sharp hprime hhigh
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hmean
  refine ⟨4*(C+1),by positivity,N₀,?_⟩
  intro X Y H K hX hLX hYX hKN hK hKX hH hHK P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  let B := mrtTypicalCoefficient (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  let R := Real.exp (-2*M/5)+Real.sqrt
    (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := 2*(C+1)*R
  have hW0 : 0 < W := by linarith
  have hRinv : W⁻¹ ≤ R := by
    dsimp only [R]
    linarith [Real.exp_pos (-2*M/5),Real.sqrt_nonneg
      (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))]
  have hR : 0 ≤ R := (inv_pos.mpr hW0).le.trans hRinv
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hRe : R ≤ ε := by dsimp only [ε]; nlinarith
  have hbudget' : 1 ≤ ε*K := by
    have hh : 1 ≤ W⁻¹*(K:ℝ) := by
      have hh : 1 ≤ (K:ℝ)/W := (le_div_iff₀ hW0).mpr (by simpa using hWK)
      simpa only [div_eq_mul_inv,mul_comm] using hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hRinv.trans hRe) (Nat.cast_nonneg K))
  rw [shortExponentialIntegral_eq_sum]
  have hpref := mrt_dyadic_prefix_bound (fun n => ‖shortExponentialSum B H 0 n‖)
    Y K H ε hK (Nat.cast_nonneg H) hε hbudget' (fun _ => norm_nonneg _)
    (fun n => minor_arc_short_sum_trivial B (mrtTypicalCoefficient_oneBounded _ _ F hFb) H n 0) ?_
  · convert hpref using 1
    dsimp [ε,R]
    ring
  intro n hn hny
  have hn0 : 0 < n := by omega
  have hnX : n ≤ X := by omega
  have hnxr : Real.sqrt (X:ℝ) ≤ n := hKX.trans (by exact_mod_cast hn)
  obtain ⟨hXN,hlogn⟩ := halasz_dyadic_original_scale hX hnxr
  have hm := hN₀ n (hKN.trans hn) P Q hP hPQ hLP hLQ hbudget hres J hJ
    (hbands n hn hny) X hnX hXN H hH (hHK.trans hn)
    (hQK.trans (by exact_mod_cast hn)) W hW hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  have hupper : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnX)
  have herr := halasz_sharp_root_error_comparison hLX hlogn hupper
  have hcmp : C*(Real.exp (-2*M/5)+Real.sqrt
      (Real.log (Real.log n)/(Real.log n)^(1/80:ℝ))+W⁻¹) ≤ ε := by
    have hr : Real.exp (-2*M/5)+Real.sqrt
        (Real.log (Real.log n)/(Real.log n)^(1/80:ℝ))+W⁻¹ ≤ 2*R := by
      dsimp only [R]
      linarith [Real.exp_pos (-2*M/5),inv_pos.mpr hW0]
    exact (mul_le_mul_of_nonneg_left hr hC.le).trans (by dsimp [ε]; nlinarith)
  rw [halasz_short_dyadic_cells]
  have hs := hm.trans hcmp
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hhr : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  simpa only [B,mul_assoc] using (div_le_iff₀ (mul_pos hnr hhr)).mp hs

end TwoPointCorrelations

end OAI
end U55_4

section U55_5
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_short_truncate_outer (B : ℕ → ℂ) (hB : OneBounded B)
    (X Y H D : ℕ) (hY : Y ≤ X+D) (a b : ℝ) (ha : 0 ≤ a)
    (hmean : ∀ Z : ℕ, Z ≤ Y → Z ≤ X →
      shortExponentialIntegral B Z H 0 ≤ a*(Z:ℝ)+b) :
    shortExponentialIntegral B Y H 0 ≤ a*(Y:ℝ)+b+(D:ℝ)*H := by
  have hz : Y ≤ min Y X+D := by omega
  have hm := hmean (min Y X) (min_le_left _ _) (min_le_right _ _)
  have hv : ((min Y X:ℕ):ℝ) ≤ Y := by exact_mod_cast min_le_left Y X
  calc
    _ ≤ shortExponentialIntegral B (min Y X) H 0+(D:ℝ)*H :=
      halasz_short_outer_endpoint B hB Y (min Y X) D H hz 0
    _ ≤ (a*((min Y X:ℕ):ℝ)+b)+(D:ℝ)*H := add_le_add hm le_rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv ha]

theorem halasz_typical_global_range
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X Y H K D : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → Y ≤ 2*X+D → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K → 4 ≤ H → H ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ mrtBaseResolution P Q (1/100) →
        W^2 ≤ P → W ≤ H → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (mrtArchimedeanTwist u) X) →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y H 0 ≤
        C*(Y:ℝ)*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+(2*(K:ℝ)+D)*H := by
  obtain ⟨C,hC,N₀,hmean⟩ := halasz_typical_global_mean hprime hhigh
  refine ⟨C,hC,N₀,?_⟩
  intro X Y H K D hX hLX hY hKN hK hKX hH hHK P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := mrtTypicalCoefficient (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  have hs := halasz_short_truncate_outer B
    (mrtTypicalCoefficient_oneBounded (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F hFb) (2*X) Y H D hY
    (C*H*R) (2*(K:ℝ)*H) (by positivity) ?_
  · dsimp only [R,B] at hs
    convert hs using 1
    ring
  intro Z _ hZX
  have hb : ∀ n : ℕ, K ≤ n → 2*n ≤ Z → ∀ k ∈ ({n,2*n}:Finset ℕ),
      200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
      ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k)) := by
    intro n hn hnZ k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with hk | hk
    · subst k
      exact hbands n hn (by omega)
    · subst k
      exact hbands (2*n) (by omega) (by omega)
  have hm := hmean X Z H K hX hLX hZX hKN hK hKX hH hHK
    P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hb W hW hWK hWR hWP hWH hWQ
    F hF1 hFc hFb M hM hd
  convert hm using 1
  dsimp [R]
  ring

end TwoPointCorrelations

end OAI
end U55_5

section U55_6
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma major_arc_character_volume {C R I : ℝ} {V H K q d : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hd : 0 < d) (hdq : d ≤ q)
    (hdV : d ≤ V) (hdH : d ≤ H)
    (hmean : I ≤ C*(V/d+1:ℕ)*(H/d+1:ℕ)*R+
      (2*(K:ℝ)+1)*(H/d+1:ℕ)) :
    (d:ℝ)*I ≤ (4*C*V*H*R+2*(q:ℝ)*(2*(K:ℝ)+1)*H)/(d:ℝ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hx := mrt_quotient_length_le_two hd hdV
  have hh := mrt_quotient_length_le_two hd hdH
  have hmain : C*(V/d+1:ℕ)*(H/d+1:ℕ)*R ≤
      C*(2*((V:ℝ)/d))*(2*((H:ℝ)/d))*R := by gcongr
  have herr : (2*(K:ℝ)+1)*(H/d+1:ℕ) ≤
      (2*(K:ℝ)+1)*(2*((H:ℝ)/d)) := by gcongr
  have hq : (d:ℝ) ≤ q := by exact_mod_cast hdq
  calc
    _ ≤ (d:ℝ)*(C*(2*((V:ℝ)/d))*(2*((H:ℝ)/d))*R+
        (2*(K:ℝ)+1)*(2*((H:ℝ)/d))) :=
      mul_le_mul_of_nonneg_left (hmean.trans (add_le_add hmain herr)) hdr.le
    _ = (4*C*V*H*R+2*(d:ℝ)*(2*(K:ℝ)+1)*H)/(d:ℝ) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem major_arc_typical_rational_global
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → V ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ mrtBaseResolution P Q (1/100) → W^2 ≤ P →
      ∀ q : ℕ, 0 < q → q ≤ V → q ≤ H → (q:ℝ) ≤ mrtModulusCutoff X H₀ →
      (∀ d ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d) →
      (∀ d ∈ q.divisors, 4 ≤ H/d+1 ∧ H/d+1 ≤ K ∧
        W ≤ (H/d+1:ℕ) ∧ Q/(H/d+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → MRTDistanceLowerBound F X H₀ M → ∀ r : ℤ,
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q) ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*
        (4*C*V*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+
          2*(q:ℝ)*(2*(K:ℝ)+1)*H)+(q:ℝ)*V) := by
  obtain ⟨C,hC,N₀,hglobal⟩ := halasz_typical_global_range hprime hhigh
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP q hq hqV hqH hqmax havoid hwindow F hF1 hFc hFb M hM hd r
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply major_arc_typical_rational_sharp _ _
    (fun j _ p hp => mrtPrimeBand_prime hp) F hFc hFb q hq r V H
    (4*C*V*H*R+2*(q:ℝ)*(2*(K:ℝ)+1)*H) (by positivity) havoid
  intro d χ
  have hd0 : 0 < d.val := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.property).1 hq
  have hdq : d.val ≤ q := Nat.le_of_dvd hq (Nat.mem_divisors.mp d.property).1
  have hwin := hwindow d.val d.property
  have hY : V/d.val+1 ≤ 2*X+1 := (Nat.add_le_add_right (Nat.div_le_self V d.val) 1).trans
    (Nat.add_le_add_right hV 1)
  have hχ1 : twistByCharacter F χ 1=1 := by simp [twistByCharacter,hF1]
  have hm := hglobal X (V/d.val+1) (H/d.val+1) K 1 hX hLX hY hKN hK hKX
    hwin.1 hwin.2.1 P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands
    W hW hWK hWR hWP hwin.2.2.1 hwin.2.2.2
    (twistByCharacter F χ) hχ1 (major_arc_twist_complete F hFc χ) (hFb.twistByCharacter χ) M hM
    (fun t ht => major_arc_divisor_distance hd q hq hqmax d χ t ht)
  apply major_arc_character_volume hC.le hR hd0 hdq (hdq.trans hqV) (hdq.trans hqH)
  simpa only [R,Nat.cast_one] using hm

end TwoPointCorrelations

end OAI
end U55_6

section U55_7
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma major_arc_actual_prime_lower {P Q : ℝ} {J j p : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P)
    (hj : j ∈ Icc 1 J)
    (hp : p ∈ mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) : P < (p:ℝ) := by
  have hlo := mrt_band_lower_monotone P Q 1 j (by decide) (mem_Icc.mp hj).1 hP hPQ hLP
  rw [mrtBandLower_one P Q (by linarith)] at hlo
  have hb := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
  exact hlo.trans_lt hb.1

lemma major_arc_actual_bands_avoid {P Q : ℝ} {J d : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P)
    (hd : 0 < d) (hdP : (d:ℝ) ≤ P) :
    mrtPrimeAvoids ((Icc 1 J).biUnion
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d := by
  apply mrtPrimeAvoids_of_lt _ hd
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  exact_mod_cast hdP.trans_lt (major_arc_actual_prime_lower hP hPQ hLP hj hp)

lemma major_arc_actual_bands_disjoint {P Q : ℝ} {J : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Icc 1 J : Set ℕ)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  intro i hi j hj hij
  have hdis := mrt_actual_bands_pairwise_disjoint P Q J hP hPQ hLP
  exact hdis (x := ⟨i,hi⟩) (y := ⟨j,hj⟩) (by trivial) (by trivial)
    (fun h => hij (congrArg Subtype.val h))

lemma major_arc_first_prime_range {P Q W : ℝ} {H R₀ p : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hPW : 2*W ≤ P) (hPR : (2*R₀:ℕ) ≤ P)
    (hQH : Q ≤ (H:ℝ)/W)
    (hp : p ∈ mrtPrimeBand (mrtBandLower P Q 1) (mrtBandUpper Q 1)) :
    p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (H:ℝ)/W := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hp' : p ∈ mrtPrimeBand P Q := by
    simpa only [mrtBandLower_one P Q hP0,mrtBandUpper_one Q hQ0] using hp
  have hb := mrtPrimeBand_bounds hP0.le hQ0.le hp'
  refine ⟨?_,?_,hPW.trans hb.1.le,hb.2.trans hQH⟩
  · intro he
    norm_num [he] at hb
    linarith [hb.1]
  · exact_mod_cast hPR.trans hb.1.le

lemma major_arc_complete_distance {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : MRTDistanceLowerBound F X H M) :
    MRTDistanceLowerBound (mrtCompletePart F) X H M := by
  intro q hq hqmax χ t ht
  rw [halasz_complete_distance]
  exact hd q hq hqmax χ t ht

end TwoPointCorrelations

end OAI
end U55_7

section U55_8
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem major_arc_typical_perturbed_global
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → V ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ mrtBaseResolution P Q (1/100) → W^2 ≤ P →
      W^5 ≤ (H:ℝ) → (2*(K:ℝ)+1)/(V:ℝ) ≤ (W^4)⁻¹ →
      ∀ q : ℕ, 0 < q → q ≤ V → (q:ℝ) ≤ W → (q:ℝ) ≤ mrtModulusCutoff X H₀ →
      (∀ d ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d) →
      (∀ h : ℕ, 1 ≤ h → h ≤ H → (H:ℝ)/W^2 ≤ h →
        ∀ d ∈ q.divisors, 4 ≤ h/d+1 ∧ h/d+1 ≤ K ∧
          W ≤ (h/d+1:ℕ) ∧ Q/(h/d+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → MRTDistanceLowerBound F X H₀ M → ∀ r : ℤ, ∀ β : ℝ,
      |β| *(H:ℝ) ≤ 2 →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q+β) ≤
      (1+4*Real.pi)*(V:ℝ)*H*
        (4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W) := by
  obtain ⟨C,hC,N₀,hrational⟩ := major_arc_typical_rational_global hprime hhigh
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hH hboundary q hq hqV hqW hqmax havoid hwindow
    F hF1 hFc hFb M hM hd r β hβ
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := 4*C*(Real.sqrt W*(1+Real.log W))*R+3/W
  have hW0 : 0 < W := by linarith
  have hH0 : (0:ℝ) < H := (pow_pos hW0 5).trans_le hH
  have hV0 : (0:ℝ) < V := by exact_mod_cast hq.trans_le hqV
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hlog : 0 ≤ 1+Real.log W := by linarith [Real.log_nonneg hW]
  have hmain : 0 ≤ 4*C*(Real.sqrt W*(1+Real.log W))*R := by positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsmall : (V:ℝ)*((H:ℝ)/W^2) ≤ (V:ℝ)*H*ε := by
    have hsq : W ≤ W^2 := le_self_pow₀ hW (by decide)
    have hi : (W^2)⁻¹ ≤ W⁻¹ := inv_le_inv₀ (pow_pos hW0 2) hW0 |>.mpr hsq
    have he : W⁻¹ ≤ ε := by dsimp [ε]; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hW0]
    have hh := mul_le_mul_of_nonneg_left (hi.trans he) (Nat.cast_nonneg H)
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hh hV0.le
  have hp := major_arc_perturbation_cutoff_two _
    (mrtTypicalCoefficient_oneBounded (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F hFb)
    V H (by exact_mod_cast hH0) ((r:ℝ)/q) β ((H:ℝ)/W^2) ((V:ℝ)*H*ε)
    (by positivity) hsmall hβ ?_
  · convert hp using 1
    dsimp [ε,R]
    ring
  intro h hh hhH hu
  have hp3 : W^3 ≤ (h:ℝ) := by
    apply le_trans _ hu
    apply (le_div_iff₀ (pow_pos hW0 2)).mpr
    simpa only [←pow_add] using hH
  have hqh : q ≤ h := by
    have ht : (q:ℝ) ≤ h := hqW.trans ((le_self_pow₀ hW (by decide : 3≠0)).trans hp3)
    exact_mod_cast ht
  have hr := hrational X V h K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ
    hbudget hres hQK J hJ hbands W hW hWK hWR hWP q hq hqV hqh hqmax havoid
    (hwindow h hh hhH hu) F hF1 hFc hFb M hM hd r
  have hn := major_arc_global_normalized hC.le hR hW hq1 hqW hV0 hboundary hp3 hr
  have hhreal : (h:ℝ) ≤ H := by exact_mod_cast hhH
  calc
    _ ≤ (V:ℝ)*h*ε := hn
    _ ≤ _ := by gcongr

end TwoPointCorrelations

end OAI
end U55_8

section U55_9
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem minor_arc_actual_working_parameters (R₀ : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) →
      W ≤ Real.log (H:ℝ)^5 →
      let h := majorArcWorkingLength H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      2 ≤ h ∧ 1 ≤ W ∧ W ≤ h ∧ 1 ≤ Real.log (h:ℝ) ∧
        1 ≤ Real.log (Real.log (h:ℝ)) ∧ Real.log (h:ℝ) ≤ W^(1/5:ℝ) ∧
        (∀ p ∈ mrtPrimeBand (mrtBandLower P Q 1) (mrtBandUpper Q 1),
          p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (h:ℝ)/W) := by
  have hlog : Tendsto (fun W:ℝ => Real.log W) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [mrt_working_prime_parameters,major_arc_working_length_power 2,
    (hlog.comp hlog).eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop ((2*R₀:ℕ):ℝ)] with W hp hpower hLL hL hR
  intro H hH hLH hWH
  dsimp only
  obtain ⟨hW,hpar⟩ := hp
  obtain ⟨hP,hPQ,_,_,_,_,_⟩ := hpar H hH hLH hWH
  let h := majorArcWorkingLength H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hhpow : W^2 ≤ (h:ℝ) := hpower H hH hLH hWH
  have hWh : W ≤ (h:ℝ) := (le_self_pow₀ hW1 (by decide : (2:ℕ)≠0)).trans hhpow
  have hh : 2 ≤ h := by exact_mod_cast hW.trans hWh
  have hLh : 1 ≤ Real.log (h:ℝ) := hL.trans (Real.log_le_log hW0 hWh)
  have hLLh : 1 ≤ Real.log (Real.log (h:ℝ)) :=
    hLL.trans (Real.log_le_log (by linarith : 0 < Real.log W)
      (Real.log_le_log hW0 hWh))
  have hcap : Real.log (h:ℝ) ≤ W^(1/5:ℝ) := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0<h by omega))
      (major_arc_working_length_exp_upper H hW0.le)
    simpa only [Real.log_exp] using hl
  refine ⟨hh,hW1,hWh,hLh,hLLh,hcap,?_⟩
  intro p hp
  have hPW : 2*W ≤ P :=
    (show 2*W ≤ W^2 by nlinarith only [hW]).trans
      (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤500000))
  have hPR : ((2*R₀:ℕ):ℝ) ≤ P :=
    hR.trans (le_self_pow₀ hW1 (by decide : (500000:ℕ)≠0))
  have hQH : Q ≤ (h:ℝ)/W := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hW0
    (le_self_pow₀ hW1 (by decide : (3:ℕ)≠0))
  exact major_arc_first_prime_range hP hPQ hPW hPR hQH hp

end TwoPointCorrelations

end OAI
end U55_9

section U55_10
namespace OAI

namespace TwoPointCorrelations

open Finset

theorem major_arc_corrected_typical_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → H ≤ V → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ mrtBaseResolution P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 2 ≤ W → W ≤ K → W^9 ≤ mrtBaseResolution P Q (1/100) → W^5 ≤ P →
      W^250 ≤ (H:ℝ) →
      (∀ d : ℕ, 0 < d → d ≤ mrtCorrectionCutoff W →
        V/d+1 ≤ 2*X ∧ (2*(K:ℝ)+1)/(V/d+1:ℕ) ≤ (W^4)⁻¹) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ W → (q:ℝ) ≤ mrtModulusCutoff X H₀ →
      (∀ d : ℕ, 0 < d → d ≤ mrtCorrectionCutoff W → q ≤ V/d+1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ H/d+1 → ((H/d+1:ℕ):ℝ)/W^2 ≤ k →
          ∀ b ∈ q.divisors, 4 ≤ k/b+1 ∧ k/b+1 ≤ K ∧
            W ≤ (k/b+1:ℕ) ∧ Q/(k/b+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → MRTDistanceLowerBound F X H₀ M → ∀ r : ℤ, ∀ β : ℝ,
      |β| *(H:ℝ) ≤ 1 →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q+β) ≤
      mrtCorrectionBound*(V:ℝ)*H*
        (4*(1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W)+
          5*W^(-5/4:ℝ)) := by
  obtain ⟨C,hC,N₀,hmajor⟩ := major_arc_typical_perturbed_global hprime hhigh
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hHV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hH houter q hq hqW hqmax hwindow
    F hF1 hFm hFb M hM hd r β hβ
  have hCB : 0 < mrtCorrectionBound := Real.exp_pos _
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨hD,hDH,hDover,hDtail⟩ := mrt_correction_cutoff_scale hW hH
  have hWP2 : W^2 ≤ P := (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤5)).trans hWP
  let R := Real.exp (-2*M/5)+Real.sqrt
    (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := (1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*R+3/W)
  have hlog : 0 ≤ 1+Real.log W := by linarith [Real.log_nonneg hW1]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hp : ∀ j ∈ Icc 1 J, ∀ p ∈ mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j),
      mrtCorrectionCutoff W < p := by
    intro j hj p hp
    have hlow := major_arc_actual_prime_lower hP hPQ (by linarith) hj hp
    exact_mod_cast (mrt_correction_cutoff_bounds hW).2.2.trans_lt (hWP.trans_lt hlow)
  have hav : ∀ b ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) b := by
    intro b hb
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 hq
    have hbq : b ≤ q := Nat.le_of_dvd hq (Nat.mem_divisors.mp hb).1
    apply major_arc_actual_bands_avoid hP hPQ (by linarith) hb0
    exact (show (b:ℝ) ≤ q by exact_mod_cast hbq).trans (hqW.trans
      ((le_self_pow₀ hW1 (by decide : (5:ℕ)≠0)).trans hWP))
  have hm := mrt_correction_typical_quotient_mean (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => mrtPrimeBand_prime hp) F hFm hFb hF1 V H (mrtCorrectionCutoff W)
    hD hDH hHV hp ((r:ℝ)/q+β) ε hε ?_
  · have ht : (mrtCorrectionCutoff W:ℝ)/H+
        2*(mrtCorrectionCutoff W:ℝ)^(-(1/4:ℝ)) ≤ 5*W^(-5/4:ℝ) := by linarith
    calc
      _ ≤ mrtCorrectionBound*(V:ℝ)*H*(4*ε+
          (mrtCorrectionCutoff W:ℝ)/H+2*(mrtCorrectionCutoff W:ℝ)^(-(1/4:ℝ))) := hm
      _ ≤ mrtCorrectionBound*(V:ℝ)*H*(4*ε+5*W^(-5/4:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [ht]
      _ = _ := by dsimp [ε,R]; ring
  intro d hdD
  obtain ⟨hdI,hdD⟩ := mem_filter.mp hdD
  have hd0 : 0 < d := (mem_Icc.mp hdI).1
  have hdW : (d:ℝ) ≤ W^5 :=
    (show (d:ℝ) ≤ mrtCorrectionCutoff W by exact_mod_cast hdD).trans
      (mrt_correction_cutoff_bounds hW).2.2
  have hdH : d ≤ H := hdD.trans hDH
  have hHp : W^5 ≤ ((H/d+1:ℕ):ℝ) := by
    have hb := mrt_correction_quotient_power hW1 hH hd0 hdW
      (show (H:ℝ)/W^2 ≤ H from div_le_self (Nat.cast_nonneg H) (one_le_pow₀ hW1))
    exact (pow_le_pow_right₀ hW1 (by norm_num : (5:ℕ)≤243)).trans hb
  have hβd : |(d:ℝ)*β| *((H/d+1:ℕ):ℝ) ≤ 2 := by
    have hlen := mrt_quotient_length_le_two hd0 hdH
    have hdr : (0:ℝ) < d := by exact_mod_cast hd0
    rw [abs_mul,abs_of_pos hdr]
    calc
      _ = |β| *((d:ℝ)*(H/d+1:ℕ)) := by ring
      _ ≤ |β| *(2*(H:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg β)
        calc
          (d:ℝ)*(H/d+1:ℕ) ≤ (d:ℝ)*(2*((H:ℝ)/d)) :=
            mul_le_mul_of_nonneg_left hlen hdr.le
          _ = _ := by field_simp
      _ ≤ _ := by linarith only [hβ]
  have hFcomp1 : mrtCompletePart F 1=1 := fromPrimePowers_one _
  have hi := hmajor X (V/d+1) (H/d+1) K H₀ hX hLX (houter d hd0 hdD).1
    hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands W hW1 hWK hWR hWP2
    hHp (houter d hd0 hdD).2 q hq (hwindow d hd0 hdD).1 hqW hqmax hav
    (hwindow d hd0 hdD).2 (mrtCompletePart F) hFcomp1
    (fun a b ha hb => mrtCompletePart_mul F ha hb) (mrtCompletePart_oneBounded F hFb)
    M hM (major_arc_complete_distance hd) (d*(r:ℤ)) ((d:ℝ)*β) hβd
  have hphase : (d:ℝ)*((r:ℝ)/q+β) = ((d*(r:ℤ):ℤ):ℝ)/q+(d:ℝ)*β := by
    push_cast
    ring
  rw [hphase]
  simpa only [ε,R,mul_assoc,mul_left_comm,mul_comm] using hi

end TwoPointCorrelations

end OAI
end U55_10

section U55_11
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem minor_arc_actual_working_mean :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := majorArcParameter L H M
      let h := majorArcWorkingLength H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∀ Y J : ℕ, h ≤ Y → 1 ≤ J →
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ r : ℤ, ∀ q : ℕ, W ≤ (q:ℝ) → (q:ℝ) ≤ (h:ℝ)/W →
    ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
      C*(Y:ℝ)*h*(Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
  obtain ⟨C,hC,R₀,hminor⟩ := minor_arc_typical_working_bound
  obtain ⟨W₀,hW₀⟩ := eventually_atTop.mp
    ((minor_arc_actual_working_parameters R₀).and mrt_working_prime_parameters)
  refine ⟨21*C,by positivity,W₀,?_⟩
  filter_upwards [major_arc_parameter_rate,eventually_ge_atTop (1:ℝ)] with L hrate hL
  intro H hH hLH hLL M hM
  dsimp only
  intro hWlarge Y J hhY hJ F hFm hFb r q hWq hqh α hcop happ
  let W := majorArcParameter L H M
  let h := majorArcWorkingLength H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  obtain ⟨_,hWH,_,_⟩ := major_arc_parameter_bounds hL hLH hM
  obtain ⟨hwindow,hprime⟩ := hW₀ W hWlarge
  obtain ⟨hh,hW,hWh,hLh,hLLh,hcap,hprimes⟩ := hwindow H hH hLH hWH
  obtain ⟨hP,hPQ,hLP,_,_,_,_⟩ := hprime.2 H hH hLH hWH
  have hq : 2 ≤ q := by exact_mod_cast hprime.1.trans hWq
  have hm := hminor (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => mrtPrimeBand_prime hp)
    (major_arc_actual_bands_disjoint hP hPQ (by linarith)) 1
    (mem_Icc.mpr ⟨le_rfl,hJ⟩) Y h hh hhY hLh hLLh W hW hcap hprimes
    F hFm hFb r q hq hWq hqh α hcop happ
  have hs := hrate (H:ℝ) M hLH hLL hM
  rw [mul_div_assoc] at hs
  have he : majorArcWorkingError W ≤
      21*(Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have herr : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    linarith only [hs,hshort,herr]
  apply hm.trans
  have hp := mul_le_mul_of_nonneg_left he (show 0≤C*(Y:ℝ)*h by positivity)
  convert hp using 1
  ring

end TwoPointCorrelations

end OAI
end U55_11

section U55_12
namespace OAI

namespace TwoPointCorrelations

open Finset Filter

theorem major_arc_actual_working_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := majorArcParameter (Real.log X) H M
      let h := majorArcWorkingLength H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X → ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
    ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      MRTDistanceLowerBound F X H M → ∀ r : ℤ, ∀ q : ℕ,
      0 < q → (q:ℝ) ≤ W → ∀ β : ℝ, |β| ≤ W/((h:ℝ)*q) →
      shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h ((r:ℝ)/q+β) ≤
      C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C,hC,N₀,hcorrect⟩ := major_arc_corrected_typical_mean hprime hhigh
  obtain ⟨W₁,X₁,hparams⟩ := mrt_working_parameters
  obtain ⟨W₂,hpower⟩ := eventually_atTop.mp (major_arc_working_length_power 252)
  let D := 2500*mrtCorrectionBound*(C+1)*(1+4*Real.pi)
  have hCB : 0 < mrtCorrectionBound := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := (hlog.eventually (major_arc_corrected_published_rate C hC.le)).and
    (hlog.eventually major_arc_parameter_rate)
  obtain ⟨X₂,hX₂⟩ := eventually_atTop.mp
    (hlarge.and (mrt_working_length_add_two_below_sqrt.and
      (mrt_working_quotient_boundary.and
        ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
          (eventually_ge_atTop (max X₁ (max 2 (N₀^2))))))))
  refine ⟨2*D+21,by positivity,max 2 (max W₁ W₂),X₂,?_⟩
  intro X H hXX₂ hH hHX hLH hLL M hM
  dsimp only
  intro hW₀ Y hXY hY J hJ hbands F hF1 hFm hFb hd r q hq hqW β hβ
  let W := majorArcParameter (Real.log X) H M
  let h := majorArcWorkingLength H W
  let K := ⌈Real.sqrt (X:ℝ)⌉₊
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  change Y+h ≤ 2*X at hY
  obtain ⟨hfinal,houter⟩ := hX₂ X hXX₂
  obtain ⟨hcap,hboundary,hLX,hxmin⟩ := houter
  have hX : 2 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hxmin)
  have hXX : X₁ ≤ X := (le_max_left _ _).trans hxmin
  have hN : N₀^2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hxmin)
  have hW : 2 ≤ W := (le_max_left _ _).trans hW₀
  have hWW₁ : W₁ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW₀)
  have hWW₂ : W₂ ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans hW₀)
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨_,hWH,hWX,_⟩ := major_arc_parameter_bounds hLX hLH hM
  have hpow : W^252 ≤ (h:ℝ) := hpower W hWW₂ H (by omega) hLH hWH
  have hpow250 : W^250 ≤ (h:ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (250:ℕ)≤252)).trans hpow
  have hh : 0 < h := by
    have hp : (0:ℝ) < h := (by positivity : (0 : ℝ) < W ^ (252 : ℕ)).trans_le hpow
    exact_mod_cast hp
  have hhX : h ≤ X := (major_arc_working_length_le H W).trans hHX
  have hcapK : h+2 ≤ K := hcap W hW1 hWX H
  have hKX : K ≤ X := by
    apply Nat.ceil_le.mpr
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1≤X by omega)))
  have hK : 1 ≤ K := by omega
  have hNK : N₀ ≤ K := by
    have hn : (N₀:ℝ)^2 ≤ X := by exact_mod_cast hN
    have hs : (N₀:ℝ) ≤ Real.sqrt (X:ℝ) := by
      nlinarith only [hn,Real.sq_sqrt (Nat.cast_nonneg X),Real.sqrt_nonneg (X:ℝ),(show (0:ℝ)≤N₀ from Nat.cast_nonneg N₀)]
    exact_mod_cast hs.trans (Nat.le_ceil (Real.sqrt (X:ℝ)))
  obtain ⟨hprimepars,_,_⟩ := hparams W hWW₁ H (by omega) hLH hWH X hXX hWX
  obtain ⟨hP,hPQ,hLP,hLQ,hbudget,hres100,hres⟩ := hprimepars
  have hQK : 2*Q ≤ K := by
    have hp := (hparams W hWW₁ H (by omega) hLH hWH X hXX hWX).2.1.2
    exact hp
  have hWK : W ≤ K :=
    ((le_self_pow₀ hW1 (by decide : (252:ℕ)≠0)).trans hpow).trans
      (by exact_mod_cast (show h≤K by omega))
  have hWR : W^9 ≤ mrtBaseResolution P Q (1/100) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (9:ℕ)≤100)).trans hres100
  have hWP : W^5 ≤ P := pow_le_pow_right₀ hW1 (by norm_num : (5:ℕ)≤500000)
  let s := mrtArcSubdivisionLength h W
  obtain ⟨hs, hsh, hslo, _⟩ := mrt_arc_subdivision_bounds hW hpow250
  let V := Y+h-s
  have hVH : s ≤ V := by dsimp [V]; omega
  have hwin := major_arc_correction_window_data hW hpow hslo hsh hVH hcapK
    (le_refl Q) hq hqW
  have houter' := major_arc_correction_outer (show X≤V by dsimp [V]; omega)
    (show V+1≤2*X by dsimp [V]; omega)
    (fun d hdp hdD => by
      have hdpow : (d:ℝ) ≤ W^5 :=
        (show (d:ℝ) ≤ mrtCorrectionCutoff W by exact_mod_cast hdD).trans
          (mrt_correction_cutoff_bounds hW).2.2
      simpa only [K,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        hboundary W hW1 hWX d hdp hdpow)
  have hqmax : (q:ℝ) ≤ mrtModulusCutoff X H :=
    hqW.trans (le_min hWX hWH)
  have hqinv : 1/(q:ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (show (1:ℝ)≤q by exact_mod_cast hq)
  have hphase : |β| *(s:ℝ) ≤ 1 :=
    (mrt_arc_subdivision_phase hW hpow250 hq hβ).trans hqinv
  have hm := hcorrect X V s K H hX hLX hVH hNK hK (Nat.le_ceil _)
    P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands W hW hWK hWR hWP
    hwin.1 houter' q hq hqW hqmax hwin.2 F hF1 hFm hFb M hM hd r β hphase
  let E := Real.exp (-M/20)+mrtShortError X H
  have hE : 0 ≤ E := by
    unfold E mrtShortError
    positivity
  have hrate := hfinal.1 H M hLH hLL hM
  have hm' : shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
      V s ((r:ℝ)/q+β) ≤ (D*E)*(V:ℝ)*s := by
    apply hm.trans
    have hrate' : mrtCorrectionBound*(4*(1+4*Real.pi)*
        (4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W)+
          5*W^(-5/4:ℝ)) ≤ D*E := by
      simpa only [W,D,E,mrtShortError,add_assoc] using hrate
    exact major_arc_rate_volume (Nat.cast_nonneg V) (Nat.cast_nonneg s) hrate'
  have hsfull := mrt_arc_subdivision_integral_sharp _
    (mrtTypicalCoefficient_oneBounded _ _ F hFb) Y h (hhX.trans hXY) hW hpow250
    (mul_nonneg hD.le hE) ((r:ℝ)/q+β) hm'
  have htail : W^(-1/4:ℝ) ≤ 21*E := by
    have hk := hfinal.2 H M hLH hLL hM
    have hsmall : W^(-1/4:ℝ) ≤ majorArcWorkingError W := by
      apply (Real.rpow_le_rpow_of_exponent_le hW1 (show (-1/4:ℝ)≤-1/5 by norm_num)).trans
      exact le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW1])
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have hlogerr : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hexp := Real.exp_pos (-M/20)
    rw [mul_div_assoc] at hk
    dsimp [E,mrtShortError]
    linarith only [hk,hsmall,hshort,hlogerr,hexp]
  calc
    _ ≤ (Y:ℝ)*h*(2*(D*E)+W^(-1/4:ℝ)) := by simpa only [neg_div] using hsfull
    _ ≤ (Y:ℝ)*h*(2*(D*E)+21*E) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (by positivity)
    _ = _ := by dsimp only [E]; ring

end TwoPointCorrelations

end OAI
end U55_12

section U55_13
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem mrt_typical_actual_working_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := majorArcParameter (Real.log X) H M
      let h := majorArcWorkingLength H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∃ J : ℕ, 1 ≤ J ∧
        (∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ Real.sqrt (Real.log X)/2) ∧
      ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
        MRTDistanceLowerBound F X H M → ∀ α : ℝ,
        shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
        C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C₁,hC₁,W₁,X₁,hmajor⟩ := major_arc_actual_working_mean hprime hhigh
  obtain ⟨C₂,hC₂,W₂,hminor⟩ := minor_arc_actual_working_mean
  obtain ⟨W₃,X₃,hpar⟩ := mrt_working_parameters
  obtain ⟨W₄,hpow⟩ := eventually_atTop.mp (major_arc_working_length_power 1)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₄,hX₄⟩ := eventually_atTop.mp
    ((hlog.eventually hminor).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
        (eventually_ge_atTop (max X₁ X₃))))
  refine ⟨C₁+C₂,by positivity,max W₁ (max W₂ (max W₃ W₄)),X₄,?_⟩
  intro X H hX hH hHX hLH hLL M hM
  dsimp only
  intro hWlarge
  let W := majorArcParameter (Real.log X) H M
  let h := majorArcWorkingLength H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  obtain ⟨hm,hLX,hXs⟩ := hX₄ X hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hXs
  have hX₃ : X₃ ≤ X := (le_max_right _ _).trans hXs
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans hWlarge
  have hW₂ : W₂ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hWlarge)
  have hW₃ : W₃ ≤ W := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hWlarge))
  have hW₄ : W₄ ≤ W := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hWlarge))
  obtain ⟨hW,hWH,hWX,_⟩ := major_arc_parameter_bounds hLX hLH hM
  have hW0 : 0 < W := by linarith
  have hWh : W ≤ (h:ℝ) := by
    simpa only [pow_one] using hpow W hW₄ H (by omega) hLH hWH
  obtain ⟨_,_,J,hJ,_,_,hup,hbands⟩ := hpar W hW₃ H (by omega) hLH hWH X hX₃ hWX
  refine ⟨J,hJ,hup,?_⟩
  intro Y hXY hY F hF1 hFm hFb hd α
  have hE : 0 ≤ Real.exp (-M/20)+mrtShortError X H := by
    unfold mrtShortError
    positivity
  obtain ⟨r,q,hq,hqh,hcop,happ,hsq⟩ := minor_arc_short_rational_approximation α h W hW0 hWh
  by_cases hqW : (q:ℝ) ≤ W
  · have hb : ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n)) := by
      intro n hn hnX
      exact hbands n hn (by omega)
    have ha := hmajor X H hX₁ hH hHX hLH hLL M hM hW₁ Y hXY hY J hJ hb
      F hF1 hFm hFb hd r q hq hqW (α-(r:ℝ)/q) happ
    rw [show (r:ℝ)/q+(α-(r:ℝ)/q)=α by ring] at ha
    apply ha.trans
    have hh := mul_le_mul_of_nonneg_right (show C₁ ≤ C₁+C₂ from le_add_of_nonneg_right hC₂.le)
      (show 0≤(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) by positivity)
    convert hh using 1 <;> ring
  · have hWY : h ≤ Y := (major_arc_working_length_le H W).trans (hHX.trans hXY)
    have ha := hm H (by omega) hLH hLL M hM hW₂ Y J hWY hJ F hFm hFb
      r q (le_of_not_ge hqW) hqh α hcop hsq
    have ha' : shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
        C₂*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
      simpa only [mrtShortError,add_assoc] using ha
    apply ha'.trans
    have hh := mul_le_mul_of_nonneg_right (show C₂ ≤ C₁+C₂ from le_add_of_nonneg_left hC₁.le)
      (show 0≤(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) by positivity)
    convert hh using 1 <;> ring

end TwoPointCorrelations

end OAI
end U55_13

section U55_14
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem mrt_full_actual_working_mean
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := majorArcParameter (Real.log X) H M
      let h := majorArcWorkingLength H W
      W₀ ≤ W → ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
        MRTDistanceLowerBound F X H M → ∀ α : ℝ,
        shortExponentialIntegral F Y h α ≤
        C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C₁,hC₁,W₁,X₁,htypical⟩ := mrt_typical_actual_working_mean hprime hhigh
  obtain ⟨C₂,hC₂,W₂,X₂,hdensity⟩ := mrt_working_interval_density
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₃,hX₃⟩ := eventually_atTop.mp
    ((hlog.eventually major_arc_parameter_rate).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
        (eventually_ge_atTop (max X₁ (max X₂ 2)))))
  refine ⟨C₁+42*C₂,by positivity,max W₁ W₂,X₃,?_⟩
  intro X H hX hH hHX hLH hLL M hM
  dsimp only
  intro hWlarge Y hXY hY F hF1 hFm hFb hd α
  let W := majorArcParameter (Real.log X) H M
  let h := majorArcWorkingLength H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  let E := Real.exp (-M/20)+mrtShortError X H
  obtain ⟨hrate,hLX,hXs⟩ := hX₃ X hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hXs
  have hX₂ : X₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXs)
  have hXpos : 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXs)
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans hWlarge
  have hW₂ : W₂ ≤ W := (le_max_right _ _).trans hWlarge
  obtain ⟨hW,hWH,_,_⟩ := major_arc_parameter_bounds hLX hLH hM
  obtain ⟨J,hJ,hup,ht⟩ := htypical X H hX₁ hH hHX hLH hLL M hM hW₁
  have ht' := ht Y hXY hY F hF1 hFm hFb hd α
  have hu : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log X)/2) := by
    intro j hj
    have hh := Real.exp_le_exp.mpr (hup j hj)
    change Real.exp (Real.log (mrtBandUpper Q j)) ≤ _ at hh
    rwa [Real.exp_log (show 0 < mrtBandUpper Q j from Real.exp_pos _)] at hh
  let : NeZero (Y+h) := ⟨by omega⟩
  have hden := hdensity W hW₂ H (by omega) hLH hWH X hX₂ J hu 1 (Y+h) (by omega)
  have hk : majorArcWorkingError W ≤ 21*E := by
    have hh := hrate H M hLH hLL hM
    rw [mul_div_assoc] at hh
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have herr : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp only [E,mrtShortError]
    linarith only [hh,hshort,herr]
  have hE : 0 ≤ E := by dsimp [E,mrtShortError]; positivity
  have hN : ((Y+h:ℕ):ℝ) ≤ 2*(Y:ℝ) := by
    have hh : h ≤ Y := (major_arc_working_length_le H W).trans (hHX.trans hXY)
    exact_mod_cast (show Y+h ≤ 2*Y by omega)
  have he : (h:ℝ)*(Y+h)*(C₂*majorArcWorkingError W) ≤ 42*C₂*(Y:ℝ)*h*E := by
    calc
      _ ≤ (h:ℝ)*(2*Y)*(C₂*majorArcWorkingError W) := by
        have hκ : 0 ≤ majorArcWorkingError W := mul_nonneg
          (by linarith [Real.log_nonneg hW]) (Real.rpow_nonneg (by linarith) _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using hN)
            (Nat.cast_nonneg h)) (mul_nonneg hC₂.le hκ)
      _ ≤ (h:ℝ)*(2*Y)*(C₂*(21*E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hC₂.le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ shortExponentialIntegral (mrtTypicalCoefficient (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α+
        (h:ℝ)*(Y+h)*(C₂*majorArcWorkingError W) :=
      minor_arc_remove_typical _ _ F hFb Y h α _ hden
    _ ≤ C₁*(Y:ℝ)*h*E+42*C₂*(Y:ℝ)*h*E := add_le_add ht' he
    _ = _ := by dsimp only [E]; ring

end TwoPointCorrelations

end OAI
end U55_14

section U55_15
namespace OAI

namespace TwoPointCorrelations

open Filter

theorem mrt_short_exponential_of_prime_estimates
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) :
    MRTShortExponentialInput := by
  obtain ⟨C,hC,W₀,X₀,hfull⟩ := mrt_full_actual_working_mean hprime hhigh
  obtain ⟨W₁,hrem⟩ := eventually_atTop.mp major_arc_working_length_remainder
  obtain ⟨W₂,hpower⟩ := eventually_atTop.mp (major_arc_working_length_power 1)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.mp
    ((hlog.eventually major_arc_parameter_rate).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and (eventually_ge_atTop X₀)))
  let B := max (Real.exp 5) (max W₀ (max W₁ W₂))
  obtain ⟨C₀,hC₀,htrivial⟩ := mrt_short_trivial_cases B X₁
  refine ⟨C₀+2*C+21,by positivity,?_⟩
  intro X H hH hHX F hFm hFb M hd α
  let W := majorArcParameter (Real.log X) H M
  let h := majorArcWorkingLength H W
  let E := Real.exp (-M/20)+mrtShortError X H
  have hE : 0 ≤ E := add_nonneg (Real.exp_pos _).le (mrt_short_error_nonneg hH hHX)
  have hsmall (hcase : W ≤ B ∨ X ≤ X₁) :
      shortExponentialIntegral F X H α ≤ (C₀+2*C+21)*(H:ℝ)*X*E := by
    have hs := htrivial X H hH hHX F hFb M hcase α
    apply hs.trans
    have hc : C₀ ≤ C₀+2*C+21 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg H))
        (Nat.cast_nonneg X)) hE
  by_cases hwsmall : W ≤ B
  · exact hsmall (Or.inl hwsmall)
  by_cases hxsmall : X ≤ X₁
  · exact hsmall (Or.inr hxsmall)
  have hBW : B ≤ W := (le_of_not_ge hwsmall)
  have hW₀ : W₀ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hBW)
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBW))
  have hW₂ : W₂ ≤ W := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBW))
  have heW : Real.exp 5 ≤ W := (le_max_left _ _).trans hBW
  have hM : 0 ≤ M := by
    have hWe : W ≤ Real.exp (M/3) := (min_le_right _ _).trans (min_le_right _ _)
    have hMe := Real.exp_le_exp.mp (heW.trans hWe)
    linarith
  obtain ⟨hLH,hLL⟩ := mrt_large_parameter_logs hH heW
  obtain ⟨hrate,hLX,hXX₀⟩ := hX₁ X (le_of_not_ge hxsmall)
  obtain ⟨hW,hWH,_,_⟩ := major_arc_parameter_bounds hLX hLH hM
  have hW0 : 0 < W := by linarith
  have hWh : W ≤ (h:ℝ) := by
    simpa only [pow_one] using hpower W hW₂ H (by omega) hLH hWH
  have hh : 0 < h := by exact_mod_cast hW0.trans_le hWh
  have hhH : h ≤ H := major_arc_working_length_le H W
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0<H by omega)
  rcases hFm.one_zero_or_one with hzero | hone
  · rw [shortExponentialIntegral_of_one_zero hFm hzero]
    positivity
  have hmean := hfull X H hXX₀ hH hHX hLH hLL M hM hW₀
  have htail : W^(-1/4:ℝ) ≤ 21*E := by
    have hk := hrate H M hLH hLL hM
    rw [mul_div_assoc] at hk
    have hw : W^(-1/4:ℝ) ≤ majorArcWorkingError W := by
      apply (Real.rpow_le_rpow_of_exponent_le hW (show (-1/4:ℝ)≤-1/5 by norm_num)).trans
      exact le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
    have hs : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have hl : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp only [E,mrtShortError]
    linarith only [hk,hw,hs,hl]
  have hlarge : shortExponentialIntegral F X H α ≤ (2*C+21)*(X:ℝ)*H*E := by
    rcases hrem W hW₁ H with heq | hratio
    · have hm := hmean X le_rfl (by change X+h ≤ 2*X; omega) F hone hFm hFb hd α
      change h=H at heq
      change shortExponentialIntegral F X h α ≤ C*(X:ℝ)*h*E at hm
      rw [heq] at hm
      have hconstant : C ≤ 2*C+21 := by linarith
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconstant
          (Nat.cast_nonneg X)) (Nat.cast_nonneg H)) hE)
    · let Y := X+H-h
      have hXY : X ≤ Y := by dsimp [Y]; omega
      have hY : Y+h ≤ 2*X := by dsimp [Y]; omega
      have hm := hmean Y hXY hY F hone hFm hFb hd α
      have hcount : ((H/h:ℕ):ℝ)*(h:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H h
      have hYreal : (Y:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show Y≤2*X by omega)
      have hmain : ((H/h:ℕ):ℝ)*shortExponentialIntegral F Y h α ≤ 2*C*X*H*E := by
        calc
          _ ≤ ((H/h:ℕ):ℝ)*(C*(Y:ℝ)*h*E) :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
          _ = (C*(Y:ℝ)*E)*(((H/h:ℕ):ℝ)*h) := by ring
          _ ≤ (C*(2*X)*E)*(H:ℝ) := by gcongr
          _ = _ := by ring
      have hboundary : (X:ℝ)*h ≤ 21*(X:ℝ)*H*E := by
        have hb : (h:ℝ) ≤ (21*E)*H := (div_le_iff₀ hH0).mp (hratio.trans htail)
        have hs := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)
        convert hs using 1; ring
      have hs := mrt_short_integral_subdivision_sharp F hFb X H h hh hhH α
      change shortExponentialIntegral F X H α ≤
        ((H/h:ℕ):ℝ)*shortExponentialIntegral F Y h α+(X:ℝ)*h at hs
      apply hs.trans
      have ht := add_le_add hmain hboundary
      convert ht using 1; ring
  apply hlarge.trans
  have hc : 2*C+21 ≤ C₀+2*C+21 := by linarith
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X))
      (Nat.cast_nonneg H)) hE
  convert hh using 1; ring

end TwoPointCorrelations

end OAI
end U55_15

section U55_16
namespace OAI

namespace TwoPointCorrelations

open Filter Finset

theorem mrt_liouville_short_of_distance (hMRT : MRTShortExponentialInput)
    (hdistance : ∃ K : ℝ, 0≤K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ q : ℕ, 0<q → (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K ≤
          squaredDistance liouville (characterTwist χ t) X) :
    MRTLiouvilleShortInput := by
  obtain ⟨C,hC,hmean⟩ := hMRT
  obtain ⟨K,hK,hd⟩ := hdistance
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    (hd.and (hlog.eventually (eventually_ge_atTop (1:ℝ))))
  let B : ℝ := max 10 (X₀:ℝ)
  let D : ℝ := Real.log B/Real.log (Real.log (10:ℝ))
  have hB : 10≤B := le_max_left _ _
  have hD : 0≤D := div_nonneg (Real.log_nonneg (by linarith))
    halasz_loglog_ten_pos.le
  refine ⟨C*(Real.exp (K/20)+1)+D+1,by positivity,?_⟩
  intro X H hH hHX α
  have hδ := mrt_short_error_nonneg hH hHX
  have hratio : 0≤Real.log (Real.log (H:ℝ))/Real.log H :=
    div_nonneg (Real.log_nonneg (mrt_allowed_short_log hH)) (by
      have hh := mrt_allowed_short_log hH
      linarith)
  by_cases hX : X₀≤X
  · obtain ⟨hXdist,hLX⟩ := hX₀ X hX
    let M := (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K
    have hdist : MRTDistanceLowerBound liouville X H M := by
      intro q hq hqQ χ t ht
      apply hXdist q hq _ χ t ht
      exact hqQ.trans (min_le_left _ _)
    have heq : Real.exp (-M/20) =
        Real.exp (K/20)*(Real.log (X:ℝ))^(-1/200:ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0<Real.log (X:ℝ)),← Real.exp_add]
      congr 1
      dsimp [M]
      ring
    have hp : (Real.log (X:ℝ))^(-1/200:ℝ) ≤
        (Real.log (X:ℝ))^(-1/700:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hLX (by norm_num)
    have herr : Real.exp (-M/20)+mrtShortError X H ≤
        (Real.exp (K/20)+1)*mrtShortError X H := by
      rw [heq]
      have hh := mul_le_mul_of_nonneg_left hp (Real.exp_pos (K/20)).le
      have hr : (Real.log (X:ℝ))^(-1/700:ℝ) ≤ mrtShortError X H := by
        unfold mrtShortError
        linarith
      have hh' := mul_le_mul_of_nonneg_left hr (Real.exp_pos (K/20)).le
      nlinarith
    have hm := hmean X H hH hHX liouville liouville_multiplicative
      liouville_oneBounded M hdist α
    calc
      _ ≤ C*(H:ℝ)*X*((Real.exp (K/20)+1)*mrtShortError X H) :=
        hm.trans (mul_le_mul_of_nonneg_left herr (by positivity))
      _ = (C*(Real.exp (K/20)+1))*(H:ℝ)*X*mrtShortError X H := by ring
      _ ≤ _ := by gcongr; linarith
  · have hHB : (H:ℝ)≤B := by
      apply le_trans _ (le_max_right _ _)
      exact_mod_cast hHX.trans (le_of_not_ge hX)
    have hm := halasz_short_bounded_length liouville liouville_oneBounded
      X H hB hH hHB α
    have hr : Real.log (Real.log (H:ℝ))/Real.log H ≤ mrtShortError X H := by
      unfold mrtShortError
      exact le_add_of_nonneg_right (Real.rpow_nonneg
        (Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast (show 1≤X by omega))) _)
    calc
      _ ≤ D*(X:ℝ)*H*mrtShortError X H :=
        hm.trans (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = D*(H:ℝ)*X*mrtShortError X H := by ring
      _ ≤ _ := by gcongr; nlinarith [Real.exp_pos (K/20)]

theorem mrt_liouville_short_of_prime_tail
    (hprime : HalaszPrimeSparseInput) (hhigh : HalaszHighPrimeInput) (K : ℝ)
    (htail : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        -K ≤ (∑ p ∈ mrtLiouvillePrimeTail X,
          characterTwist χ t p/((p:ℝ):ℂ)).re) :
    MRTLiouvilleShortInput := by
  exact mrt_liouville_short_of_distance
    (mrt_short_exponential_of_prime_estimates hprime hhigh)
    (mrt_liouville_distance_from_prime_tail K htail)

end TwoPointCorrelations

end OAI
end U55_16

section U55_17
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical 

noncomputable def mrtPrimePowerCutoff (a : ℝ) (X : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊

lemma mrt_sievePrimesUpTo_floor (x : ℝ) :
    sievePrimesUpTo x=primesUpTo ⌊x⌋₊ := by
  ext p
  simp only [sievePrimesUpTo,primesUpTo,mem_filter,mem_Iic,mem_range,Nat.lt_succ_iff]

lemma mrt_prime_power_tail_cutoff (a : ℝ) (X : ℕ) :
    mrtPrimePowerTail a X=primesUpTo X \ primesUpTo (mrtPrimePowerCutoff a X) := by
  rw [mrtPrimePowerTail,mrtPrimeBand,mrt_sievePrimesUpTo_nat,mrt_sievePrimesUpTo_floor]
  rfl

theorem mrt_prime_power_cutoff_eventually {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    ∀ᶠ X : ℕ in atTop, 1≤Real.log (mrtPrimePowerCutoff a X:ℝ) ∧
      mrtPrimePowerCutoff a X≤X := by
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun X:ℕ => Real.exp ((Real.log (X:ℝ))^a)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp hlog)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1:ℝ)),
    hexp.eventually (eventually_ge_atTop (Real.exp 1+1))] with X hL hE
  have hX0 : (0:ℝ)<X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp (by linarith))
  have hf : Real.exp 1<(mrtPrimePowerCutoff a X:ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp ((Real.log (X:ℝ))^a))
    change _<(⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊:ℝ)
    linarith
  have hf0 : (0:ℝ)< mrtPrimePowerCutoff a X := (Real.exp_pos 1).trans hf
  refine ⟨?_,?_⟩
  · have hh := Real.log_lt_log (Real.exp_pos 1) hf
    rw [Real.log_exp] at hh
    exact hh.le
  · have hp : Real.exp ((Real.log (X:ℝ))^a)≤(X:ℝ) := by
      calc
        _ ≤ Real.exp (Real.log (X:ℝ)) :=
          Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL ha1)
        _ = _ := Real.exp_log hX0
    have hh := (Nat.floor_le ((Real.exp_pos ((Real.log (X:ℝ))^a)).le)).trans hp
    exact_mod_cast hh

theorem mrt_character_power_tail_LSeries_ratio {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      |(∑p∈mrtPrimePowerTail a X,characterTwist χ t p/(p:ℂ)).re-
        (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
          Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (mrtPrimePowerCutoff a X:ℝ):ℝ)-
            (t:ℂ)*Complex.I)‖)|≤24+20*halaszMertensConstant := by
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mrt_prime_power_cutoff_eventually ha ha1,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hcut hX
  intro q χ t
  rw [mrt_prime_power_tail_cutoff]
  exact mrt_character_prime_tail_LSeries_ratio χ t hcut.1 hX hcut.2

theorem mrt_liouville_distance_from_LSeries_ratio (K : ℝ)
    (hratio : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        -K≤Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
          Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (mrtPrimePowerCutoff (3/4) X:ℝ):ℝ)-
            (t:ℂ)*Complex.I)‖) :
    ∃ K' : ℝ, 0≤K' ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K'≤
          squaredDistance liouville (characterTwist χ t) X := by
  apply mrt_liouville_distance_from_prime_tail (K+24+20*halaszMertensConstant)
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hratio,
    mrt_prime_power_cutoff_eventually (show (0:ℝ)<3/4 by norm_num) (by norm_num),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hr hcut hL
  intro q hq hqX χ t ht
  have hh := (abs_le.mp (mrt_character_prime_tail_LSeries_ratio χ t hcut.1 hL hcut.2)).1
  rw [← mrt_prime_power_tail_cutoff] at hh
  change -(K+24+20*halaszMertensConstant)≤
    (∑ p∈mrtPrimePowerTail (3/4) X,characterTwist χ t p/(p:ℂ)).re
  have hlower := hr q hq hqX χ t ht
  linarith

theorem mrt_liouville_short_of_LSeries_ratio (hMRT : MRTShortExponentialInput) (K : ℝ)
    (hratio : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤X →
        -K≤Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
          Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1+(1/Real.log (mrtPrimePowerCutoff (3/4) X:ℝ):ℝ)-
            (t:ℂ)*Complex.I)‖) :
    MRTLiouvilleShortInput :=
  mrt_liouville_short_of_distance hMRT (mrt_liouville_distance_from_LSeries_ratio K hratio)

end TwoPointCorrelations

end OAI
end U55_17

section U55_18
namespace OAI

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma mrt_primitive_character_twist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0<q) {p : ℕ} (hp : p.Prime) (hqp : q<p) (t : ℝ) :
    characterTwist χ.primitiveCharacter t p=characterTwist χ t p := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact (not_le_of_gt hqp) (Nat.le_of_dvd hq hd))
  have he := χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
  have he' : χ.primitiveCharacter (p:ZMod χ.conductor)=χ (p:ZMod q) := by
    simpa only [Int.cast_natCast] using he
  simp only [characterTwist,he']

lemma mrt_liouville_tail_above_modulus {X q : ℕ}
    (hX : 1≤Real.log (X:ℝ))
    (hq : (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ))
    {p : ℕ} (hp : p∈mrtLiouvillePrimeTail X) : q<p := by
  have hlower := (mrtPrimeBand_bounds (Real.exp_pos _).le (Nat.cast_nonneg X) hp).1
  have hpow : (Real.log (X:ℝ))^(1/125:ℝ)≤(Real.log (X:ℝ))^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hexp : (Real.log (X:ℝ))^(3/4:ℝ)<
      Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^(3/4:ℝ))]
  have hh : (q:ℝ)<p := lt_of_le_of_lt (hq.trans hpow) (hexp.trans hlower)
  exact_mod_cast hh

theorem mrt_liouville_tail_primitive {X q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0<q) (hX : 1≤Real.log (X:ℝ))
    (hqX : (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ)) (t : ℝ) :
    (∑p∈mrtLiouvillePrimeTail X,characterTwist χ.primitiveCharacter t p/(p:ℂ))=
      ∑p∈mrtLiouvillePrimeTail X,characterTwist χ t p/(p:ℂ) := by
  apply sum_congr rfl
  intro p hp
  rw [mrt_primitive_character_twist χ hq (mrtPrimeBand_prime hp)
    (mrt_liouville_tail_above_modulus hX hqX hp) t]

theorem mrt_liouville_short_of_primitive_prime_tail
    (hMRT : MRTShortExponentialInput) (K : ℝ)
    (hprime : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0<q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ t : ℝ, |t|≤X → -K≤
        (∑p∈mrtLiouvillePrimeTail X,characterTwist χ t p/(p:ℂ)).re) :
    MRTLiouvilleShortInput := by
  apply mrt_liouville_short_of_distance hMRT
  apply mrt_liouville_distance_from_prime_tail K
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hprime,hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hpr hX
  intro q hq hqX χ t ht
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hc : 0<χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor≤q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hcqr : (χ.conductor:ℝ)≤q := by exact_mod_cast hcq
  have hcX : (χ.conductor:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) := hcqr.trans hqX
  have hh := hpr χ.conductor hc hcX χ.primitiveCharacter χ.primitiveCharacter_isPrimitive t ht
  rw [mrt_liouville_tail_primitive χ hq hX hqX t] at hh
  exact hh

end TwoPointCorrelations

end OAI
end U55_18

section U55_19
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical

lemma mrt_prime_power_cutoff_log_lower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ a ≤
        Real.log (mrtPrimePowerCutoff a X : ℝ) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := ((tendsto_rpow_atTop ha).comp hlog).eventually
    (eventually_ge_atTop (max 2 (2 * Real.log 2)))
  filter_upwards [hp] with X hX
  let A := (Real.log (X : ℝ)) ^ a
  have hA : 2 ≤ A := (le_max_left _ _).trans hX
  have hAl : 2 * Real.log 2 ≤ A := (le_max_right _ _).trans hX
  have hE : 2 ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hf : Real.exp A / 2 ≤ (mrtPrimePowerCutoff a X : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp A)
    change Real.exp A / 2 ≤ (⌊Real.exp A⌋₊ : ℝ)
    linarith
  have hf0 : 0 < (mrtPrimePowerCutoff a X : ℝ) :=
    (div_pos (Real.exp_pos A) (by norm_num)).trans_le hf
  have hh := Real.log_le_log (div_pos (Real.exp_pos A) (by norm_num)) hf
  rw [Real.log_div (Real.exp_pos A).ne' (by norm_num), Real.log_exp] at hh
  change (1 / 2 : ℝ) * A ≤ _
  linarith

lemma mrt_character_small_height_bound {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 1 ≤ L) (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (ht : |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)))
    (hlog : Real.log L ≤ L ^ (1 / 3 : ℝ))
    (hthree : Real.log 3 ≤ L ^ (1 / 3 : ℝ)) :
    mrtCharacterHeight q t ≤ 3 * L ^ (1 / 3 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hqp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hqp hq
  rw [Real.log_rpow hL0] at hlogq
  have hE : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have he : |t| + 2 ≤ 3 * Real.exp (L ^ (1 / 3 : ℝ)) := by linarith
  have hl := Real.log_le_log (by positivity : 0 < |t| + 2) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [mrt_character_height_split]
  have hpow : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  linarith

lemma mrt_character_small_height_cost : ∀ᶠ L : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L ^ (1 / 125 : ℝ) →
    ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 101 / 1500 by norm_num)).eventually
    (eventually_ge_atTop (18 : ℝ))
  have hthree := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually
    (eventually_ge_atTop (Real.log 3))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hp, hthree] with L hL hl hp hthree
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] at hl
  intro q _ hq t ht
  have hh := mrt_character_small_height_bound hL hq ht hl hthree
  have hH := (mrt_character_height_pos q t).le
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hm := mul_le_mul (pow_le_pow_left₀ hq0 hq 2) (pow_le_pow_left₀ hH hh 2)
    (sq_nonneg _) (by positivity : 0 ≤ (L ^ (1 / 125 : ℝ)) ^ 2)
  have h₁ : (L ^ (1 / 125 : ℝ)) ^ 2 = L ^ (2 / 125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have h₂ : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have he : (L ^ (1 / 125 : ℝ)) ^ 2 * (3 * L ^ (1 / 3 : ℝ)) ^ 2 =
      9 * L ^ (256 / 375 : ℝ) := by
    calc
      _ = 9 * (L ^ (2 / 125 : ℝ) * L ^ (2 / 3 : ℝ)) := by rw [mul_pow, h₁, h₂]; ring
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num

  rw [he] at hm
  have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le (256 / 375))
  have hsum : L ^ (101 / 1500 : ℝ) * L ^ (256 / 375 : ℝ) = L ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  rw [hsum] at hmul
  linarith

theorem mrt_liouville_nonprincipal_small_height : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        |(∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, hC, htail⟩ := mrt_character_global_prime_tail
  refine ⟨C, hC, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually mrt_character_small_height_cost,
    mrt_prime_power_cutoff_log_lower (show (0 : ℝ) < 3 / 4 by norm_num),
    mrt_prime_power_cutoff_eventually (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)]
    with X hcost hlower hcut
  intro q hq hqX χ hχ t ht
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  change |(∑ p ∈ mrtPrimePowerTail (3 / 4) X, characterTwist χ t p / (p : ℂ)).re| ≤ C
  rw [mrt_prime_power_tail_cutoff]
  exact htail q χ hχ t _ _ hcut.1 hcut.2 ((hcost q hqX t ht).trans hlower)

end TwoPointCorrelations

end OAI
end U55_19

section U55_20
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped Classical Topology

lemma mrt_small_height_phase_error (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) / L ^ (3 / 4 : ℝ) ≤ 1 := by
  have hg := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).eventually
    (eventually_ge_atTop (2 / c))
  have hd := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c / 2) (by positivity)).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num))
  simp only [Real.rpow_zero, one_mul] at hd
  have hd' : Tendsto (fun L : ℝ => 9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)))
      atTop (𝓝 0) := by simpa using hd.const_mul (9 * K)
  have he := hd'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hg, he] with L hL hg he
  intro t ht
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum : L ^ (1 / 3 : ℝ) * L ^ (1 / 24 : ℝ) = L ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hL0.le (1 / 3))
  rw [hsum] at hm
  have hsmall : L ^ (1 / 3 : ℝ) ≤ (c / 2) * L ^ (3 / 8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ c / 2 by positivity)
    have heq : (c / 2) * (L ^ (1 / 3 : ℝ) * (2 / c)) = L ^ (1 / 3 : ℝ) := by field_simp
    rw [heq] at hh
    exact hh
  have hexp : Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hone : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hmain : (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    calc
      _ ≤ (9 * Real.exp (L ^ (1 / 3 : ℝ))) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) := by
        gcongr
        linarith
      _ = (9 * K) * (Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hden : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact (div_le_self (by positivity) hden).trans (hmain.trans he.le)

lemma mrt_principal_twist_re {q : ℕ} (hq : 0 < q) {p : ℕ}
    (hp : p.Prime) (hqp : q < p) (t : ℝ) :
    (characterTwist (1 : DirichletCharacter ℂ q) t p).re = Real.cos (t * Real.log (p : ℝ)) := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact (not_le_of_gt hqp) (Nat.le_of_dvd hq h))
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  unfold characterTwist
  rw [MulChar.one_apply hu, one_mul, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    sub_zero, Real.exp_zero, one_mul]

theorem mrt_liouville_principal_small_height : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ mrtLiouvillePrimeTail X,
          characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re := by
  obtain ⟨c, K, C, hc, hK, hC, hprime⟩ := mrt_prime_cosine_lower
  refine ⟨C + 1, by positivity, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (mrt_small_height_phase_error c K hc hK),
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X herr hL
  intro q hq hqX t ht
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  let a := Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))
  have ha : Real.exp 1 ≤ a := Real.exp_le_exp.mpr (Real.one_le_rpow hL (by norm_num))
  have haX : a ≤ X := by
    rw [← Real.exp_log hX0]
    exact Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hp := hprime a X t ha haX
  have he := herr t ht
  have hroot : Real.sqrt ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) =
      (Real.log (X : ℝ)) ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  simp only [a, Real.log_exp, hroot] at hp
  have hid : (∑ p ∈ mrtLiouvillePrimeTail X,
      characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re =
      ∑ p ∈ mrtLiouvillePrimeTail X, Real.cos (t * Real.log (p : ℝ)) / p := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [mrt_principal_twist_re hq (mrtPrimeBand_prime hp)
      (mrt_liouville_tail_above_modulus hL hqX hp) t]
  rw [hid]
  change -C - _ ≤ ∑ p ∈ mrtLiouvillePrimeTail X, _ at hp
  linarith

theorem mrt_liouville_all_characters_small_height : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p / (p : ℂ)).re := by
  obtain ⟨C₁, hC₁, hnon⟩ := mrt_liouville_nonprincipal_small_height
  obtain ⟨C₂, hC₂, hprincipal⟩ := mrt_liouville_principal_small_height
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hnon, hprincipal] with X hn hp
  intro q hq hqX χ t ht
  by_cases hχ : χ = 1
  · rw [hχ]
    exact le_trans (by linarith) (hp q hq hqX t ht)
  · have hh := (abs_le.mp (hn q hq hqX χ hχ t ht)).1
    linarith

theorem mrt_liouville_distance_small_height : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        (1 / 10 : ℝ) * Real.log (Real.log (X : ℝ)) - K ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C, hC, htail⟩ := mrt_liouville_all_characters_small_height
  obtain ⟨D, hD, hmass⟩ := mrt_liouville_prime_tail_mass
  refine ⟨C + D, by positivity, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htail, hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X ht hL
  intro q hq hqX χ t htx
  have hb := mrt_liouville_distance_band_lower χ t X
    (Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)))
  change (∑ p ∈ mrtLiouvillePrimeTail X, 1 / (p : ℝ)) +
    (∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p / (p : ℂ)).re ≤ _ at hb
  have hh := hmass X hL
  have he := ht q hq hqX χ t htx
  have hLL := Real.log_nonneg hL
  linarith

end TwoPointCorrelations

end OAI
end U55_20

section U55_21
namespace OAI

namespace TwoPointCorrelations

open Filter
open scoped Classical

lemma mrt_VK_height_upper {X t : ℝ} (hX : 1 ≤ X)
    (hL : Real.log 15 ≤ Real.log X) (ht : |t| ≤ 6 * X) :
    mrtVKLog (2 * t) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hh : |2 * t| + 3 ≤ 15 * X := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hl := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) hX0.ne'] at hl
  exact hl.trans (by linarith)

lemma mrt_VK_weight_upper {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 0 < L) (hlogL : 1 ≤ Real.log L)
    (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (hH : mrtVKLog (2 * t) ≤ 2 * L) :
    mrtVKWeight q (2 * t) ≤ 4 * Real.log L := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hq0 hq
  rw [Real.log_rpow hL] at hlogq
  have hlogH := Real.log_le_log (mrt_VKLog_pos (2 * t)) hH
  rw [Real.log_mul (by norm_num) hL.ne'] at hlogH
  have htwo : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  unfold mrtVKWeight
  linarith

lemma mrt_VK_log_square_decay {a : ℝ} (ha : (2 / 3 : ℝ) < a) :
    ∀ᶠ L : ℝ in atTop,
      512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * L ^ a := by
  let ε := (a - 2 / 3) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at hs
  have hp : (L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ) = L ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ 512 * (((1 / 32 : ℝ) * L ^ ε) ^ 2) * L ^ (2 / 3 : ℝ) := by
      gcongr
      exact Real.log_nonneg hL
    _ = (1 / 2 : ℝ) * ((L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ)) := by ring
    _ = _ := by rw [hp]

theorem mrt_VK_power_tail_parameters {a : ℝ} (ha : (2 / 3 : ℝ) < a) (_ha1 : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ 6 * X → 1 ≤ mrtVKLog (2 * t) →
        (1 / Real.log (mrtPrimePowerCutoff a X : ℝ) ≤ mrtVKRadius (2 * t) / 16) ∧
        ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
          Real.log (mrtPrimePowerCutoff a X : ℝ)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloga : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 2 / 3) ha
  filter_upwards [hlog.eventually (mrt_VK_log_square_decay ha),
    hlog.eventually (eventually_ge_atTop (max (Real.exp 1) (Real.log 15))),
    mrt_prime_power_cutoff_log_lower hloga,
    eventually_ge_atTop (1 : ℕ)] with X hdecay hL hcut hX
  intro q _ hq t ht hH
  let L := Real.log (X : ℝ)
  have hLe : Real.exp 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hlogL : 1 ≤ Real.log L := by
    have hh := Real.log_le_log (Real.exp_pos 1) hLe
    simpa using hh
  have hHupper := mrt_VK_height_upper (by exact_mod_cast hX)
    ((le_max_right _ _).trans hL) ht
  have hW := mrt_VK_weight_upper hL0 hlogL hq hHupper
  have hW0 : 0 ≤ mrtVKWeight q (2 * t) := zero_le_one.trans (mrt_VKWeight_ge_one hH)
  have hW2 := pow_le_pow_left₀ hW0 hW 2
  have hHp : (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ 2 * L ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (mrt_VKLog_pos _).le hHupper (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hL0.le _)
  have hprod := mul_le_mul hW2 hHp (Real.rpow_nonneg (mrt_VKLog_pos _).le _) (sq_nonneg _)
  have hcost : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
      (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ Real.log (mrtPrimePowerCutoff a X : ℝ) := by
    have hfirst : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
        (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ 512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) := by
      nlinarith only [hprod]
    exact hfirst.trans (hdecay.trans hcut)
  have hW1 : 1 ≤ (mrtVKWeight q (2 * t)) ^ 2 := by
    nlinarith [mrt_VKWeight_ge_one (q := q) hH]
  have hHp0 : 0 < (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (mrt_VKLog_pos _) _
  have hmass : 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
      Real.log (mrtPrimePowerCutoff a X : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hW1 hHp0.le
    nlinarith only [hh, hcost]
  constructor
  · have hh := one_div_le_one_div_of_le (by positivity :
        0 < 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) hmass
    apply hh.trans_eq
    rw [mrtVKRadius, Real.rpow_neg (mrt_VKLog_pos _).le]
    ring
  · have hn : 0 ≤ (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [hcost, hn]

end TwoPointCorrelations

end OAI
end U55_21

section U55_22
namespace OAI

namespace TwoPointCorrelations

open Filter
open scoped Topology

lemma mrt_sparse_contour_height {L t : ℝ} (hL : Real.log 11 ≤ L) (hL0 : 0 ≤ L)
    (ht : |t| ≤ 4 * Real.exp (2 * L)) : mrtVKLog (2 * t) ≤ 3 * L := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : |2 * t| + 3 ≤ 11 * Real.exp (2 * L) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have he := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at he
  exact he.trans (by linarith)

lemma mrt_sparse_contour_budget {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4 * Real.exp (2 * L) →
      L ^ (-(3 / 4 : ℝ)) ≤ c * mrtVKRadius (2 * t) / mrtVKWeight 1 (2 * t) ∧
      (mrtVKWeight 1 (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ L ^ 2 := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound
    (show 0 < c / 12 by positivity)
  have hd := mrt_VK_log_square_decay (a := 2) (by norm_num)
  filter_upwards [he, hd, eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (Real.log 11)] with L he hd hL1 hL11
  intro t ht
  have hL : 0 < L := (Real.exp_pos 1).trans_le hL1
  have hLge : 1 ≤ L := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL).mpr hL1
  have hH : 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    linarith [Real.exp_one_lt_d9, abs_nonneg (2 * t)]
  have hHp := mrt_VKLog_pos (2 * t)
  have hHup := mrt_sparse_contour_height hL11 hL.le ht
  have hW : mrtVKWeight 1 (2 * t) ≤ 4 * Real.log L := by
    have hh := Real.log_le_log hHp hHup
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hL.ne'] at hh
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    simp only [mrtVKWeight, Nat.cast_one, Real.log_one, add_zero]
    linarith
  have hW0 : 0 < mrtVKWeight 1 (2 * t) :=
    zero_lt_one.trans_le (mrt_VKWeight_ge_one (q := 1) hH)
  have hpow : (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ 3 * L ^ (2 / 3 : ℝ) := by
    apply (Real.rpow_le_rpow hHp.le hHup (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hL.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hLge), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL _)] at he
  have hp : (L ^ (-(3 / 4 : ℝ)) * (4 * Real.log L)) * (3 * L ^ (2 / 3 : ℝ)) ≤ c := by
    have hid : L ^ (-(3 / 4 : ℝ)) * L ^ (2 / 3 : ℝ) = (L ^ (1 / 12 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hL, ← Real.rpow_neg hL.le]
      congr 1
      norm_num
    calc
      _ = 12 * Real.log L * (L ^ (1 / 12 : ℝ))⁻¹ := by rw [← hid]; ring
      _ ≤ 12 * ((c / 12) * L ^ (1 / 12 : ℝ)) * (L ^ (1 / 12 : ℝ))⁻¹ := by gcongr
      _ = c := by field_simp
  refine ⟨?_, ?_⟩
  · apply (le_div_iff₀ hW0).mpr
    rw [mrtVKRadius, Real.rpow_neg hHp.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hHp _)).mpr
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hL.le _))
      hpow (Real.rpow_nonneg hHp.le _) (by positivity)).trans hp
  · have hs : (mrtVKWeight 1 (2 * t)) ^ 2 ≤ 16 * (Real.log L) ^ 2 := by nlinarith
    have hh := mul_le_mul hs hpow (Real.rpow_nonneg hHp.le _) (by positivity)
    have hd' : 512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (2 : ℕ) := by
      simpa only [Real.rpow_two] using hd
    apply hh.trans
    calc
      16 * (Real.log L) ^ 2 * (3 * L ^ (2 / 3 : ℝ)) =
          (3 / 32 : ℝ) * (512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ)) := by ring
      _ ≤ (3 / 32 : ℝ) * ((1 / 2 : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hd' (by norm_num)
      _ ≤ L ^ 2 := by nlinarith [sq_nonneg L]

end TwoPointCorrelations

end OAI
end U55_22
