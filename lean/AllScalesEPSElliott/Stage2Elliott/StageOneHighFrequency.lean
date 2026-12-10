import AllScalesEPSElliott.Stage2Elliott.MainTheorem
import AllScalesEPSElliott.LowFrequency.TauArithmeticPrefix
import AllScalesEPSElliott.Community.ClassicalPNTPrimeSumProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Filter Real
open scoped Classical ComplexConjugate

noncomputable section

/-- Difference of the two closed prefix sums, with the two endpoint terms of
the half-open dyadic interval restored. -/
theorem elliott_half_open_dyadic {N l t : ℕ} (hN : 0 < N) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) :
    ‖∑ n ∈ Ico N (2*N), if n ≡ t [MOD l] then f n*g (n+1) else 0‖ ≤
      ‖elliottProgressionSum f g ((2*N:ℕ):ℝ) 1 l t‖ +
        ‖elliottProgressionSum f g (N:ℝ) 1 l t‖ + 2 := by
  let F (n : ℕ) : ℂ := if n ≡ t [MOD l] then f n*g (n+1) else 0
  have hnorm {n : ℕ} (hn : 0 < n) : ‖F n‖ ≤ 1 := by
    dsimp [F]; split
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 n hn)).trans (hg.2.1 _ n.succ_pos)
    · simp
  have hP (x : ℕ) (hx : 0 < x) : elliottProgressionSum f g (x:ℝ) 1 l t =
      (∑ n ∈ Ico 1 x, F n) + F x := by
    simp only [elliottProgressionSum, Nat.floor_natCast, Int.natCast_modEq_iff, ← Ico_succ_right_eq_Icc]
    exact sum_Ico_succ_top hx F
  have hsum := sum_Ico_consecutive F hN (show N ≤ 2*N by omega)
  have he : (∑ n ∈ Ico N (2*N), F n) = (elliottProgressionSum f g ((2*N:ℕ):ℝ) 1 l t -
      elliottProgressionSum f g (N:ℝ) 1 l t) + (F N-F (2*N)) := by
    rw [hP _ (by omega),hP _ hN,← hsum]
    abel
  change ‖∑ n ∈ Ico N (2*N),F n‖ ≤ _
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
    (by linarith only [hnorm hN,hnorm (n:=2*N) (by omega)]))

private theorem prefix_high_rate {A lam C c : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hcA : c ≤ lam/A) (hcd : c ≤ lam/640)
    (hrate : ElliottUnnormalizedRate A lam C) {N : ℕ} {X : ℝ} (hX : 3 ≤ X)
    (hNX : (N:ℝ) ≤ X) (hN : 1 < (N:ℝ)) (hU : 1 ≤ log (log N))
    (hdist : ∀ w α : ℝ, ∀ f : ℕ → ℂ, w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| →
      |α| ≤ 1/2 → (∀ p, p.Prime → ‖f p‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α^2*log (log X)) (sqrt (log (log X)))/16 ≤ elliottMStar f X)
    {a : ℝ} (ha : 1/(log (log N))^(1/4:ℝ) ≤ |a|) (ha' : |a| ≤ 1/2)
    {l t : ℕ} (hl : 0 < l) {f g : ℕ → ℂ} (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g)
    (hfp : ∀ p : ℕ, p.Prime → ⌊log (log N)⌋₊ < p → f p = additiveChar a 1) :
    ‖elliottProgressionSum f g X 1 l t‖ ≤ C*X*exp (-c*sqrt (log (log N))) := by
  let U := log (log N)
  let V := log (log X)
  have hu : 0 < U := zero_lt_one.trans_le hU
  have hx : 1 < X := by linarith only [hX]
  have huv : U ≤ V := log_le_log (log_pos hN) (log_le_log (zero_lt_one.trans hN) hNX)
  have hw : (⌊U⌋₊:ℝ) ≤ V := (Nat.floor_le hu.le).trans huv
  have hsmall := rpow_le_rpow_of_nonpos hu huv (by norm_num : (-(1/4):ℝ) ≤ 0)
  have ha0 : V^(-(1/4):ℝ) ≤ |a| := hsmall.trans (by simpa only [rpow_neg hu.le,one_div] using ha)
  have hprime (p : ℕ) (hp : p.Prime) := hf.2.1 p hp.pos
  have hd := hdist _ a f hw ha0 ha' hprime (fun p hp h => hfp p hp (by exact_mod_cast h))
  have hm : sqrt U / 16 ≤ elliottMStar f X := (div_le_div_of_nonneg_right
    ((sqrt_le_sqrt huv).trans (le_max_right ..)) (by norm_num)).trans hd
  have hL := (elliott_scale_range hX hA (by norm_num : 0 ≤ (1/40:ℝ)) hprime).1
  have H := hrate X hX f g hf hg 1 l t le_rfl (by
    simpa only [Nat.cast_one] using one_le_rpow hL (by norm_num : 0 ≤ (1/100:ℝ))) hl
  have hpow : (elliottScaleL A (1/40) f X)^(-lam) ≤ exp (-c*sqrt U) := by
    rw [elliott_scale_absorption hx hlam.le]
    apply max_le
    · rw [rpow_def_of_pos (log_pos hx),exp_le_exp]
      have hl := div_nonneg hlam.le (zero_le_one.trans hA)
      have hroot : sqrt U ≤ U := sqrt_le_self_iff.mpr (Or.inr hU)
      have hbound := mul_le_mul_of_nonneg_left (hroot.trans huv) hl
      have hcoef := mul_le_mul_of_nonneg_right hcA (sqrt_nonneg U)
      change V*(-lam/A) ≤ -c*sqrt U
      linarith only [hbound,hcoef,show V*(-lam/A) = -(lam/A*V) by ring]
    · rw [exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_left hm hlam.le
      have h₂ := mul_le_mul_of_nonneg_right hcd (sqrt_nonneg U)
      linarith only [h₁,h₂]
  have H' := mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hpow hC))
    (zero_lt_one.trans hx).le
  convert H' using 1 <;> field_simp [(zero_lt_one.trans hx).ne']
  ring

/-- All progression moduli are admissible in the unnormalized dyadic estimate. -/
theorem stage1_progression_of_elliott_rate (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) {A lam C : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) (hC : 0 < C)
    (hrate : ElliottUnnormalizedRate A lam C) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      tauProgressionEstimate N ⌊U⌋₊ (U^(1/4:ℝ)) (B*N*exp (-c*sqrt U)) := by
  let c := min 1 (min (lam/A) (lam/640))
  have hc : 0 < c := lt_min one_pos (lt_min (div_pos hlam (zero_lt_one.trans_le hA)) (by positivity))
  refine ⟨c,hc,3*C+2,by positivity,?_⟩
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (elliott_high_frequency_distance hM hV hP)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop X₀,
    hut.eventually_ge_atTop 1,eventually_ge_atTop (3:ℕ)]
    with N hcut hU hN U a ha ha' l hl _ t _ f g hf hg hfp
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 1 < (N:ℝ) := by linarith only [hN']
  have hc₁ : c ≤ lam/A := (min_le_right ..).trans (min_le_left ..)
  have hc₂ : c ≤ lam/640 := (min_le_right ..).trans (min_le_right ..)
  have sumBound (Y : ℕ) (hy : N ≤ Y) : ‖elliottProgressionSum f g (Y:ℝ) 1 l t‖ ≤
      C*Y*exp (-c*sqrt U) := by
    have hY : (N:ℝ) ≤ Y := by exact_mod_cast hy
    exact prefix_high_rate hA hlam hC.le hc₁ hc₂ hrate (hN'.trans hY) hY hn hU
      (hX₀ _ (hcut.trans hY)) ha ha' hl hf hg hfp
  have h₂ := sumBound (2*N) (by omega)
  have h₁ := sumBound N le_rfl
  have hdom : 1 ≤ (N:ℝ)*exp (-c*sqrt U) := by
    have hle : c*sqrt U ≤ log N := (mul_le_of_le_one_left (sqrt_nonneg _) (min_le_left ..)).trans
      ((sqrt_le_self_iff.mpr (Or.inr hU)).trans (log_le_self (log_pos hn).le))
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    exact (exp_le_exp.mpr hle).trans_eq (exp_log (zero_lt_one.trans hn))
  apply (elliott_half_open_dyadic (by omega : 0<N) f g hf hg).trans
  push_cast at h₂ ⊢
  linarith only [h₁,h₂,hdom]

private def modePhase (mode : PrimeCountMode) (a : ℝ) (n : ℕ) :=
  additiveChar a (modeCount mode n)

private theorem modePhase_mul (mode : PrimeCountMode) (a : ℝ) :
    IsOneBoundedMultiplicative (modePhase mode a) := by
  refine ⟨?_,fun n _ => (Complex.norm_exp_ofReal_mul_I _).le,?_⟩
  · cases mode <;> simp [modePhase,modeCount,bigOmega,omega,additiveChar]
  · intro m n hm hn hc
    have he : modeCount mode (m*n) = modeCount mode m + modeCount mode n := by
      cases mode
      · exact ArithmeticFunction.cardFactors_mul hm.ne' hn.ne'
      · simp [modeCount,omega,Nat.primeFactors_mul hm.ne' hn.ne',card_union_of_disjoint hc.disjoint_primeFactors]
    simp only [modePhase,he,additiveChar,Nat.cast_add,Int.cast_add,← Complex.exp_add]
    congr 1; push_cast; ring

private theorem modePhase_prime (mode : PrimeCountMode) (a : ℝ) {p : ℕ} (hp : p.Prime) :
    modePhase mode a p = additiveChar a 1 := by
  cases mode <;> simp [modePhase,modeCount,bigOmega,omega,hp.primeFactors,ArithmeticFunction.cardFactors_apply_prime hp]

private theorem phase_conj (a : ℝ) (x : ℤ) : conj (additiveChar a x) = additiveChar (-a) x := by
  simp only [additiveChar, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

/-- Both high-frequency inputs of the Stage 1 assembly follow with the same constants. -/
theorem stage1_high_frequency_of_elliott_rate (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) {A lam C : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam)
    (hC : 0 < C) (hrate : ElliottUnnormalizedRate A lam C) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      (∀ (mode : PrimeCountMode) (a : ℝ), 1/U^(1/4:ℝ) ≤ |a| → |a| ≤ 1/2 →
        ‖dyadicPhaseCorrelation N mode a‖ ≤ B*exp (-c*sqrt U)) ∧
      tauProgressionEstimate N ⌊U⌋₊ (U^(1/4:ℝ)) (B*N*exp (-c*sqrt U)) := by
  obtain ⟨c,hc,B,hB,H⟩ := stage1_progression_of_elliott_rate hM hV hP hA hlam hC hrate
  refine ⟨c,hc,B,hB,?_⟩
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [H,eventually_gt_atTop (0:ℕ),hut.eventually_ge_atTop (0:ℝ)] with N hN hn hu U
  change 0 ≤ U at hu
  refine ⟨?_,hN⟩
  intro mode a ha ha'
  have hmod : ((1:ℕ):ℝ) ≤ exp (4*U^(1/4:ℝ)) := by
    simp only [Nat.cast_one,one_le_exp_iff]
    positivity
  have hh := hN a ha ha' 1 one_pos hmod 0 one_pos (modePhase mode a) (modePhase mode (-a))
    (modePhase_mul mode a) (modePhase_mul mode (-a)) (fun p hp _ => modePhase_prime mode a hp)
  simp only [Nat.modEq_one,ite_true] at hh
  rw [dyadicPhaseCorrelation,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (N:ℝ)⁻¹*(B*N*exp (-c*sqrt U)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [phase_conj,modePhase] using hh
    _ = _ := by field_simp

/-- Recover the unnormalized prefix bound used in dyadic subtraction from
the normalized progression theorem. Beyond its modulus window a direct
count suffices, with exponent at most ε. -/
private theorem high_frequency_rate_from_normalized {A ε β C : ℝ} (hA : 1000 ≤ A)
    (hε : 0 < ε) (hβ : 0 < β) (hC : 0 < C)
    (H : ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ, ElliottMultiplicative f → ElliottMultiplicative g →
      ∀ (h l : ℕ) (b : ℤ), let L := elliottScaleL A (1/40) f X
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) ≤ L^ε →
      (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ C*elliottError A (1/40) β f X) :
    ∃ γ > (0:ℝ), ∃ B > (0:ℝ), ElliottUnnormalizedRate A γ B := by
  let γ := min (1/100 : ℝ) (min ε β)
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min hε hβ)
  let B := max (2*C) 2
  refine ⟨γ,hγ,B,zero_lt_two.trans_le (le_max_right ..),?_⟩
  intro X hX f g hf hg h l b hh hh' hl
  let L := elliottScaleL A (1/40) f X
  have hXp : 0 < X := by linarith only [hX]
  obtain ⟨hL,hlx,_⟩ := elliott_scale_range hX (by linarith only [hA])
    (by norm_num : (0:ℝ) ≤ 1/40) (fun p hp => hf.2.1 p hp.pos)
  change 1 ≤ L at hL
  change L ≤ X at hlx
  have hp := zero_lt_one.trans_le hL
  have hz : 0 ≤ L^(-γ) := rpow_nonneg hp.le _
  by_cases hmod : (l:ℝ) ≤ L^ε
  · have hc := H X hX f g (Or.inl hf) (Or.inl hg) h l b hh hh' hl hmod
    have hm := elliott_scale_absorption (A:=A) (κ:=1/40) (by linarith only [hX] : 1<X) hβ.le f
    change L^(-β) = _ at hm
    have hsum : elliottError A (1/40) β f X ≤ 2*L^(-β) := by
      unfold elliottError
      rw [hm,two_mul]
      exact add_le_add (le_max_right ..) (le_max_left ..)
    have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl
    have hdiv := div_le_div_of_nonneg_right hlr hXp.le
    have hγβ : γ ≤ β := (min_le_right ..).trans (min_le_right ..)
    calc
      _ ≤ (l/X)*‖elliottProgressionSum f g X h l b‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ ≤ C*(2*L^(-β)) := hc.trans (mul_le_mul_of_nonneg_left hsum hC.le)
      _ = (2*C)*L^(-β) := by ring
      _ ≤ B*L^(-γ) := mul_le_mul (le_max_left ..) (rpow_le_rpow_of_exponent_le hL (neg_le_neg hγβ))
        (rpow_nonneg hp.le _) (zero_le_two.trans (le_max_right ..))
  · have hγε : γ ≤ ε := (min_le_right ..).trans (min_le_left ..)
    have hmod' := (rpow_le_rpow_of_exponent_le hL hγε).trans (le_of_not_ge hmod)
    have htr := large_modulus_unnormalized hXp hp hf.2.1 hg.2.1 h l b hmod'
    have hγ₁ : γ ≤ 1 := (min_le_left ..).trans (by norm_num : (1/100:ℝ) ≤ 1)
    have hXinv : 1/X ≤ L^(-γ) := by
      rw [one_div,rpow_neg hp.le]
      exact inv_anti₀ (rpow_pos_of_pos hp γ) ((rpow_le_self_of_one_le hL hγ₁).trans hlx)
    calc
      _ ≤ 2*L^(-γ) := by linarith only [htr,hXinv]
      _ ≤ B*L^(-γ) := mul_le_mul_of_nonneg_right (le_max_right ..) hz

theorem stage1_high_frequency_from_stage2 (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      (∀ (mode : PrimeCountMode) (a : ℝ), 1/U^(1/4:ℝ) ≤ |a| → |a| ≤ 1/2 →
        ‖dyadicPhaseCorrelation N mode a‖ ≤ B*exp (-c*sqrt U)) ∧
      tauProgressionEstimate N ⌊U⌋₊ (U^(1/4:ℝ)) (B*N*exp (-c*sqrt U)) := by
  obtain ⟨A,hA,ε,hε,β,hβ,D,hD,Hnorm⟩ := uniform_quantitative_binary_elliott_normalized hθ hMRT h007
  obtain ⟨lam,hl,C,hC,H⟩ := high_frequency_rate_from_normalized hA hε hβ hD Hnorm
  exact stage1_high_frequency_of_elliott_rate proved_mertens_input hV
    (classical_pnt_prime_sum_of_mod_five hθ) (by linarith only [hA]) hl hC H

end
end AllScalesEPSElliott
