import AllScalesEPSElliott.LowFrequency.TauSmoothClassSum
import AllScalesEPSElliott.LowFrequency.SmoothPairTestTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real Filter
open scoped Classical

noncomputable section

/-- Retained pairs for the model comparison, before imposing equality of odd parts. -/
def tauRetainedPairs (w : ℕ) (T H : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc 1 ⌊T⌋₊) ×ˢ (Icc 1 ⌊T⌋₊)).filter fun j =>
    admissibleSmoothPair w j ∧ (tau j.1 : ℝ) ≤ H ∧ (tau j.2 : ℝ) ≤ H

private theorem retained_mem {w : ℕ} {T H : ℝ} {j : ℕ × ℕ} :
    j ∈ tauRetainedPairs w T H ↔ admissibleSmoothPair w j ∧ (j.1 : ℝ) ≤ T ∧
      (j.2 : ℝ) ≤ T ∧ (tau j.1 : ℝ) ≤ H ∧ (tau j.2 : ℝ) ≤ H := by
  simp only [tauRetainedPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1,hT⟩,⟨_,hT'⟩⟩,ha,hH,hH'⟩
    have hT0 : 0 ≤ T := (Nat.floor_pos.mp (h1.trans hT)).trans' (by norm_num)
    exact ⟨ha,(Nat.le_floor_iff hT0).mp hT,(Nat.le_floor_iff hT0).mp hT',hH,hH'⟩
  · rintro ⟨ha,hT,hT',hH,hH'⟩
    exact ⟨⟨⟨Nat.pos_of_ne_zero ha.1,Nat.le_floor hT⟩,
      ⟨Nat.pos_of_ne_zero ha.2.1,Nat.le_floor hT'⟩⟩,ha,hH,hH'⟩

theorem tauRetainedPairs_class {w : ℕ} {T H : ℝ} {j : ℕ × ℕ}
    (hj : j ∈ tauRetainedPairs w T H) :
    admissibleSmoothPair w j ∧ (tauOddMatch j → j ∈ tauClasses T H) := by
  obtain ⟨ha,hT,hT',hH,hH'⟩ := retained_mem.mp hj
  refine ⟨ha, fun hm => ?_⟩
  simp only [tauClasses, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨Nat.pos_of_ne_zero ha.1,Nat.le_floor hT⟩,
    ⟨Nat.pos_of_ne_zero ha.2.1,Nat.le_floor hT'⟩⟩,ha.2.2.1,hH,hH',hm⟩

private theorem model_loss_count {w N : ℕ} {T H : ℝ} :
    let S := tauRetainedPairs w T H
    let I := Ico N (2*N)
    let E := I.filter (fun n => dyadicSmoothPair w n ∉ S)
    N*(1 - ∑ j ∈ S, smoothPairModelMass w j) ≤ (E.card : ℝ) +
      ∑ j ∈ S, |(smoothPairDyadicCount N w j : ℝ)-N*smoothPairModelMass w j| := by
  intro S I E
  let G := I.filter (fun n => dyadicSmoothPair w n ∈ S)
  have hG : (∑ j ∈ S, (smoothPairDyadicCount N w j : ℝ)) = G.card := by
    exact_mod_cast (by simpa only [smoothPairDyadicCount, dyadicSmoothPair, Prod.mk.injEq, I, G,
      Prod.ext_iff] using sum_card_fiberwise_eq_card_filter I S (dyadicSmoothPair w))
  have hi : I.card = N := by simp [I, Nat.card_Ico]; omega
  have htot : (G.card : ℝ) + E.card = N := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=I) (fun n => dyadicSmoothPair w n ∈ S)).trans hi
  have hd := abs_sum_le_sum_abs (fun j => (smoothPairDyadicCount N w j : ℝ)-N*smoothPairModelMass w j) S
  rw [sum_sub_distrib, ← mul_sum, hG] at hd
  linarith only [htot, (le_abs_self _).trans hd]

private theorem empirical_loss {w N : ℕ} {T H : ℝ} (hN : 0 < N) :
    let I := Ico N (2*N)
    let E := I.filter (fun n => dyadicSmoothPair w n ∉ tauRetainedPairs w T H)
    let D := (range (2*N)).filter (fun k => H < (tau (smoothPart w (k+1)) : ℝ))
    E.card ≤ (smoothExceptional (2*N) w T).card + (D.card+D.card) := by
  intro I E D
  let F := I.filter (fun n => H < (tau (smoothPart w n):ℝ) ∨ H < (tau (smoothPart w (n+1)):ℝ))
  have hs : E ⊆ smoothExceptional (2*N) w T ∪ F := by
    intro n hn
    obtain ⟨hi, hnS⟩ := mem_filter.mp hn
    have hb := mem_Ico.mp hi
    have hn0 : 0 < n := hN.trans_le hb.1
    by_cases hs : T < (smoothPart w n : ℝ) ∨ T < (smoothPart w (n+1) : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,hb.2.le⟩,hs⟩)
    push Not at hs
    refine mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)
    by_contra! hh
    exact hnS (retained_mem.mpr ⟨dyadicSmoothPair_admissible hn0,hs.1,hs.2,hh⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (tau_shifted_divisor_tail w N hN H) _))

/-- Apply the finite sieve on an auxiliary interval with arbitrarily large left endpoint.
The known Rankin and divisor tails on that interval then control the missing mass of
the fixed finite family of model atoms. -/
theorem tau_retained_model_tail (hM : MertensInput) (hF : FundamentalSieveLemmaInput)
    (hR : SmoothNumberTailInput) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∀ T H : ℝ, (w:ℝ) ≤ T → 1 ≤ H →
      1 - ∑ j ∈ tauRetainedPairs w T H, smoothPairModelMass w j ≤
        C*(exp (-c*log T/log w) + log w/H) := by
  obtain ⟨K,hK,hS⟩ := smoothPairSieve_truncated_l1 hF
  obtain ⟨B,hB,c,hc,hsize⟩ := global_smooth_deletion hR
  obtain ⟨A,hA,hdiv⟩ := smooth_tau_truncation hM
  refine ⟨3*B+4*A+K,by positivity,c,hc,?_⟩
  filter_upwards [hdiv,eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)]
    with w hw hw2 hwlog T H hwT hH
  change 1 ≤ log (w : ℝ) at hwlog
  let v := max 8 (log H)
  have hv : 8 ≤ v := le_max_left ..
  have hv0 : 0 < v := by linarith only [hv]
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨N, hN, hTN, hnv, hwc, hTc⟩ : ∃ N : ℕ, 1 < (N:ℝ) ∧ T ≤ N ∧
      4*v ≤ log N ∧ (w:ℝ) ≤ N^(1/v^2 : ℝ) ∧ T ≤ N^(1/v:ℝ) := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [hnat.eventually_gt_atTop 1, hnat.eventually_ge_atTop T,
      (tendsto_log_atTop.comp hnat).eventually_ge_atTop (4*v),
      ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/v^2)).comp hnat).eventually_ge_atTop w,
      ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/v)).comp hnat).eventually_ge_atTop T]
      with n h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩
  let S := tauRetainedPairs w T H
  let I := Ico N (2*N)
  let E := I.filter (fun n => dyadicSmoothPair w n ∉ S)
  let D := (range (2*N)).filter (fun k => H < (tau (smoothPart w (k+1)) : ℝ))
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans hN
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have htv := hS hv (by linarith only [hnv]) hw2 hwc S (fun j hj =>
    ⟨(retained_mem.mp hj).1,(retained_mem.mp hj).2.1.trans hTc,(retained_mem.mp hj).2.2.1.trans hTc⟩)
  have hh := hsize (2*N) w T hw2 hwT (by push_cast; linarith only [hTN,hN])
  have hE := empirical_loss (w:=w) (T:=T) (H:=H) (by exact_mod_cast hN0)
  have hD := hw (2*N) H hH0
  change (D.card : ℝ) ≤ _ at hD
  change E.card ≤ _ + (D.card+D.card) at hE
  have hE' : (E.card : ℝ) ≤ (smoothExceptional (2*N) w T).card + (D.card+(D.card:ℝ)) :=
    by exact_mod_cast hE
  push_cast at hh hD
  let M := exp (-c*log T/log w)
  have hcut : (smoothExceptional (2*N) w T).card ≤ 3*B*N*M := by
    apply hh.trans (mul_le_mul_of_nonneg_right _ (exp_pos _).le)
    nlinarith only [mul_le_mul_of_nonneg_left hN.le hB.le]
  have hvex : exp (-v) ≤ log w/H := by
    calc exp (-v) ≤ exp (-log H) := exp_le_exp.mpr (neg_le_neg (le_max_right ..))
         _ = 1/H := by rw [exp_neg,exp_log hH0,one_div]
         _ ≤ _ := div_le_div_of_nonneg_right hwlog hH0.le
  have htv' := htv.trans (mul_le_mul_of_nonneg_left hvex (by positivity : 0 ≤ K*N))
  have hbase := (model_loss_count (w:=w) (N:=N) (T:=T) (H:=H)).trans (add_le_add hE' htv')
  change (N:ℝ)*(1 - ∑ j ∈ S, smoothPairModelMass w j) ≤ _ at hbase
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ hN0
  have hp1 : 0 ≤ M := (exp_pos _).le
  have hp2 : 0 ≤ log w/H := div_nonneg (by linarith only [hwlog]) hH0.le
  have hD' : (D.card:ℝ) ≤ 2*A*N*(log w/H) := hD.trans_eq (by ring)
  change _ ≤ (N:ℝ)*((3*B+4*A+K)*(M+log w/H))
  calc
    _ ≤ 3*B*N*M + (2*A*N*(log w/H)+2*A*N*(log w/H)) + K*N*(log w/H) := by
      linarith only [hbase,hcut,hD']
    _ ≤ _ := by
      nlinarith only [mul_nonneg (mul_nonneg hN0.le (show 0 ≤ 4*A+K by positivity)) hp1,
        mul_nonneg (mul_nonneg hN0.le (show 0 ≤ 3*B by positivity)) hp2]

/-- In the Stage 1 scaling the Rankin tail is already at most U⁻¹. -/
theorem tau_tail_scales {c : ℝ} (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop,
      let w := ⌊U⌋₊
      let T := exp (U^(1/4:ℝ))
      (w:ℝ) ≤ T ∧ exp (-c*log T/log w) ≤ 1/U ∧ log w/U ≤ 1/U^(5/8:ℝ) := by
  have hsmall := isLittleO_log_rpow_atTop (r:=1/8) (by norm_num)
  filter_upwards [eventually_ge_atTop (3:ℝ),hsmall.bound hc,hsmall.bound one_pos]
    with U hU hb hb' w T
  have hU1 : 1 ≤ U := by linarith only [hU]
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hw2 : 2 ≤ w := Nat.le_floor (by change (2:ℝ) ≤ U; linarith only [hU])
  have hwp : (1:ℝ) < w := by exact_mod_cast (show 1 < w by omega)
  have hw := Nat.floor_le hU0.le
  have hlog := log_le_log (zero_lt_one.trans hwp) hw
  have hp := rpow_pos_of_pos hU0 (1/8:ℝ)
  have hp' : U^(1/8:ℝ) ≤ U^(1/4:ℝ) := rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hU1), abs_of_pos hp, one_mul] at hb hb'
  have hUT : U ≤ T := (log_le_iff_le_exp hU0).mp (hb'.trans hp')
  refine ⟨hw.trans hUT, ?_, ?_⟩
  · rw [show log T = U^(1/4:ℝ) from log_exp _, show 1/U = exp (-log U) by rw [exp_neg, exp_log hU0, one_div], neg_mul,
      neg_div, exp_le_exp, neg_le_neg_iff, le_div_iff₀ (log_pos hwp)]
    have hm := mul_le_mul hb (hlog.trans hb') (log_pos hwp).le (mul_pos hc hp).le
    rwa [mul_assoc, ← Real.rpow_add hU0, show (1/8:ℝ)+1/8=1/4 by norm_num] at hm
  · rw [div_le_div_iff₀ hU0 (rpow_pos_of_pos hU0 _), one_mul]
    apply (mul_le_mul_of_nonneg_right (hlog.trans hb') (rpow_nonneg hU0.le _)).trans
    rw [← rpow_add hU0]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1/8:ℝ)+5/8 ≤ 1)

/-- Model mass missing after both tiny-prime cutoffs on the prescribed Stage 1 scales. -/
theorem tau_retained_model_tail_at_scale (hM : MertensInput) (hF : FundamentalSieveLemmaInput)
    (hR : SmoothNumberTailInput) :
    ∃ C > (0:ℝ), ∀ᶠ U : ℝ in atTop, 1 - ∑ j ∈ tauRetainedPairs ⌊U⌋₊ (exp (U^(1/4:ℝ))) U,
      smoothPairModelMass ⌊U⌋₊ j ≤ C/U^(5/8:ℝ) := by
  obtain ⟨C,hC,c,hc,he⟩ := tau_retained_model_tail hM hF hR
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually he, tau_tail_scales hc, eventually_ge_atTop (1:ℝ)]
    with U h hsc hU
  have hU0 := zero_lt_one.trans_le hU
  have hr : U^(5/8:ℝ) ≤ U := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hU (by norm_num : (5/8:ℝ) ≤ 1)
  have hb := one_div_le_one_div_of_le (rpow_pos_of_pos hU0 _) hr
  exact (h _ _ hsc.1 hU).trans ((mul_le_mul_of_nonneg_left (add_le_add (hsc.2.1.trans hb)
    hsc.2.2) hC.le).trans_eq (by ring))

end
end AllScalesEPSElliott
