import AllScalesEPSElliott.TruncatedPadding.PrimeBands
import AllScalesEPSElliott.TruncatedPadding.MassRetention
import Mathlib.Algebra.Order.Floor.Semifield

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Real

noncomputable section

def effectiveBandMass (P : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, r p / p

def bandDefect (P : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (1 - r p) / p

def effectivePaddingMass (Q : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ p ∈ Q, (1 + 4 * r p / p)

theorem effectiveBandMass_add_defect (P : Finset ℕ) (r : ℕ → ℝ) :
    effectiveBandMass P r + bandDefect P r = primeMass P := by
  rw [effectiveBandMass,bandDefect,primeMass,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

/-- Pair amplitude defects on disjoint bands are paid for once by the two prime defects. -/
theorem sum_bandDefect_le (S : Finset ℕ) (P : ℕ → Finset ℕ) (R : Finset ℕ)
    (hP : ∀ i ∈ S, P i ⊆ R) (hd : (S : Set ℕ).PairwiseDisjoint P)
    (r₁ r₂ : ℕ → ℝ) (h₁ : ∀ p ∈ R, r₁ p ∈ Set.Icc 0 1)
    (h₂ : ∀ p ∈ R, r₂ p ∈ Set.Icc 0 1) :
    ∑ i ∈ S, bandDefect (P i) (fun p => r₁ p * r₂ p) ≤
      bandDefect R r₁ + bandDefect R r₂ := by
  dsimp only [bandDefect]
  rw [← Finset.sum_biUnion hd, ← sum_add_distrib]
  have hsub : S.biUnion P ⊆ R := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact hP i hi hp
  refine (sum_le_sum (g := fun p : ℕ => (1 - r₁ p) / p + (1 - r₂ p) / p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro p hp
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h₁ _ (hsub hp)).2)
      (sub_nonneg.mpr (h₂ _ (hsub hp)).2)]
  · intro p hp _
    exact add_nonneg (div_nonneg (sub_nonneg.mpr (h₁ _ hp).2) (Nat.cast_nonneg p))
      (div_nonneg (sub_nonneg.mpr (h₂ _ hp).2) (Nat.cast_nonneg p))

theorem selected_band_count (L W : ℝ) :
    bandCount L W / 2 = ⌊log L / (2400 * W)⌋₊ := by
  unfold bandCount
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  ring

/-- Exact floor guard for the selection of half the original prime bands. -/
theorem good_band_selection {L W : ℝ} (hW : 10 ≤ W) (hM : 25 ≤ bandCount L W)
    (E : ℕ → ℝ) (hE : ∀ i < bandCount L W, 0 ≤ E i)
    (hs : ∑ i ∈ range (bandCount L W), E i ≤ 2 * (1 / (200000 * W)) * log L) :
    let M := bandCount L W
    let bad := (range M).filter (fun i => W / 100 < E i)
    8 * bad.card ≤ M ∧ ∃ S ⊆ range M, S.card = M / 2 ∧ ∀ i ∈ S, E i ≤ W / 100 := by
  intro M bad
  have hWpos : 0 < W := by linarith only [hW]
  have hbad : bad ⊆ range M := filter_subset _ _
  have hsum : bad.card * (W / 100) ≤ ∑ i ∈ range M, E i := by
    calc
      _ = ∑ _i ∈ bad, W / 100 := by simp
      _ ≤ ∑ i ∈ bad, E i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbad fun i hi _ => hE i (mem_range.mp hi)
  have hx : log L < ((M : ℝ)+1)*(1200*W) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (log L / (1200*W)))
  have H := mul_le_mul_of_nonneg_right (hsum.trans hs) (show 0 ≤ 200000*W by positivity)
  have hx' : (bad.card:ℝ)*W*W ≤ (6/5:ℝ)*((M:ℝ)+1)*W := by
    field_simp at H
    nlinarith only [H,hx]
  have hcount := le_of_mul_le_mul_right hx' hWpos
  have hm : (25:ℝ) ≤ M := by exact_mod_cast hM
  have hb : 8*bad.card ≤ M := by
    exact_mod_cast (show 8*(bad.card:ℝ) ≤ M by
      nlinarith only [hm,hcount,mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg bad.card)])
  refine ⟨hb,?_⟩
  have hcard := card_sdiff_of_subset hbad
  rw [card_range] at hcard
  obtain ⟨S,hS,heq⟩ := exists_subset_card_eq (show M / 2 ≤ ((range M) \ bad).card by omega)
  refine ⟨S,fun i hi => (mem_sdiff.mp (hS hi)).1,heq,?_⟩
  intro i hi
  obtain ⟨hr,hn⟩ := mem_sdiff.mp (hS hi)
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hr,h⟩)

/-- Defect-sum control of the logarithmic loss across the selected bands. -/
theorem good_band_euler_ratio (S : Finset ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℝ)
    {W : ℝ} (hW : 0 < W) (hV : ∀ i ∈ S, W ≤ primeMass (P i))
    (hE : ∀ i ∈ S, bandDefect (P i) r ∈ Set.Icc 0 (W/100)) :
    log ((∏ i ∈ S, primeMass (P i)) / ∏ i ∈ S, effectiveBandMass (P i) r) ≤
      100 / (99*W) * ∑ i ∈ S, bandDefect (P i) r := by
  have he (i : ℕ) (hi : i ∈ S) : 0 < effectiveBandMass (P i) r := by
    linarith only [effectiveBandMass_add_defect (P i) r, hV i hi,(hE i hi).2,hW]
  rw [Real.log_div (prod_pos fun i hi => hW.trans_le (hV i hi)).ne' (prod_pos he).ne',
    Real.log_prod (fun i hi => (hW.trans_le (hV i hi)).ne'),
    Real.log_prod (fun i hi => (he i hi).ne'), ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have hv := hV i hi
  have hd := hE i hi
  have heq := effectiveBandMass_add_defect (P i) r
  rw [← Real.log_div (hW.trans_le hv).ne' (he i hi).ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hW.trans_le hv) (he i hi))).trans
  rw [div_sub_one (he i hi).ne', ← heq, add_sub_cancel_left, div_le_iff₀ (he i hi)]
  have hh : 99*W ≤ 100*effectiveBandMass (P i) r := by linarith only [hd.2,hv,heq]
  have ht := mul_le_mul_of_nonneg_right hh hd.1
  field_simp
  linarith only [ht]

/-- The unphased padding mass and the effective divisor mass have a primewise ratio. -/
theorem padding_euler_ratio (Q : Finset ℕ) (r : ℕ → ℝ)
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p ∈ Q, r p ∈ Set.Icc 0 1) :
    log (paddingMass Q / effectivePaddingMass Q r) =
        ∑ p ∈ Q, log (1 + 4*(1-r p)/((p:ℝ)+4*r p)) ∧
    log (paddingMass Q / effectivePaddingMass Q r) ≤ 4 * bandDefect Q r := by
  have hp (p : ℕ) (h : p ∈ Q) : 0 < (p:ℝ) := by exact_mod_cast hQ p h
  have he (p : ℕ) (h : p ∈ Q) : 0 < 1 + 4*r p/(p:ℝ) := by
    have := (hr p h).1
    positivity
  have heq : log (paddingMass Q / effectivePaddingMass Q r) =
      ∑ p ∈ Q, log (1 + 4*(1-r p)/((p:ℝ)+4*r p)) := by
    rw [paddingMass,effectivePaddingMass,← prod_div_distrib,
      Real.log_prod (fun p h => div_ne_zero (by positivity) (he p h).ne')]
    apply sum_congr rfl
    intro p h
    congr 1
    have hr0 := (hr p h).1
    have hpos := hp p h
    have hp' : 0 < (p:ℝ)+4*r p := by positivity
    field_simp
    ring
  refine ⟨heq,?_⟩
  rw [heq, bandDefect, mul_sum]
  apply sum_le_sum
  intro p h
  have hp0 := hp p h
  have hr0 := (hr p h).1
  have hd := sub_nonneg.mpr (hr p h).2
  have hp' : 0 < (p:ℝ)+4*r p := by positivity
  calc
    _ ≤ (1 + 4*(1-r p)/((p:ℝ)+4*r p))-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 4*((1-r p)/((p:ℝ)+4*r p)) := by ring
    _ ≤ _ := by gcongr; linarith only [hr0]

/-- Positivity and the power loss after multiplying the selected-band and padding ratios. -/
theorem effective_product_lower (S : Finset ℕ) (P : ℕ → Finset ℕ) (Q : Finset ℕ)
    (r : ℕ → ℝ) {W L lam : ℝ} (hW : 10 ≤ W) (hL : 1 ≤ L) (hlam : 0 ≤ lam)
    (hV : ∀ i ∈ S, W ≤ primeMass (P i))
    (hE : ∀ i ∈ S, bandDefect (P i) r ∈ Set.Icc 0 (W/100))
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p ∈ Q, r p ∈ Set.Icc 0 1)
    (hS : ∑ i ∈ S, bandDefect (P i) r ≤ 2*lam*log L)
    (hq : bandDefect Q r ≤ 2*lam*log L) :
    let V := ∏ i ∈ S, primeMass (P i)
    let Ve := ∏ i ∈ S, effectiveBandMass (P i) r
    0 < L^(-11*lam) * (paddingMass Q*V) ∧
      L^(-11*lam) * (paddingMass Q*V) ≤ effectivePaddingMass Q r * Ve := by
  intro V Ve
  have hWp : 0 < W := by linarith only [hW]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpV : 0 < V := prod_pos fun i hi => hWp.trans_le (hV _ hi)
  have hpE : 0 < Ve := by
    apply prod_pos
    intro i hi
    linarith only [effectiveBandMass_add_defect (P i) r, hWp,(hE i hi).2,hV i hi]
  have hps : 0 < paddingMass Q := prod_pos fun p _ => by positivity
  have hpe : 0 < effectivePaddingMass Q r := by
    apply prod_pos
    intro p hp
    have := (hr p hp).1
    positivity
  have hlog := good_band_euler_ratio S P r hWp hV hE
  change log (V/Ve) ≤ _ at hlog
  have hs := (padding_euler_ratio Q r hQ hr).2
  have hcoef : 100/(99*W) ≤ 3/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hW]
  have hsum := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 100/(99*W))
  have hcoef' := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hlam) (Real.log_nonneg hL))
  have hp' := mul_pos (rpow_pos_of_pos hLp (-11*lam)) (mul_pos hps hpV)
  refine ⟨hp',(Real.log_le_log_iff hp' (mul_pos hpe hpE)).mp ?_⟩
  rw [Real.log_mul (rpow_pos_of_pos hLp _).ne' (mul_pos hps hpV).ne',
    Real.log_mul hps.ne' hpV.ne',Real.log_mul hpe.ne' hpE.ne',Real.log_rpow hLp]
  rw [Real.log_div hpV.ne' hpE.ne'] at hlog
  rw [Real.log_div hps.ne' hpe.ne'] at hs
  linarith only [hs,hlog,hsum,hcoef',hq]

end
end AllScalesEPSElliott
