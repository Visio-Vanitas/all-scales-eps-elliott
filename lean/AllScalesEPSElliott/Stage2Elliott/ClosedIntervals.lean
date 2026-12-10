import AllScalesEPSElliott.Stage2Elliott.IntervalCorollary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

/-- Arithmetic starts in the closed real interval [X,X+H]. -/
def elliottClosedIntervalSum (f g : ℕ → ℂ) (X H : ℝ) (h l : ℕ) (b : ℤ) : ℂ :=
  ∑ n ∈ Icc ⌈X⌉₊ ⌊X+H⌋₊, if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f n*g (n+h) else 0

private theorem closed_norm {X H : ℝ} (hX : 3 ≤ X) (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) (h l : ℕ) (b : ℤ) :
    ‖elliottClosedIntervalSum f g X H h l b‖ ≤ ‖elliottIntervalSum f g X H h l b‖+1 := by
  let S := Icc ⌈X⌉₊ ⌊X+H⌋₊
  let T := Ioc ⌊X⌋₊ ⌊X+H⌋₊
  let F (n : ℕ) : ℂ := if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f n*g (n+h) else 0
  have hST : T ⊆ S := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le,(mem_Ioc.mp hn).2⟩
  have hsingle : S \ T ⊆ {⌊X⌋₊} := by
    intro n hn
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hn
    have hsmall : n ≤ ⌊X⌋₊ := le_of_not_gt fun hh => ht (mem_Ioc.mpr ⟨hh,(mem_Icc.mp hs).2⟩)
    exact mem_singleton.mpr (le_antisymm hsmall ((Nat.floor_le_ceil X).trans (mem_Icc.mp hs).1))
  have htail : ‖∑ n ∈ S \ T,F n‖ ≤ 1 := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _n ∈ S \ T,(1:ℝ) := by
            apply sum_le_sum
            intro n hn
            have hx : 0 < n := by
              have he := mem_singleton.mp (hsingle hn)
              rw [he]
              exact Nat.floor_pos.mpr (by linarith only [hX])
            unfold F
            split
            · rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 n hx)).trans
                (hg.2.1 _ (Nat.add_pos_left hx _))
            · simp
         _ ≤ _ := by simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsingle)
  change ‖∑ n ∈ S,F n‖ ≤ ‖∑ n ∈ T,F n‖+1
  rw [← sum_sdiff hST]
  exact (norm_add_le ..).trans (by linarith only [htail])

def ElliottClosedIntervalDecay (A lam C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → let σ := min (1/A) (δ/40)
    let c₀ := lam*σ/2
    0 < c₀ ∧ ∀ (X : ℝ), 3 ≤ X → ∀ (f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      IsOneBoundedMultiplicative g → ElliottIntervalDistanceLower f X (δ*log (log X)) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h:ℝ) ≤ (log X)^(σ/100) → 1 ≤ l → (l:ℝ) ≤ (log X)^c₀ →
        (l/X)*‖elliottClosedIntervalSum f g X X h l b‖ ≤ (3*C+1)*(log X)^(-c₀) ∧
        ∀ H : ℝ, X*(log X)^(-c₀/2) ≤ H → H ≤ X →
          (l/H)*‖elliottClosedIntervalSum f g X H h l b‖ ≤ (3*C+1)*(log X)^(-c₀/2)

theorem closed_interval_decay_of_rate {A lam C : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam)
    (hsmall : lam ≤ 1/100) (hC : 0 ≤ C) (rate : ElliottUnnormalizedRate A lam C) :
    ElliottClosedIntervalDecay A lam C := by
  have hA' : 0 < A := by linarith only [hA]
  have H := dyadic_and_near_full_interval_elliott_of_rate hA' hlam hC rate
  intro δ hδ σ c₀
  obtain ⟨hc₀,H⟩ := H δ hδ
  refine ⟨hc₀,?_⟩
  intro X hX f g hf hg hc h l b hh hhb hl hlb
  obtain ⟨hdy,hnear⟩ := H X hX f g hf hg hc h l b hh hhb hl hlb
  have hx : 0 < X := by linarith only [hX]
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hx).mpr (exp_one_lt_three.le.trans hX)
  have hp := zero_lt_one.trans_le hlog
  have hσ₁ : σ ≤ 1 := (min_le_left ..).trans ((div_le_one hA').mpr (by linarith only [hA]))
  have hpow : c₀+c₀ ≤ 1 := by
    dsimp only [c₀]
    nlinarith only [mul_le_mul_of_nonneg_left hσ₁ hlam.le,hsmall]
  have hmul : (l:ℝ)*(log X)^c₀ ≤ X := calc
    _ ≤ (log X)^c₀*(log X)^c₀ := mul_le_mul_of_nonneg_right hlb (rpow_nonneg hp.le _)
    _ = (log X)^(c₀+c₀) := (rpow_add hp ..).symm
    _ ≤ log X := rpow_le_self_of_one_le hlog hpow
    _ ≤ X := log_le_self hx.le
  have hlX : (l:ℝ) ≤ X*(log X)^(-c₀) := by
    rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hp _)]
    exact hmul
  have hcost (Y : ℝ) (hY : 0 < Y) (β : ℝ) (hend : (l:ℝ) ≤ Y*(log X)^β)
      (hhalf : (l/Y)*‖elliottIntervalSum f g X Y h l b‖ ≤ 3*C*(log X)^β) :
      (l/Y)*‖elliottClosedIntervalSum f g X Y h l b‖ ≤ (3*C+1)*(log X)^β := by
    have he : (l:ℝ)/Y ≤ (log X)^β := (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using hend)
    have htr := mul_le_mul_of_nonneg_left (closed_norm (H:=Y) hX f g hf hg h l b)
      (div_nonneg (Nat.cast_nonneg l) hY.le)
    rw [mul_add,mul_one] at htr
    linarith only [htr,hhalf,he]
  refine ⟨hcost X hx (-c₀) hlX hdy,?_⟩
  intro Y hY hYX
  have hY' := (mul_pos hx (rpow_pos_of_pos hp _)).trans_le hY
  apply hcost Y hY' (-c₀/2) _ (hnear Y hY hYX)
  have hpow' : (log X)^(-c₀) = (log X)^(-c₀/2)*(log X)^(-c₀/2) := by
    rw [← rpow_add hp]; congr 1; ring
  apply hlX.trans
  rw [hpow', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hY (rpow_nonneg hp.le _)

end
end AllScalesEPSElliott
