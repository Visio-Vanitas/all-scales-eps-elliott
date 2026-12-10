import AllScalesEPSElliott.Stage2Elliott.CaseOneProgression
import AllScalesEPSElliott.Stage2Elliott.ElliottScale
import AllScalesEPSElliott.LowFrequency.SmoothPairSieveCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

/-- Count the one residue even when its integer representative is negative. -/
theorem elliott_progression_trivial {f g : ℕ → ℂ} {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (h l : ℕ) (hl : 0 < l) (b : ℤ) :
    ‖elliottProgressionSum f g X h l b‖ ≤ X/l + 1 := by
  let N := ⌊X⌋₊
  let s := (Icc 1 N).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]
  let t := (Ioc (0 : ℤ) (N : ℤ)).filter fun k : ℤ => (k : ZMod l) = (b : ZMod l)
  have hsub : s.map Nat.castEmbedding ⊆ t := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hk
    obtain ⟨hi,hc⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change (0:ℤ) < n; exact_mod_cast (show 0 < n from h1),
      by change (n:ℤ) ≤ N; exact_mod_cast h2⟩,
      (ZMod.intCast_eq_intCast_iff ..).mpr hc⟩
  have hcard : (s.card : ℝ) ≤ t.card := by
    exact_mod_cast (card_map .. ▸ card_le_card hsub)
  have hc := (abs_le.mp (sieve_interval_residue hl.ne' 0 N (by positivity) (b : ZMod l))).2
  change (t.card : ℝ) - ((N : ℤ) - (0 : ℤ) : ℝ)/l ≤ 1 at hc
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero] at hc
  unfold elliottProgressionSum
  rw [← sum_filter]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [norm_mul]
      exact (mul_le_mul (hf n hn') (hg _ (Nat.add_pos_left hn' _)) (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    _ = s.card := by simp
    _ ≤ X/l + 1 := by
      have hd := div_le_div_of_nonneg_right (Nat.floor_le hX) (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
      change (N : ℝ)/l ≤ _ at hd
      linarith only [hcard,hc,hd]

theorem large_modulus_unnormalized {f g : ℕ → ℂ} {X L lam : ℝ} (hX : 0 < X) (hL : 0 < L)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (h l : ℕ) (b : ℤ) (hl : L^lam ≤ (l : ℝ)) :
    (1/X) * ‖elliottProgressionSum f g X h l b‖ ≤ L^(-lam) + 1/X := by
  have hl' := (rpow_pos_of_pos hL lam).trans_le hl
  have hb := elliott_progression_trivial hX.le hf hg h l (by exact_mod_cast hl') b
  calc
    _ ≤ (1/X) * (X/l + 1) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (l:ℝ)⁻¹ + 1/X := by field_simp
    _ ≤ _ := by
      rw [rpow_neg hL.le]
      gcongr

theorem elliott_scale_range {X A κ : ℝ} {f : ℕ → ℂ} (hX : 3 ≤ X) (hA : 1 ≤ A)
    (hκ : 0 ≤ κ) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) :
    1 ≤ elliottScaleL A κ f X ∧ elliottScaleL A κ f X ≤ X ∧
      exp ((elliottScaleL A κ f X)^A) ≤ X := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hXp : 0 < X := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hXp).mpr (exp_one_lt_three.le.trans hX)
  have hlo : 1 ≤ elliottScaleL A κ f X := le_min
    (one_le_rpow hlog (by positivity))
    (one_le_exp (mul_nonneg hκ (elliottMStar_nonneg hX hf)))
  have hcap : elliottScaleL A κ f X ≤ (log X)^(1/A) := min_le_left ..
  have hlim := rpow_le_rpow_of_exponent_le hlog ((div_le_one hA').mpr hA)
  refine ⟨hlo,hcap.trans (hlim.trans ?_),?_⟩
  · simpa only [rpow_one] using (show (log X)^(1:ℝ) ≤ X by rw [rpow_one]; exact log_le_self hXp.le)
  · rw [← le_log_iff_exp_le hXp]
    calc
      _ ≤ ((log X)^(1/A))^A := rpow_le_rpow (by linarith only [hlo]) hcap hA'.le
      _ = log X := by rw [← rpow_mul (by linarith : 0 ≤ log X), one_div_mul_cancel hA'.ne',rpow_one]

end
end AllScalesEPSElliott
