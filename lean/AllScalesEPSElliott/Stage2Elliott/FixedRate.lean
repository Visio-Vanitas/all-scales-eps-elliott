import AllScalesEPSElliott.Stage2Elliott.RateAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real
noncomputable section

/-- For a fixed shift outside the moving range, h itself pays for the inverse
power of L. The modulus is fixed and may be arbitrarily large. -/
theorem fixed_h_l_of_rate {A lam C : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam)
    (hlam' : lam ≤ 1/100) (hC : 0 < C) (rate : ElliottUnnormalizedRate A lam C)
    (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    ∃ K > (0:ℝ), ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g → ∀ b : ℤ,
        (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ K * (exp (-(1/40)*(lam/2)*elliottMStar f X)
          + (log X)^(-(lam/2)/A)) := by
  have hhr : (0:ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have hlr : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
  refine ⟨(l:ℝ)*(C+h),by positivity,?_⟩
  intro X hX f g hf hg b
  let L := elliottScaleL A (1/40) f X
  have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1/40:ℝ))
    (fun p hp => hf.2.1 p hp.pos)).1
  change 1 ≤ L at hL
  have hLp := zero_lt_one.trans_le hL
  have hXp : 0 < X := by linarith
  have H : (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ (C+h)*L^(-(lam/2)) := by
    by_cases hok : (h:ℝ) ≤ L^(1/100 : ℝ)
    · exact (rate X hX f g hf hg h l b hh hok hl).trans (mul_le_mul
        (le_add_of_nonneg_right hhr.le) (rpow_le_rpow_of_exponent_le hL (by linarith))
        (rpow_nonneg hLp.le _) (by positivity))
    · have hb := (elliottProgressionSum_norm_bounds hf hg X h l b).1
      have he : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
        refine (Finset.sum_le_sum (fun n hn => hf.2.1 n (Finset.mem_Icc.mp hn).1)).trans ?_
        simpa [Nat.card_Icc] using Nat.floor_le hXp.le
      have hh' := (rpow_le_rpow_of_exponent_le hL (by linarith : lam/2 ≤ 1/100)).trans (le_of_not_ge hok)
      apply le_trans (b := 1)
      · rw [one_div,inv_mul_eq_div,div_le_one hXp]
        exact hb.trans he
      · rw [rpow_neg hLp.le, ← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hLp _)]
        linarith
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f g X h l b‖) := by ring
    _ ≤ (l:ℝ)*((C+h)*L^(-(lam/2))) := mul_le_mul_of_nonneg_left H hlr.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) (by positivity) f) (by positivity)

end
end AllScalesEPSElliott
