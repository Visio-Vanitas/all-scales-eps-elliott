import AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset
noncomputable section

/-- Unscaled complex prefix on one residue class, with a shift in the second function. -/
def elliottProgressionSum (f₁ f₂ : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f₁ n * f₂ (n+h) else 0

private theorem shifted_prefix (g : ℕ → ℂ) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (N h : ℕ) :
    (∑ n ∈ Icc 1 N, ‖g (n+h)‖) ≤ (∑ n ∈ Icc 1 N, ‖g n‖) + h := by
  let S := Icc 1 N
  let T := Ioc N (N+h)
  have inj : Set.InjOn (fun n : ℕ => n+h) S := fun _ _ _ _ he => Nat.add_right_cancel he
  have hsub : S.image (· + h) ⊆ S ∪ T := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hn' := mem_Icc.mp hn
    by_cases ha : n+h ≤ N
    · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,ha⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have hdisj : Disjoint S T := disjoint_left.mpr fun _ hs ht =>
    (not_lt_of_ge (mem_Icc.mp hs).2) (mem_Ioc.mp ht).1
  change (∑ n ∈ S, ‖g (n+h)‖) ≤ _
  rw [← sum_image (f:=fun n => ‖g n‖) inj]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg (g i))).trans ?_
  rw [sum_union hdisj]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k ∈ T, (1:ℝ) := sum_le_sum fun i hi => hg _ (by have := (mem_Ioc.mp hi).1; omega)
    _ = _ := by simp [T]

theorem elliottProgressionSum_norm_bounds {f₁ f₂ : ℕ → ℂ}
    (hf₁ : IsOneBoundedMultiplicative f₁) (hf₂ : IsOneBoundedMultiplicative f₂)
    (X : ℝ) (h l : ℕ) (b : ℤ) :
    ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, ‖f₁ n‖ ∧
    ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ (∑ n ∈ Icc 1 ⌊X⌋₊, ‖f₂ n‖) + h := by
  have hbnd := norm_sum_le (Icc 1 ⌊X⌋₊)
    (fun n : ℕ => if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f₁ n*f₂ (n+h) else 0)
  constructor
  · refine hbnd.trans (sum_le_sum ?_)
    intro n hn
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf₂.2.1 _ (by have := (mem_Icc.mp hn).1; omega))
    · simpa only [norm_zero] using norm_nonneg (f₁ n)
  · refine hbnd.trans ((sum_le_sum (g:=fun n => ‖f₂ (n+h)‖) ?_).trans (shifted_prefix _ hf₂.2.1 _ _))
    intro n hn
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf₁.2.1 _ (mem_Icc.mp hn).1)
    · simpa only [norm_zero] using norm_nonneg (f₂ (n+h))

end
end AllScalesEPSElliott
