import AllScalesEPSElliott.Stage2Elliott.GraphRowsPadding
import AllScalesEPSElliott.Stage2Elliott.DirectedGraphCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

/-- A deterministic outgoing bound at a retained site. -/
theorem cut_prefix_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (hW : 0 < G.W) (j n : ℕ) (hn : 0 < n) (a : ℕ → ℕ → ℂ)
    (f g : ℕ → ℂ) (ha : ∀ d q, ‖a d q‖ ≤ 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ∑ e ∈ G.binPairs j, ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖ ≤
      (G.K/G.L) * (5:ℝ)^(400*log G.L) * (8*G.W)^G.J := by
  have hL := zero_lt_one.trans_le hA.1
  have hK := exp_nonneg (4*G.J)
  let C (e : ℕ × ℕ) := ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖
  have hc (d : ℕ) (e : ℕ × ℕ) :
      (if e.1 = d then C e else 0) ≤
        G.rowPadding j d n e * |centered d n| * (G.siteWeight n / G.L) := by
    have hb := G.rowPadding_nonneg hA j d n e
    have hw := G.siteWeight_pos n
    have H := mul_nonneg (mul_nonneg hb (abs_nonneg (centered d n))) (div_nonneg hw.le hL.le)
    by_cases he : e.1 = d
    · subst d
      by_cases hk : G.keepPair j n e.1 e.2
      · by_cases h : e.2 ∣ n ∧ G.congruent n e.1 e.2
        · have hd := hk.1.1
          have hu : 0 ≤ u e.2 := pow_nonneg (by norm_num) _
          simp only [C,hk,summand,h,hd,rowPadding,and_self,↓reduceIte,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
          calc
            _ ≤ (u e.2 * |centered e.1 n|)*1*1*1 := by
              gcongr
              · exact ha _ _
              · exact hf n hn
              · exact hg _ (Nat.add_pos_left hn _)
            _ = _ := by field_simp
        · simpa [C,hk,summand,h] using H
      · simpa [C,hk] using H
    · simpa [he] using H
  by_cases hdeg : (degree G.P n:ℝ) ≤ 6*G.W*G.J ∧ (degree G.Q n:ℝ) ≤ 400*log G.L
  · have hw := G.siteWeight_pos n
    have hwB : G.siteWeight n ≤ (5:ℝ)^(400*log G.L) := by
      rw [siteWeight,← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hdeg.2
    have hD : ∑ e ∈ G.binPairs j, C e = ∑ d ∈ G.D, ∑ e ∈ G.binPairs j,
        if e.1 = d then C e else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      simp [(mem_product.mp (mem_filter.mp he).1).1]
    change ∑ e ∈ G.binPairs j, C e ≤ _
    rw [hD]
    calc
      _ ≤ ∑ d ∈ G.D, (G.K*|centered d n|)*(G.siteWeight n/G.L) := by
        apply sum_le_sum
        intro d _
        refine (sum_le_sum fun e _ => hc d e).trans ?_
        rw [← sum_mul,← sum_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (G.rowPadding_sum hA j d n)
          (abs_nonneg _)) (div_nonneg hw.le hL.le)
      _ = (G.K/G.L)*G.siteWeight n * ∑ d ∈ G.D, |centered d n| := by
        rw [← sum_mul,← mul_sum]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hwB (div_nonneg hK hL.le))
        (G.centered_abs_degree hA hW n hdeg.1) (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
  · have hz (e : ℕ × ℕ) : ¬ G.keepPair j n e.1 e.2 :=
      fun h => hdeg ⟨h.1.2,h.1.1.1⟩
    simp only [hz,↓reduceIte,norm_zero,sum_const_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
      (pow_nonneg (by positivity) _)

end
end AllScalesEPSElliott.Stage2Graph.Data
