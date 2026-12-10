import AllScalesEPSElliott.LiteratureInputs
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Real Finset Filter
noncomputable section

theorem thetaModFive_sum (x : ℝ) :
    thetaModFive true x + thetaModFive false x = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  simpa [thetaModFive,primesTo] using
    (sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun p => p % 5 = 1)
      (fun p => log (p:ℝ)))

theorem chebyshev_upper_of_modFive (h : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x ≤ C*x := by
  obtain ⟨c,hc,B,hB,he⟩ := h.estimate
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  let C := 1+2*B+Chebyshev.theta (max 1 T)
  refine ⟨C, by dsimp [C]; positivity [Chebyshev.theta_nonneg (max 1 T)], ?_⟩
  intro x hx
  by_cases hTx : T ≤ x
  · have ht := (abs_le.mp (hT x hTx true)).2
    have hf := (abs_le.mp (hT x hTx false)).2
    simp only [↓reduceIte,Bool.false_eq_true] at ht hf
    have e := mul_le_of_le_one_right (mul_nonneg hB.le (by linarith : 0 ≤ x))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _) : -c * √(log x) ≤ 0))
    have rest := mul_nonneg (Chebyshev.theta_nonneg (max 1 T)) (by linarith : 0 ≤ x)
    rw [← thetaModFive_sum]
    dsimp [C]
    linarith only [ht,hf,e,rest]
  · have hmono := Chebyshev.theta_mono (show x ≤ max 1 T from
      (le_of_not_ge hTx).trans (le_max_right _ _))
    apply hmono.trans
    calc
      _ ≤ C := by dsimp [C]; linarith only [hB]
      _ ≤ C*x := le_mul_of_one_le_right (by dsimp [C]; positivity [Chebyshev.theta_nonneg (max 1 T)]) hx

/-- All prime powers have weight log(p^k), including powers with exponent greater than one. -/
theorem weighted_prime_power_sum_upper (h : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, log n) ≤ C*x := by
  obtain ⟨C,hC,hbound⟩ := chebyshev_upper_of_modFive h
  let b := log 2
  have hb : 0 < b := log_pos (by norm_num)
  refine ⟨C*(1+16/b^2), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  let N := ⌊log x / b⌋₊
  have hN : (N:ℝ) ≤ log x / b := Nat.floor_le (div_nonneg (log_nonneg hx) hb.le)
  have hlog := log_le_rpow_div hx0.le (by norm_num : 0 < (1/4:ℝ))
  have haux : (N:ℝ)*b ≤ 4*x^(1/4:ℝ) := by
    have h₁ := (le_div_iff₀ hb).mp hN
    linarith only [h₁,hlog]
  have hsq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg N) hb.le) haux
  have hpow : (x^(1/4:ℝ))^2 * √x = x := by
    rw [← rpow_mul_natCast hx0.le, sqrt_eq_rpow, ← rpow_add hx0]
    norm_num
  have hsq' := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg x)
  have hlen : (N:ℝ)*((N:ℝ)*√x) ≤ 16*x/b^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hb)]
    nlinarith only [hsq',hpow]
  rw [Chebyshev.sum_PrimePow_eq_sum_sum _ hx0.le]
  have heq (k : ℕ) : (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, log ((p^k : ℕ):ℝ)) =
      k * Chebyshev.theta (x^(1/(k:ℝ))) := by
    simp [Chebyshev.theta,log_pow,mul_sum]
  simp_rw [heq]
  by_cases hz : N = 0
  · change (∑ k ∈ Icc 1 N, _) ≤ _
    rw [hz]
    simp
    positivity
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hz
  change (∑ k ∈ Icc 1 N, _) ≤ _
  rw [← add_sum_Ioc_eq_sum_Icc hn]
  simp only [Nat.cast_one,div_one,rpow_one,one_mul]
  have hsum : (∑ k ∈ Ioc 1 N, (k:ℝ)*Chebyshev.theta (x^(1/(k:ℝ)))) ≤
      (N:ℝ)*((N:ℝ)*(C*√x)) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 1 N, (N:ℝ)*(C*√x) := by
        apply sum_le_sum
        intro k hk
        have hkle : (k:ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hk).2
        have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hk).1
        apply mul_le_mul hkle _ (Chebyshev.theta_nonneg _) (by positivity)
        apply (hbound _ (one_le_rpow hx (by positivity))).trans
        rw [sqrt_eq_rpow]
        gcongr
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        gcongr
        exact Nat.sub_le _ _
  have hlen' := mul_le_mul_of_nonneg_left hlen hC.le
  calc
    _ ≤ C*x + (N:ℝ)*((N:ℝ)*(C*√x)) := add_le_add (hbound x hx) hsum
    _ ≤ C*x + C*(16*x/b^2) := by linarith only [hlen']
    _ = _ := by ring

end
end AllScalesEPSElliott
