import AllScalesEPSElliott.Stage2Elliott.ChebyshevElementary
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

private def primePowerLog : ArithmeticFunction ℝ :=
  ⟨fun n => if IsPrimePow n then log n else 0, by simp⟩

private def positivePart (g : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else g n, by simp⟩

private theorem log_point_le_convolution (g : ℕ → ℝ)
    (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b)
    {n : ℕ} (hn : n ≠ 0) :
    g n * log n ≤ (positivePart g * primePowerLog) n := by
  classical
  let pair (p : ℕ) := (n / p^n.factorization p, p^n.factorization p)
  have prime {p : ℕ} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have expPos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (prime hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have pairs : n.primeFactors.image pair ⊆ n.divisorsAntidiagonal := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    apply Nat.mem_divisorsAntidiagonal.mpr
    exact ⟨Nat.div_mul_cancel (Nat.ordProj_dvd n p),hn⟩
  have inj : Set.InjOn pair n.primeFactors := by
    intro p hp q hq he
    have eql := congrArg (fun z : ℕ × ℕ => z.2.minFac) he
    simpa only [pair,(prime hp).pow_minFac (expPos hp).ne',
      (prime hq).pow_minFac (expPos hq).ne'] using eql
  let weight (z : ℕ × ℕ) := positivePart g z.1 * primePowerLog z.2
  rw [ArithmeticFunction.mul_apply]
  change _ ≤ ∑ z ∈ n.divisorsAntidiagonal, weight z
  trans ∑ z ∈ n.primeFactors.image pair, weight z
  · rw [sum_image inj,log_nat_eq_sum_factorization]
    change g n * (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p) ≤ _
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    let d := p^n.factorization p
    have hd : 0 < d := pow_pos (prime hp).pos _
    have hpd : IsPrimePow d := (prime hp).isPrimePow.pow (expPos hp).ne'
    have hq : 0 < n/d := Nat.ordCompl_pos p hn
    have hcop : d.Coprime (n/d) := (Nat.coprime_ordCompl (prime hp) hn).pow_left _
    have hmul := hm d (n/d) hd hq hcop
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at hmul
    have hle : g n ≤ g (n/d) := hmul.trans_le (mul_le_of_le_one_left (hg _ hq).1 (hg _ hd).2)
    change _ ≤ (if n/d = 0 then 0 else g (n/d)) * (if IsPrimePow d then log d else 0)
    simp only [hq.ne',hpd,↓reduceIte,d,Nat.cast_pow,log_pow]
    exact mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (prime hp).one_le)))
  · apply sum_le_sum_of_subset_of_nonneg pairs
    intro z hz _
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hz₁ : z.1 ≠ 0 := fun hh => hn (by simpa [hh] using he.symm)
    have hz₂ : z.2 ≠ 0 := fun hh => hn (by simpa [hh] using he.symm)
    change 0 ≤ (if z.1 = 0 then 0 else g z.1) * (if IsPrimePow z.2 then log z.2 else 0)
    simp only [hz₁,↓reduceIte]
    apply mul_nonneg (hg _ (Nat.pos_of_ne_zero hz₁)).1
    split
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz₂)
    · exact le_rfl

/-- The logarithm-weighted first moment follows from unique prime-power extraction. -/
theorem elementary_log_moment (hθ : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ (g : ℕ → ℝ), (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Icc 1 ⌊X⌋₊, g n*log n) ≤ C*X*(∑ n ∈ Icc 1 ⌊X⌋₊, g n/n) := by
  obtain ⟨C,hC,hbound⟩ := weighted_prime_power_sum_upper hθ
  refine ⟨C,hC,?_⟩
  intro g hg hm X hX
  let N := ⌊X⌋₊
  change (∑ n ∈ Ioc 0 N, g n*log n) ≤ C*X*(∑ n ∈ Ioc 0 N, g n/n)
  refine (sum_le_sum fun n hn => log_point_le_convolution g hg hm (mem_Ioc.mp hn).1.ne').trans ?_
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum,mul_sum]
  apply sum_le_sum
  intro m hmem
  obtain ⟨hmpos,hmle⟩ := mem_Ioc.mp hmem
  have hmreal : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hy : 1 ≤ N/m := (Nat.one_le_div_iff hmpos).mpr hmle
  have hsum := hbound ((N/m:ℕ):ℝ) (by exact_mod_cast hy)
  simp only [Nat.floor_natCast,sum_filter] at hsum
  change (if m = 0 then 0 else g m) *
    (∑ n ∈ Ioc 0 (N/m), if IsPrimePow n then log n else 0) ≤ _
  simp only [hmpos.ne',↓reduceIte]
  have hdiv : (↑(N/m):ℝ) ≤ X/m := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hmreal.le)
  calc
    _ ≤ g m*(C*(X/m)) := mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_left hdiv hC.le)) (hg _ hmpos).1
    _ = _ := by ring

end
end AllScalesEPSElliott
