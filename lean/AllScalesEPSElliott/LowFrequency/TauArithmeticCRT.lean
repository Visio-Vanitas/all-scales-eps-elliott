import AllScalesEPSElliott.LowFrequency.TauArithmeticModelTail
import AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Incorporate one of the two unused-prime coprimality tests into a test function. -/
def coprimeGate (m : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime m then f n else 0

theorem coprimeGate_multiplicative {f : ℕ → ℂ} (hf : IsOneBoundedMultiplicative f) (m : ℕ) :
    IsOneBoundedMultiplicative (coprimeGate m f) := by
  refine ⟨by simp [coprimeGate, hf.1], ?_, ?_⟩
  · intro n hn
    unfold coprimeGate
    split <;> simp [hf.2.1 n hn]
  · intro a b ha hb hab
    simp only [coprimeGate, Nat.coprime_mul_iff_left, hf.2.2 a b ha hb hab]
    split_ifs <;> simp_all

theorem coprimeGate_unused_large_prime {w d e p : ℕ} (hp : p.Prime) (hwp : w < p)
    (f : ℕ → ℂ) : coprimeGate (unusedPrimeProduct w d e) f p = f p := by
  apply ite_eq_left
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff
    (S := (Nat.primesLE w).filter (fun q => ¬ q ∣ d*e)) id).mp hdvd
  have hq' := Nat.mem_primesLE.mp (mem_filter.mp hq).1
  have heq := ((Nat.dvd_prime hq'.2).mp hpq).resolve_left hp.ne_one
  omega

private theorem gated_sum_expansion {N w d e : ℕ} (hN : 0 < N)
    (hd : d ≠ 0) (he : e ≠ 0) (hsd : ∀ p ∈ d.primeFactors, p ≤ w)
    (hse : ∀ p ∈ e.primeFactors, p ≤ w) (f g : ℕ → ℂ) :
    let I := Ico N (2*N)
    let B := unusedPrimeProduct w d e
    (∑ n ∈ I, if smoothPart w n = d ∧ smoothPart w (n+1) = e then f n*g (n+1) else 0) =
      ∑ r ∈ (primeRadical d).divisors, ∑ s ∈ (primeRadical e).divisors,
        ((μ r:ℂ)*(μ s:ℂ)) * ∑ n ∈ I, if d*r ∣ n ∧ e*s ∣ n+1 then
          coprimeGate B f n * coprimeGate B g (n+1) else 0 := by
  classical
  intro I B
  let t (n r s : ℕ) : ℂ := ((μ r:ℂ)*(μ s:ℂ)) * if d*r ∣ n ∧ e*s ∣ n+1 then
    coprimeGate B f n * coprimeGate B g (n+1) else 0
  have point (n : ℕ) (hn : n ∈ I) :
      (if smoothPart w n = d ∧ smoothPart w (n+1) = e then f n*g (n+1) else 0) =
        ∑ r ∈ (primeRadical d).divisors, ∑ s ∈ (primeRadical e).divisors, t n r s := by
    have hi := congrArg (fun z : ℤ => (z : ℂ))
      (smoothPart_crt_indicator (hN.trans_le (mem_Ico.mp hn).1).ne' hd he hsd hse)
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_mul, Int.cast_sum] at hi
    let a := if n.Coprime B then (1:ℂ) else 0
    let b := if (n+1).Coprime B then (1:ℂ) else 0
    change (if smoothPart w n = d ∧ smoothPart w (n+1) = e then (1:ℂ) else 0) =
      a*b* _ at hi
    rw [show (if smoothPart w n = d ∧ smoothPart w (n+1) = e then f n*g (n+1) else 0) =
      (if smoothPart w n = d ∧ smoothPart w (n+1) = e then (1:ℂ) else 0)*(f n*g (n+1)) by
        split <;> simp, hi, mul_assoc]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    dsimp only [a,b,t,coprimeGate]
    by_cases h₁ : n.Coprime B <;> by_cases h₂ : (n+1).Coprime B <;>
      by_cases h₃ : d*r ∣ n <;> by_cases h₄ : e*s ∣ n+1 <;> simp [h₁,h₂,h₃,h₄]
  rw [sum_congr rfl point, sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact (mul_sum ..).symm

/-- An AP estimate for the two gated functions bounds a fixed smooth-class correlation.
The coefficient loss is at most the product of the two divisor counts. -/
theorem tau_smooth_class_from_progressions {N w d e : ℕ} (hN : 0 < N)
    (ha : admissibleSmoothPair w (d,e)) (f g : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hAP : ∀ l : ℕ, 0 < l → l ∣ d^2 * e^2 → ∀ t < l,
      ‖∑ n ∈ Ico N (2*N), if n ≡ t [MOD l] then
        coprimeGate (unusedPrimeProduct w d e) f n * coprimeGate (unusedPrimeProduct w d e) g (n+1)
        else 0‖ ≤ E) :
    ‖∑ n ∈ Ico N (2*N), if smoothPart w n = d ∧ smoothPart w (n+1) = e then
      f n*g (n+1) else 0‖ ≤ ((tau d:ℝ)*tau e)*E := by
  classical
  obtain ⟨hd,he,hde,hsd,hse⟩ := ha
  rw [gated_sum_expansion hN hd he hsd hse]
  let D := (primeRadical d).divisors
  let F := (primeRadical e).divisors
  have hD : (D.card:ℝ) ≤ tau d := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hd d.prod_primeFactors_dvd)
  have hF : (F.card:ℝ) ≤ tau e := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd he e.prod_primeFactors_dvd)
  have hmu (r : ℕ) : ‖(μ r:ℂ)‖ ≤ 1 := by
    rcases moebius_eq_or r with h|h|h <;> simp [h]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => (F.card:ℝ)*E) ?_).trans ?_)
  · intro r hr
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => E) ?_).trans_eq (by simp [F]))
    intro s hs
    obtain ⟨hco,hl⟩ := smoothPart_crt_moduli hde hr hs
    have hdn := mul_ne_zero hd (Nat.pos_of_mem_divisors hr |>.ne')
    have hen := mul_ne_zero he (Nat.pos_of_mem_divisors hs |>.ne')
    obtain ⟨t,ht,hres⟩ := smoothPart_crt_residue hco hdn hen
    simp only [hres]
    rw [norm_mul, norm_mul]
    have hle := hAP _ (Nat.mul_pos (Nat.pos_of_ne_zero hdn) (Nat.pos_of_ne_zero hen)) hl t ht
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hmu r)).trans (hmu s))).trans hle
  · simp only [sum_const, nsmul_eq_mul]
    change (D.card:ℝ)*((F.card:ℝ)*E) ≤ _
    rw [← mul_assoc]
    gcongr

end
end AllScalesEPSElliott
