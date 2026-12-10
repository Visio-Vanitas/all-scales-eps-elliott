import AllScalesEPSElliott.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset
noncomputable section

private def upperProduct (w n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (w < ·), p ^ n.factorization p

private theorem split_product (w n : ℕ) (hn : n ≠ 0) :
    smoothPart w n * upperProduct w n = n := by
  rw [smoothPart, upperProduct]
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hn).symm
  simpa only [not_le] using
    prod_filter_mul_prod_filter_not n.primeFactors (· ≤ w) (fun p => p ^ n.factorization p)

theorem smooth_rough_product {w n : ℕ} (hn : n ≠ 0) : smoothPart w n * roughPart w n = n := by
  exact Nat.mul_div_cancel' ⟨_, (split_product w n hn).symm⟩

theorem smooth_rough_coprime {w n : ℕ} (hn : n ≠ 0) : (smoothPart w n).Coprime (roughPart w n) := by
  have h := split_product w n hn
  have hp : 0 < smoothPart w n := Nat.pos_of_ne_zero fun hz => hn (by simpa [hz] using h.symm)
  have heq : roughPart w n = upperProduct w n := by
    unfold roughPart
    calc
      n / smoothPart w n = (smoothPart w n * upperProduct w n) / smoothPart w n := congrArg (· / smoothPart w n) h.symm
      _ = _ := Nat.mul_div_cancel_left _ hp
  rw [heq, smoothPart, upperProduct]
  apply Nat.Coprime.prod_left
  intro p h₁
  apply Nat.Coprime.prod_right
  intro q h₂
  obtain ⟨hpn, hpw⟩ := mem_filter.mp h₁
  obtain ⟨hqn, hqw⟩ := mem_filter.mp h₂
  exact (((Nat.prime_of_mem_primeFactors hpn).coprime_iff_not_dvd.mpr
    (fun hd => (show p ≠ q by omega) (((Nat.prime_of_mem_primeFactors hqn).eq_one_or_self_of_dvd p hd).resolve_left
      (Nat.prime_of_mem_primeFactors hpn).ne_one))).pow_left _).pow_right _

theorem tau_of_squarefree {n : ℕ} (h : Squarefree n) : tau n = 2 ^ bigOmega n := by
  have hcard : n.primeFactors.card = bigOmega n :=
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors.symm.trans
      ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h.ne_zero).mpr h)
  rw [tau, Nat.card_divisors h.ne_zero, ← hcard]
  convert! prod_const (s := n.primeFactors) 2 using 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree h (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

theorem tau_smooth_rough_squarefree {w n : ℕ} (hn : n ≠ 0) (h : Squarefree (roughPart w n)) :
    tau n = tau (smoothPart w n) * 2 ^ bigOmegaAbove w n := by
  calc
    tau n = tau (smoothPart w n * roughPart w n) := congrArg tau (smooth_rough_product hn).symm
    _ = tau (smoothPart w n) * tau (roughPart w n) := (smooth_rough_coprime hn).card_divisors_mul
    _ = _ := by rw [tau_of_squarefree h]; rfl

theorem tau_euler_factor {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (Nat.totient (p^k) : ℝ) / (p : ℝ)^(2*k) = (1 - 1 / p) / (p : ℝ)^k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_le]
  push_cast
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.mul_comm 2, pow_mul, pow_succ]
  field_simp
  rw [pow_succ]
  ring

end
end AllScalesEPSElliott
