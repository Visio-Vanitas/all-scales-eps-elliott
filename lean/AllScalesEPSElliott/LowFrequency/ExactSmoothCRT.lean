import AllScalesEPSElliott.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

/-- Product of the distinct prime divisors. Only positive arguments occur in the CRT formula. -/
def primeRadical (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p

/-- Product of the primes at most the cutoff that divide neither prescribed smooth part. -/
def unusedPrimeProduct (w d e : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE w).filter (fun p => ¬p ∣ d * e), p

private theorem radical_ne_zero (d : ℕ) : primeRadical d ≠ 0 :=
  d.squarefree_prod_primeFactors.ne_zero

private theorem radical_primeFactors (d : ℕ) : (primeRadical d).primeFactors = d.primeFactors :=
  d.primeFactors_prod_primeFactors

private theorem radical_coprime {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    (primeRadical d).Coprime k ↔ d.Coprime k := by
  rw [← Nat.disjoint_primeFactors (radical_ne_zero d) hk, radical_primeFactors,
    Nat.disjoint_primeFactors hd hk]

private theorem filtered_factorization (w n : ℕ) :
    smoothPart w n = (n.factorization.filter (· ≤ w)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index]
  rfl

private theorem filtered_le (w n : ℕ) : n.factorization.filter (· ≤ w) ≤ n.factorization := by
  intro p
  simp only [Finsupp.filter_apply]
  split <;> simp

theorem smoothPart_dvd (w n : ℕ) : smoothPart w n ∣ n := by
  rw [filtered_factorization]
  exact Nat.prod_pow_dvd_of_le_factorization (filtered_le w n)

theorem smoothPart_mul_eq_iff {w d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0)
    (hs : ∀ p ∈ d.primeFactors, p ≤ w) :
    smoothPart w (d * k) = d ↔ ∀ p, p.Prime → p ≤ w → ¬p ∣ k := by
  have hpr : ∀ p ∈ ((d * k).factorization.filter (· ≤ w)).support, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [filtered_factorization, ← Nat.eq_factorization_iff hd hpr]
  constructor
  · intro h p hp hpw
    have hv := DFunLike.congr_fun h p
    simp only [Finsupp.filter_apply, hpw, ↓reduceIte, Nat.factorization_mul hd hk,
      Finsupp.add_apply, Nat.add_eq_left] at hv
    simpa [Nat.factorization_eq_zero_iff, hp, hp.ne_one, hk] using hv
  · intro h
    ext p
    by_cases hpw : p ≤ w
    · have hz : k.factorization p = 0 := by
        by_cases hp : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (h p hp hpw)
        · exact Nat.factorization_eq_zero_of_not_prime k hp
      simp [hpw, Nat.factorization_mul hd hk, hz]
    · have hn : p ∉ d.factorization.support := fun hp => hpw (hs p hp)
      simp [hpw, Finsupp.notMem_support_iff.mp hn]

private theorem unused_coprime {w d e n : ℕ} :
    n.Coprime (unusedPrimeProduct w d e) ↔
      ∀ p, p.Prime → p ≤ w → ¬p ∣ d * e → ¬p ∣ n := by
  rw [unusedPrimeProduct, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hpw hde
    exact hp.coprime_iff_not_dvd.mp
      (h p (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpw, hp⟩, hde⟩)).symm
  · intro h p hp
    obtain ⟨hple, hde⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpw, hpr⟩ := Nat.mem_primesLE.mp hple
    exact (hpr.coprime_iff_not_dvd.mpr (h p hpr hpw hde)).symm

private theorem smooth_mul_gate {w d e k t : ℕ} (hd : d ≠ 0) (hk : k ≠ 0)
    (hs : ∀ p ∈ d.primeFactors, p ≤ w) (he : e ∣ t) (hct : (d * k).Coprime t) :
    smoothPart w (d * k) = d ↔
      (d * k).Coprime (unusedPrimeProduct w d e) ∧ d.Coprime k := by
  rw [smoothPart_mul_eq_iff hd hk hs, unused_coprime]
  constructor
  · intro h
    refine ⟨?_, Nat.coprime_of_dvd fun p hp hpd => h p hp (hs p (hp.mem_primeFactors hpd hd))⟩
    intro p hp hpw hde hpm
    rcases hp.dvd_mul.mp hpm with hpd | hpk
    · exact hde (dvd_mul_of_dvd_left hpd e)
    · exact h p hp hpw hpk
  · rintro ⟨hB, hc⟩ p hp hpw hpk
    have hpm := dvd_mul_of_dvd_right hpk d
    by_cases hprod : p ∣ d * e
    · rcases hp.dvd_mul.mp hprod with hpd | hpe
      · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpk hc
      · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (hpe.trans he) hct
    · exact hB p hp hpw hprod hpm

private def divisorSum (d n : ℕ) : ℤ :=
  ∑ r ∈ (primeRadical d).divisors, if d * r ∣ n then μ r else 0

private theorem divisorSum_of_not_dvd {d n : ℕ} (h : ¬d ∣ n) : divisorSum d n = 0 := by
  exact sum_eq_zero fun r _ => ite_eq_right fun hd => h ((dvd_mul_right d r).trans hd)

private theorem divisorSum_mul {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    divisorSum d (d * k) = if d.Coprime k then 1 else 0 := by
  have hr := radical_ne_zero d
  have hg : (primeRadical d).gcd k ≠ 0 := Nat.gcd_ne_zero_right hk
  have hf : ((primeRadical d).divisors.filter (· ∣ k)) =
      ((primeRadical d).gcd k).divisors := by
    ext r
    simp [Nat.mem_divisors, hr, hg, Nat.dvd_gcd_iff]
  simp only [divisorSum, mul_dvd_mul_iff_left hd, ← Finset.sum_filter, hf,
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  simp only [radical_coprime hd hk]

private theorem indicator_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℤ) else 0) =
      (if P then (1 : ℤ) else 0) * (if Q then (1 : ℤ) else 0) := by
  by_cases h : P <;> simp [h]

/-- Exact two-shift indicator identity, with integer signs and both coprimality gates. -/
theorem smoothPart_crt_indicator {n w d e : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hsd : ∀ p ∈ d.primeFactors, p ≤ w) (hse : ∀ p ∈ e.primeFactors, p ≤ w) :
    (if smoothPart w n = d ∧ smoothPart w (n + 1) = e then (1 : ℤ) else 0) =
      (if n.Coprime (unusedPrimeProduct w d e) then (1 : ℤ) else 0) *
      (if (n + 1).Coprime (unusedPrimeProduct w d e) then (1 : ℤ) else 0) *
      ∑ r ∈ (primeRadical d).divisors, ∑ s ∈ (primeRadical e).divisors,
        (if d * r ∣ n then μ r else 0) * (if e * s ∣ n + 1 then μ s else 0) := by
  have hsum : ∀ n m, (∑ r ∈ (primeRadical d).divisors, ∑ s ∈ (primeRadical e).divisors,
        (if d * r ∣ n then μ r else 0) * (if e * s ∣ m then μ s else 0)) =
        divisorSum d n * divisorSum e m := by
    intro n m
    simp only [divisorSum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  by_cases hdn : d ∣ n
  · by_cases hem : e ∣ n + 1
    · obtain ⟨k, hnk⟩ := hdn
      obtain ⟨j, hmj⟩ := hem
      have hk : k ≠ 0 := fun h => hn (by simp [hnk, h])
      have hj : j ≠ 0 := fun h => Nat.succ_ne_zero n (by simpa only [h, mul_zero] using hmj)
      have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      have h0 : smoothPart w n = d ↔ n.Coprime (unusedPrimeProduct w d e) ∧ d.Coprime k := by
        conv => lhs; rw [hnk]
        rw [smooth_mul_gate hd hk hsd (Dvd.intro j hmj.symm) (hnk ▸ hc), ← hnk]
      have h1 : smoothPart w (n + 1) = e ↔
          (n + 1).Coprime (unusedPrimeProduct w d e) ∧ e.Coprime j := by
        conv => lhs; rw [hmj]
        rw [smooth_mul_gate he hj hse (Dvd.intro k hnk.symm) (hmj ▸ hc.symm), ← hmj]
        simp [unusedPrimeProduct, Nat.mul_comm e d]
      have s0 := divisorSum_mul hd hk
      have s1 := divisorSum_mul he hj
      rw [← hnk] at s0
      rw [← hmj] at s1
      simp only [s0, s1, h0, h1, indicator_and]
      ac_rfl
    · have hs : smoothPart w (n + 1) ≠ e := fun h => hem (h ▸ smoothPart_dvd w (n + 1))
      simp [hs, divisorSum_of_not_dvd hem]
  · have hs : smoothPart w n ≠ d := fun h => hdn (h ▸ smoothPart_dvd w n)
    simp [hs, divisorSum_of_not_dvd hdn]

/-- The two local moduli are coprime and their product divides the square of the prescribed parts. -/
theorem smoothPart_crt_moduli {d e r s : ℕ} (hde : d.Coprime e)
    (hr : r ∈ (primeRadical d).divisors) (hs : s ∈ (primeRadical e).divisors) :
    (d * r).Coprime (e * s) ∧ (d * r) * (e * s) ∣ d ^ 2 * e ^ 2 := by
  have hrd := (Nat.dvd_of_mem_divisors hr).trans d.prod_primeFactors_dvd
  have hse := (Nat.dvd_of_mem_divisors hs).trans e.prod_primeFactors_dvd
  have ha : d * r ∣ d ^ 2 := by simpa [pow_two] using Nat.mul_dvd_mul_left d hrd
  have hb : e * s ∣ e ^ 2 := by simpa [pow_two] using Nat.mul_dvd_mul_left e hse
  exact ⟨Nat.Coprime.of_dvd ha hb ((hde.pow_left 2).pow_right 2), mul_dvd_mul ha hb⟩

/-- Every prime factor of each CRT modulus lies below the same cutoff. -/
theorem smoothPart_crt_prime_bound {w d e r s : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hsd : ∀ p ∈ d.primeFactors, p ≤ w) (hse : ∀ p ∈ e.primeFactors, p ≤ w)
    (hde : d.Coprime e) (hr : r ∈ (primeRadical d).divisors)
    (hs : s ∈ (primeRadical e).divisors) {p : ℕ} (hp : p.Prime)
    (hpm : p ∣ (d * r) * (e * s)) : p ≤ w := by
  obtain h | h := hp.dvd_mul.mp (hpm.trans (smoothPart_crt_moduli hde hr hs).2)
  · exact hsd p (hp.mem_primeFactors (hp.dvd_of_dvd_pow h) hd)
  · exact hse p (hp.mem_primeFactors (hp.dvd_of_dvd_pow h) he)

private theorem card_radical_divisors (d : ℕ) :
    (primeRadical d).divisors.card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors (radical_ne_zero d)]
  calc
    _ = ∏ _p ∈ (primeRadical d).primeFactors, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hsq : Squarefree (primeRadical d) := d.squarefree_prod_primeFactors
      rw [Nat.factorization_eq_one_of_squarefree hsq hp hpd]
    _ = _ := by simp [radical_primeFactors]

/-- Count of signed CRT terms before any cancellations. -/
theorem smoothPart_crt_term_count {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e) :
    ((primeRadical d).divisors ×ˢ (primeRadical e).divisors).card = 2 ^ omega (d * e) := by
  rw [Finset.card_product, card_radical_divisors, card_radical_divisors, ← pow_add]
  simp [omega, Nat.primeFactors_mul hd he, Finset.card_union_of_disjoint hde.disjoint_primeFactors]

/-- Every simultaneous divisibility term is one explicitly represented residue class. -/
theorem smoothPart_crt_residue {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ t < a * b, ∀ n, (a ∣ n ∧ b ∣ n + 1) ↔ n ≡ t [MOD a * b] := by
  refine ⟨Nat.chineseRemainder h 0 (b - 1), Nat.chineseRemainder_lt_mul h _ _ ha hb, ?_⟩
  intro n
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)
  have hz : b ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hm : b ∣ n + 1 ↔ n ≡ b - 1 [MOD b] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro hh
      apply Nat.ModEq.add_right_cancel' 1
      rw [hb1]
      exact hh.trans hz.symm
    · intro hh
      exact (hb1 ▸ hh.add_right 1).trans hz
  rw [← Nat.modEq_zero_iff_dvd, hm]
  constructor
  · rintro ⟨h0, h1⟩
    exact Nat.chineseRemainder_modEq_unique h h0 h1
  · intro hh
    obtain ⟨h0, h1⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr hh
    exact ⟨h0.trans (Nat.chineseRemainder h 0 (b - 1)).property.1,
      h1.trans (Nat.chineseRemainder h 0 (b - 1)).property.2⟩

end AllScalesEPSElliott
