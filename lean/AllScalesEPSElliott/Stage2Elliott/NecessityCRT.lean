import AllScalesEPSElliott.Defs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset

noncomputable section

private def crtSign (D : Finset ℕ) (p : ℕ → ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1 : ℂ) ^ (∑ i ∈ D, bigOmega i * n.factorization (p i))

private theorem crtSign_mul (D : Finset ℕ) (p : ℕ → ℕ) (u v : ℕ) :
    crtSign D p (u*v) = crtSign D p u * crtSign D p v := by
  by_cases hu : u = 0
  · simp [crtSign, hu]
  by_cases hv : v = 0
  · simp [crtSign, hv]
  simp [crtSign, hu, hv, Nat.factorization_mul, Finsupp.add_apply, mul_add,
    Finset.sum_add_distrib, pow_add]

private theorem crtSign_single {D : Finset ℕ} {p : ℕ → ℕ} {n i : ℕ} (hn : n ≠ 0)
    (hi : i ∈ D) (hf : n.factorization (p i) = 1)
    (hrest : ∀ j ∈ D, j ≠ i → ¬ p j ∣ n) :
    crtSign D p n = (-1 : ℂ) ^ bigOmega i := by
  simp only [crtSign, ite_eq_right hn]
  rw [sum_eq_single i, hf, mul_one]
  · intro j hj hji
    rw [Nat.factorization_eq_zero_of_not_dvd (hrest j hj hji), mul_zero]
  · exact fun h => False.elim (h hi)

private theorem exact_one_of_residue {x p : ℕ} (hp : p.Prime)
    (hx : x ≡ p [MOD p^2]) : x.factorization p = 1 := by
  have hlt : p < p^2 := by simpa only [pow_two, lt_mul_iff_one_lt_right hp.pos] using hp.one_lt
  have hnot : ¬ p^2 ∣ x := by
    intro h
    have hz := hx.symm.trans h.modEq_zero_nat
    exact hp.ne_zero (hz.eq_of_lt_of_lt hlt (pow_pos hp.pos _))
  have hx0 : x ≠ 0 := by rintro rfl; exact hnot (dvd_zero _)
  have hdiv : p ∣ x := Nat.modEq_zero_iff_dvd.mp <|
    (hx.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))).trans (dvd_refl p).modEq_zero_nat
  have h1 := (hp.pow_dvd_iff_le_factorization (k:=1) hx0).mp (by simpa using hdiv)
  have h2 := mt (hp.pow_dvd_iff_le_factorization (k:=2) hx0).mpr hnot
  omega

/-- An arbitrary positive shift can prescribe the Liouville sign at every translated
point of a finite prefix. The witnesses include the CRT residues and a completely
multiplicative complex sign function. -/
theorem unrestricted_h_crt_counterexample (N : ℕ) (hN : 1 ≤ N) :
    ∃ (p : ℕ → ℕ) (h : ℕ) (f : ℕ → ℂ), Function.Injective p ∧ 0 < h ∧
      (∀ i ∈ Icc 1 N, (p i).Prime ∧ N < p i ∧
        h ≡ p i - i [MOD (p i)^2] ∧ f (p i) = (ArithmeticFunction.liouville i : ℂ)) ∧
      f 1 = 1 ∧ (∀ n, ‖f n‖ ≤ 1) ∧ (∀ a b, f (a*b) = f a * f b) ∧
      (1/(N:ℂ)) * (∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n : ℂ) * f (n+h)) = 1 := by
  classical
  let D := Icc 1 N
  let p (i : ℕ) := Nat.nth Nat.Prime (N+i)
  have hp (i) : (p i).Prime := Nat.prime_nth_prime _
  have hgt (i) : N < p i := by
    have hb := Nat.add_two_le_nth_prime (N+i)
    change N < Nat.nth Nat.Prime (N+i)
    omega
  have hinj : Function.Injective p := by
    intro a b he
    exact Nat.add_left_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
  have pp : Set.Pairwise (D : Set ℕ) (fun i j => ((p i)^2).Coprime ((p j)^2)) := by
    intro i _ j _ hne
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hne)).pow_left _).pow_right _
  obtain ⟨h, hcrt⟩ := Nat.chineseRemainderOfFinset (fun i => p i-i) (fun i => (p i)^2)
    D (fun i _ => pow_ne_zero _ (hp i).ne_zero) pp
  have hr (i) (hi : i ∈ D) : i+h ≡ p i [MOD (p i)^2] := by
    have hi' := (mem_Icc.mp hi).2.trans (hgt i).le
    simpa only [Nat.add_sub_of_le hi'] using (hcrt i hi).add_left i
  have hd (i) (hi : i ∈ D) : p i ∣ i+h := by
    exact Nat.modEq_zero_iff_dvd.mp (((hr i hi).of_dvd
      (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (dvd_refl _).modEq_zero_nat)
  have hh : 0 < h := by
    by_contra! hh
    have he := hd 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
    rw [show h = 0 by omega, add_zero] at he
    exact (hp 1).not_dvd_one he
  have hrest (i) (hi : i ∈ D) (j) (hj : j ∈ D) (hne : j ≠ i) : ¬ p j ∣ i+h := by
    intro hij
    have hc := ((hd j hj).modEq_zero_nat.trans hij.modEq_zero_nat.symm).add_right_cancel' h
    exact hne (hc.eq_of_lt_of_lt ((mem_Icc.mp hj).2.trans_lt (hgt j))
      ((mem_Icc.mp hi).2.trans_lt (hgt j)))
  have hliouville (i : ℕ) (hi : i ∈ D) :
      (ArithmeticFunction.liouville i : ℂ) = (-1 : ℂ) ^ bigOmega i := by
    rw [ArithmeticFunction.liouville_apply (by have := (mem_Icc.mp hi).1; omega)]
    push_cast
    rfl
  have hval (i) (hi : i ∈ D) :
      crtSign D p (i+h) = (-1 : ℂ)^bigOmega i :=
    crtSign_single (by omega) hi (exact_one_of_residue (hp i) (hr i hi)) (hrest i hi)
  refine ⟨p, h, crtSign D p, hinj, hh, ?_, ?_, ?_, crtSign_mul D p, ?_⟩
  · intro i hi
    refine ⟨hp i, hgt i, hcrt i hi, ?_⟩
    rw [hliouville i hi]
    apply crtSign_single (hp i).ne_zero hi (hp i).factorization_self
    intro j _ hne
    exact ((hp i).eq_one_or_self_of_dvd _ · |>.elim (hp j).ne_one (hinj.ne hne))
  · simp [crtSign]
  · intro n
    by_cases hn : n = 0 <;> simp [crtSign, hn]
  · have he (i) (hi : i ∈ D) : (ArithmeticFunction.liouville i : ℂ) * crtSign D p (i+h) = 1 := by
      rw [hliouville i hi, hval i hi, ← mul_pow]
      simp
    rw [sum_congr rfl he]
    simp [D, Nat.card_Icc, show N ≠ 0 by omega]

end
end AllScalesEPSElliott
