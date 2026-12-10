import AllScalesEPSElliott.LowFrequency.TauSmoothClasses
import AllScalesEPSElliott.LowFrequency.TauArithmeticModelTail
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Core arithmetic for the `k`-fold Piltz divisor function `piltzDivisor k n` (`k ≥ 2`):
1. Multiplicative definition `d_k(n) = ∏_{p ∣ n} C(v_p(n) + k - 1, k - 1)` (with `d_k(0) = 0`),
   proved equal to `tau n` when `k = 2` and bounded by `tau(n)^{k - 1}`.
2. Exact base-`k` valuation `kVal k a` and `k`-stripped core `kCore k a` for ANY `k ≥ 2`
   (prime or composite!), satisfying `a = k ^ kVal k a * kCore k a`, `¬k ∣ kCore k a`,
   `kCore k (k ^ m * a) = kCore k a`, and the unique-shift equivalence
   `a * k ^ r = b * k ^ s ↔ kCore k a = kCore k b ∧ (s : ℤ) - r = kVal k a - kVal k b`.
3. Smooth-class reduction for `d_k(n) = d_k(n + 1)` on the exact same `tauRetainedPairs w T H`
   with shift bound `|piltzClassShift k j| ≤ 2 * (k - 1) * log H`.
-/

namespace AllScalesEPSElliott

open Finset Real
open scoped Classical

noncomputable section

/-- The `k`-fold Piltz divisor function `d_k(n)` (with `d_k(0) = 0`, `d_k(1) = 1`, and
`d_k(p^e) = Nat.choose (e + k - 1) (k - 1)` on prime powers). -/
def piltzDivisor (k n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, Nat.choose (n.factorization p + k - 1) (k - 1)

theorem piltzDivisor_zero (k : ℕ) : piltzDivisor k 0 = 0 := by simp [piltzDivisor]

theorem piltzDivisor_one (k : ℕ) : piltzDivisor k 1 = 1 := by simp [piltzDivisor]

theorem piltzDivisor_pos {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) : 0 < piltzDivisor k n := by
  simp only [piltzDivisor, hn, ↓reduceIte]
  exact Finset.prod_pos fun p _ => Nat.choose_pos (by omega)

theorem piltzDivisor_mul_of_coprime {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    piltzDivisor k (a * b) = piltzDivisor k a * piltzDivisor k b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [piltzDivisor, ha, hb, hab, ↓reduceIte, Nat.primeFactors_mul ha hb]
  rw [Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl; intro p hp
    have h0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
    simp [Nat.factorization_mul ha hb, h0]
  · apply prod_congr rfl; intro p hp
    have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
    simp [Nat.factorization_mul ha hb, h0]

theorem piltzDivisor_prime_pow {k p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    piltzDivisor k (p ^ e) = Nat.choose (e + k - 1) (k - 1) := by
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  simp only [piltzDivisor, hne, ↓reduceIte, Nat.primeFactors_pow p he.ne', hp.primeFactors,
    prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

theorem piltzDivisor_two_eq_tau (n : ℕ) : piltzDivisor 2 n = tau n := by
  by_cases hn : n = 0
  · simp [hn, piltzDivisor, tau]
  · simp only [piltzDivisor, hn, ↓reduceIte, tau, Nat.card_divisors hn]
    apply prod_congr rfl; intro p _
    simp [Nat.choose_one_right]

theorem piltzDivisor_of_squarefree {k n : ℕ} (hk : 1 ≤ k) (h : Squarefree n) :
    piltzDivisor k n = k ^ bigOmega n := by
  have hn : n ≠ 0 := h.ne_zero
  have hcard : n.primeFactors.card = bigOmega n :=
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors.symm.trans
      ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr h)
  simp only [piltzDivisor, hn, ↓reduceIte, ← hcard]
  convert! prod_const (s := n.primeFactors) k using 1
  apply prod_congr rfl; intro p hp
  have hf1 : n.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  rw [hf1, show 1 + k - 1 = k by omega]
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  rw [← Nat.choose_symm hk1, show k - (k - 1) = 1 by omega, Nat.choose_one_right]

theorem piltzDivisor_smooth_rough_squarefree {k w n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0)
    (h : Squarefree (roughPart w n)) :
    piltzDivisor k n = piltzDivisor k (smoothPart w n) * k ^ bigOmegaAbove w n := by
  have hs : smoothPart w n ≠ 0 := ne_zero_of_dvd_ne_zero hn (smoothPart_dvd w n)
  calc piltzDivisor k n
      = piltzDivisor k (smoothPart w n * roughPart w n) := congrArg (piltzDivisor k) (smooth_rough_product hn).symm
    _ = piltzDivisor k (smoothPart w n) * piltzDivisor k (roughPart w n) :=
        piltzDivisor_mul_of_coprime hs h.ne_zero (smooth_rough_coprime hn)
    _ = piltzDivisor k (smoothPart w n) * k ^ bigOmegaAbove w n := by
        rw [piltzDivisor_of_squarefree hk h]; rfl

/-- Elementary binomial upper bound `C(e + m, m) ≤ (e + 1)^m` for all `e, m : ℕ`. -/
theorem choose_add_le_pow (e m : ℕ) : Nat.choose (e + m) m ≤ (e + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * Nat.choose (e + (m + 1)) (m + 1) = (e + m + 1) * Nat.choose (e + m) m := by
      have h := Nat.add_one_mul_choose_eq (e + m) m
      rw [show e + (m + 1) = e + m + 1 by omega]; linarith
    have hle1 : (e + m + 1) ≤ (m + 1) * (e + 1) := by nlinarith
    have hle2 : (m + 1) * Nat.choose (e + (m + 1)) (m + 1) ≤ (m + 1) * (e + 1) ^ (m + 1) := by
      calc (m + 1) * Nat.choose (e + (m + 1)) (m + 1)
          = (e + m + 1) * Nat.choose (e + m) m := hmul
        _ ≤ ((m + 1) * (e + 1)) * (e + 1) ^ m := Nat.mul_le_mul hle1 ih
        _ = (m + 1) * (e + 1) ^ (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hle2 (Nat.succ_pos m)

/-- Key bridge: `d_k(n) ≤ τ(n)^(k - 1)` for every `k ≥ 1` and every `n : ℕ`.
This lets the entire `d_k` proof reuse `tauRetainedPairs w T U` unchanged! -/
theorem piltzDivisor_le_tau_pow (k n : ℕ) (hk : 1 ≤ k) :
    piltzDivisor k n ≤ (tau n) ^ (k - 1) := by
  by_cases hn : n = 0
  · simp [hn, piltzDivisor]
  · simp only [piltzDivisor, hn, ↓reduceIte, tau, Nat.card_divisors hn, ← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro p _
    rw [show n.factorization p + k - 1 = n.factorization p + (k - 1) by omega]
    exact choose_add_le_pow (n.factorization p) (k - 1)

/-- Maximum exponent `e` with `k^e ∣ a` for any integer base `k ≥ 2` (prime or composite). -/
def kVal (k a : ℕ) : ℕ :=
  if hk : 2 ≤ k then
    if ha : a = 0 then 0
    else if hdiv : k ∣ a then
      have : a / k < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      kVal k (a / k) + 1
    else 0
  else 0
termination_by a

/-- The `k`-stripped core `a / k^(kVal k a)` for any base `k ≥ 2`. -/
def kCore (k a : ℕ) : ℕ := a / k ^ kVal k a

theorem kVal_spec {k a : ℕ} (hk : 2 ≤ k) (ha : a ≠ 0) :
    k ^ kVal k a * kCore k a = a ∧ ¬k ∣ kCore k a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    unfold kVal
    rw [dite_eq_left hk, dite_eq_right ha]
    by_cases hdiv : k ∣ a
    · rw [dite_eq_left hdiv]
      have hlt : a / k < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hane : a / k ≠ 0 := by
        intro hz; obtain ⟨c, rfl⟩ := hdiv
        rw [Nat.mul_div_cancel_left _ (by omega : 0 < k)] at hz; simp [hz] at ha
      obtain ⟨hrec, hnd⟩ := ih (a / k) hlt hane
      have hval_eq : kVal k a = kVal k (a / k) + 1 := by
        conv_lhs => unfold kVal; rw [dite_eq_left hk, dite_eq_right ha, dite_eq_left hdiv]
      have hcore_eq : kCore k a = kCore k (a / k) := by
        unfold kCore; rw [hval_eq, pow_succ, mul_comm _ k, ← Nat.div_div_eq_div_mul]
      rw [hcore_eq, pow_succ, mul_assoc, mul_comm k (kCore k (a / k)), ← mul_assoc, hrec,
          Nat.div_mul_cancel hdiv]
      exact ⟨rfl, hnd⟩
    · rw [dite_eq_right hdiv]
      have hval0 : kVal k a = 0 := by
        conv_lhs => unfold kVal; rw [dite_eq_left hk, dite_eq_right ha, dite_eq_right hdiv]
      have hcore0 : kCore k a = a := by unfold kCore; rw [hval0, pow_zero, Nat.div_one]
      rw [hcore0]; exact ⟨by simp, hdiv⟩

theorem kVal_kCore_unique {k a e c : ℕ} (hk : 2 ≤ k) (ha : a ≠ 0)
    (heq : k ^ e * c = a) (hnd : ¬k ∣ c) : e = kVal k a ∧ c = kCore k a := by
  obtain ⟨hspec, hnd'⟩ := kVal_spec hk ha
  have h1 : k ^ e * c = k ^ kVal k a * kCore k a := heq.trans hspec.symm
  have he_eq : e = kVal k a := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : c = k ^ (kVal k a - e) * kCore k a := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k) e)
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]; exact h1
      have hdvd : k ∣ c := by
        rw [h2]; exact (dvd_pow_self k (by omega : kVal k a - e ≠ 0)).mul_right _
      exact hnd hdvd
    · have h2 : kCore k a = k ^ (e - kVal k a) * c := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k) (kVal k a))
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]; exact h1.symm
      have hdvd : k ∣ kCore k a := by
        rw [h2]; exact (dvd_pow_self k (by omega : e - kVal k a ≠ 0)).mul_right _
      exact hnd' hdvd
  subst he_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k) (kVal k a)) h1⟩

theorem kCore_mul_pow {k a m : ℕ} (hk : 2 ≤ k) (ha : a ≠ 0) :
    kCore k (k ^ m * a) = kCore k a ∧ kVal k (k ^ m * a) = m + kVal k a := by
  obtain ⟨hspec, hnd⟩ := kVal_spec hk ha
  have hne : k ^ m * a ≠ 0 := mul_ne_zero (pow_ne_zero m (by omega)) ha
  have heq : k ^ (m + kVal k a) * kCore k a = k ^ m * a := by
    rw [pow_add, mul_assoc, hspec]
  have ⟨hv, hc⟩ := kVal_kCore_unique hk hne heq hnd
  exact ⟨hc.symm, hv.symm⟩

theorem kCore_two_eq_oddPart (a : ℕ) : kCore 2 a = oddPart a ∧ kVal 2 a = a.factorization 2 := by
  by_cases ha : a = 0
  · simp [ha, kCore, kVal, oddPart]
  · have hnd : ¬2 ∣ oddPart a := by
      unfold oddPart
      exact Nat.not_dvd_ordCompl Nat.prime_two ha
    have heq : 2 ^ a.factorization 2 * oddPart a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
    have ⟨hv, hc⟩ := kVal_kCore_unique (k := 2) (by decide) ha heq hnd
    exact ⟨hc.symm, hv.symm⟩

/-- Unique-shift characterization for arbitrary base `k ≥ 2` (prime or composite). -/
theorem piltz_scaled_eq {k a b : ℕ} (hk : 2 ≤ k) (ha : a ≠ 0) (hb : b ≠ 0) (r s : ℕ) :
    a * k ^ r = b * k ^ s ↔
      kCore k a = kCore k b ∧ (s : ℤ) - r = (kVal k a : ℤ) - kVal k b := by
  constructor
  · intro h
    have h1 := kCore_mul_pow hk ha (m := r)
    have h2 := kCore_mul_pow hk hb (m := s)
    rw [mul_comm (k ^ r)] at h1
    rw [mul_comm (k ^ s)] at h2
    have hc : kCore k a = kCore k b := h1.1.symm.trans ((congrArg (kCore k) h).trans h2.1)
    have hv : r + kVal k a = s + kVal k b := h1.2.symm.trans ((congrArg (kVal k) h).trans h2.2)
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hv⟩
    obtain ⟨ha_spec, _⟩ := kVal_spec hk ha
    obtain ⟨hb_spec, _⟩ := kVal_spec hk hb
    have hpow : kVal k a + r = kVal k b + s := by omega
    calc a * k ^ r
        = (k ^ kVal k a * kCore k a) * k ^ r := by rw [ha_spec]
      _ = k ^ (kVal k a + r) * kCore k a := by rw [pow_add]; ring
      _ = k ^ (kVal k b + s) * kCore k b := by rw [hpow, hc]
      _ = (k ^ kVal k b * kCore k b) * k ^ s := by rw [pow_add]; ring
      _ = b * k ^ s := by rw [hb_spec]

/-- Required rough difference `Ω_{>w}(n+1) - Ω_{>w}(n)` for `d_k(n) = d_k(n+1)` on smooth pair `q`. -/
def piltzClassShift (k : ℕ) (q : ℕ × ℕ) : ℤ :=
  (kVal k (piltzDivisor k q.1) : ℤ) - kVal k (piltzDivisor k q.2)

/-- Smooth-part `k`-core agreement condition for `d_k(n) = d_k(n+1)`. -/
def piltzCoreMatch (k : ℕ) (q : ℕ × ℕ) : Prop :=
  kCore k (piltzDivisor k q.1) = kCore k (piltzDivisor k q.2)

theorem piltz_eq_iff_smooth_class {k n w : ℕ} (hk : 2 ≤ k) (hn : n ≠ 0)
    (h0 : Squarefree (roughPart w n)) (h1 : Squarefree (roughPart w (n + 1))) :
    piltzDivisor k n = piltzDivisor k (n + 1) ↔
      piltzCoreMatch k (smoothPart w n, smoothPart w (n + 1)) ∧
      (bigOmegaAbove w (n + 1) : ℤ) - bigOmegaAbove w n =
        piltzClassShift k (smoothPart w n, smoothPart w (n + 1)) := by
  have hk1 : 1 ≤ k := by omega
  rw [piltzDivisor_smooth_rough_squarefree hk1 hn h0,
      piltzDivisor_smooth_rough_squarefree hk1 (Nat.succ_ne_zero n) h1]
  exact piltz_scaled_eq hk
    (piltzDivisor_pos hk1 (ne_zero_of_dvd_ne_zero hn (smoothPart_dvd w n))).ne'
    (piltzDivisor_pos hk1 (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero n) (smoothPart_dvd w (n + 1)))).ne' _ _

/-- Shift bound on `tauRetainedPairs w T H`: `|piltzClassShift k j| ≤ 2 * (k - 1) * log H`! -/
theorem piltzClassShift_bound {k w : ℕ} (hk : 2 ≤ k) {T H : ℝ} (_hH : 1 ≤ H)
    {j : ℕ × ℕ} (hj : j ∈ tauRetainedPairs w T H) :
    |(piltzClassShift k j : ℝ)| ≤ 2 * ((k - 1 : ℕ) : ℝ) * log H := by
  obtain ⟨_, ha, h1, h2⟩ := mem_filter.mp hj
  have hk1 : 1 ≤ k := by omega
  have hbound (d : ℕ) (hd : d ≠ 0) (htau : (tau d : ℝ) ≤ H) :
      (kVal k (piltzDivisor k d) : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) * log H := by
    have hdp := piltzDivisor_pos hk1 hd
    obtain ⟨hspec, _⟩ := kVal_spec hk hdp.ne'
    have hcore_pos : 1 ≤ kCore k (piltzDivisor k d) := by
      by_contra hz; have h0 : kCore k (piltzDivisor k d) = 0 := by omega
      rw [h0, mul_zero] at hspec; exact hdp.ne' hspec.symm
    have hpow_le : k ^ kVal k (piltzDivisor k d) ≤ piltzDivisor k d := by
      calc k ^ kVal k (piltzDivisor k d) = k ^ kVal k (piltzDivisor k d) * 1 := (mul_one _).symm
           _ ≤ k ^ kVal k (piltzDivisor k d) * kCore k (piltzDivisor k d) := Nat.mul_le_mul_left _ hcore_pos
           _ = piltzDivisor k d := hspec
    have hle_tau : piltzDivisor k d ≤ (tau d) ^ (k - 1) := piltzDivisor_le_tau_pow k d hk1
    have hle_H : ((k : ℝ) ^ kVal k (piltzDivisor k d)) ≤ H ^ (k - 1) := by
      have h1' : ((k : ℝ) ^ kVal k (piltzDivisor k d)) ≤ ((tau d : ℝ) ^ (k - 1)) := by
        exact_mod_cast hpow_le.trans hle_tau
      exact h1'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) htau (k - 1))
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hl := Real.log_le_log (pow_pos (by linarith) _) hle_H
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ log (k : ℝ) :=
      (show (1 / 2 : ℝ) ≤ log 2 by linarith only [Real.log_two_gt_d9]).trans (log_le_log (by norm_num) hk2)
    have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (kVal k (piltzDivisor k d)))
    linarith only [hl, hh]
  unfold piltzClassShift
  push_cast
  rw [abs_le]
  constructor <;>
    linarith only [hbound j.1 ha.1 h1, hbound j.2 ha.2.1 h2,
      Nat.cast_nonneg (α := ℝ) (kVal k (piltzDivisor k j.1)),
      Nat.cast_nonneg (α := ℝ) (kVal k (piltzDivisor k j.2))]

end
end AllScalesEPSElliott
