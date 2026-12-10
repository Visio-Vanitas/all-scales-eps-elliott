import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Local density series `sqfPairDensity h l b` for simultaneous squarefree pairs `(n, n + h)`
in arithmetic progressions `n ≡ b (mod l)`, together with quantitative tail truncation bounds
and the Möbius-square divisor identity.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- Compatibility of the simultaneous congruences `n ≡ b (mod l)`, `d₁² ∣ n`, `d₂² ∣ n + h`. -/
def sqfPairCompat (h l : ℕ) (b : ℤ) (d₁ d₂ : ℕ) : Prop :=
  ∃ r : ℕ, r < Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) ∧
    (r : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ d₁ ^ 2 ∣ r ∧ d₂ ^ 2 ∣ r + h

/-- Single term of the exact local squarefree-pair density series. -/
def sqfPairTerm (h l : ℕ) (b : ℤ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ sqfPairCompat h l b p.1 p.2 then
    ((μ p.1 : ℝ) * (μ p.2 : ℝ) * (l : ℝ)) / (Nat.lcm l (Nat.lcm (p.1 ^ 2) (p.2 ^ 2)) : ℝ)
  else 0

/-- Exact local density of simultaneous squarefree pairs `(n, n + h)` in the progression
`n ≡ b (mod l)` (normalized by `1 / l`). -/
def sqfPairDensity (h l : ℕ) (b : ℤ) : ℝ :=
  ∑' p : ℕ × ℕ, sqfPairTerm h l b p

theorem sum_Icc_add_one {a b : ℕ} (h : a ≤ b + 1) (f : ℕ → ℝ) :
    (∑ n ∈ Icc a (b + 1), f n) = (∑ n ∈ Icc a b, f n) + f (b + 1) := by
  have heq : Icc a (b + 1) = insert (b + 1) (Icc a b) := by ext n; simp; omega
  rw [heq, sum_insert (by simp), add_comm]

theorem tsum_finset_sum' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' a : α, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : Summable (f i) := hf i (mem_insert_self i s)
    have hss : Summable (fun a => ∑ j ∈ s, f j a) :=
      summable_sum fun j hj => hf j (mem_insert_of_mem hj)
    simp_rw [sum_insert hi]
    rw [hsi.tsum_add hss, ih (fun j hj => hf j (mem_insert_of_mem hj))]

theorem moebius_sq_eq_sum_sq_dvd {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    ((μ n : ℝ) ^ 2) = ∑ d ∈ Icc 1 N, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
  let m : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hm_pos : 0 < m := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hdvd_iff (d : ℕ) (hd : 0 < d) : d ^ 2 ∣ n ↔ d ∣ m := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd.ne') hn.ne',
        ← Nat.factorization_le_iff_dvd hd.ne' hm_ne]
    have hfm : m.factorization = ∑ p ∈ n.primeFactors, Finsupp.single p (n.factorization p / 2) := by
      dsimp only [m]
      rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      exact sum_congr rfl fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pow
    have hfm_apply (q : ℕ) : m.factorization q = ∑ p ∈ n.primeFactors, Finsupp.single p (n.factorization p / 2) q := by
      rw [hfm]
      induction n.primeFactors using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [sum_insert ha]
    constructor
    · intro h p; have hp' := h p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp'
      rw [hfm_apply]
      by_cases hmem : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p (fun q _ hqp => Finsupp.single_eq_of_ne (Ne.symm hqp))
          (fun hnot => absurd hmem hnot), Finsupp.single_eq_same]; omega
      · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem; omega
    · intro h p; have hp' := h p
      rw [hfm_apply] at hp'
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hmem : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p (fun q _ hqp => Finsupp.single_eq_of_ne (Ne.symm hqp))
          (fun hnot => absurd hmem hnot), Finsupp.single_eq_same] at hp'; omega
      · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
        have hsum0 : (∑ q ∈ n.primeFactors, Finsupp.single q (n.factorization q / 2) p) = 0 :=
          sum_eq_zero fun q hq => Finsupp.single_eq_of_ne (fun hqp => hmem (hqp ▸ hq))
        rw [hsum0] at hp'; omega
  have hm_le : m ≤ N := by
    have hmsq : m ^ 2 ∣ n := (hdvd_iff m hm_pos).mpr dvd_rfl
    exact (by rw [sq]; exact Nat.le_mul_self m : m ≤ m ^ 2).trans ((Nat.le_of_dvd hn hmsq).trans hnN)
  have hfilter : (Icc 1 N).filter (fun d => d ^ 2 ∣ n) = m.divisors := by
    ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩; exact ⟨(hdvd_iff d hd1).mp hd2, hm_ne⟩
    · rintro ⟨hdm, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
      exact ⟨⟨hdpos, (Nat.le_of_dvd hm_pos hdm).trans hm_le⟩, (hdvd_iff d hdpos).mpr hdm⟩
  rw [← sum_filter, hfilter]
  have hmu_sum : (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := by
    have h1 : (∑ d ∈ m.divisors, (μ d : ℤ)) = if m = 1 then 1 else 0 := by
      have hm := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hm
      rw [← hm, Nat.sum_divisorsAntidiagonal
        (f := fun x y => μ x * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)]
      apply sum_congr rfl; intro d hd
      have hmd : m / d ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hd)⟩
      simp [ArithmeticFunction.zeta_apply, hmd]
    exact_mod_cast h1
  rw [hmu_sum]
  have hsqf : Squarefree n ↔ m = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one hn.ne']
    constructor
    · intro h; dsimp only [m]; apply Finset.prod_eq_one; intro p hp
      have := h p; rw [show n.factorization p / 2 = 0 by omega, pow_zero]
    · intro hm1 p
      by_cases hmem : p ∈ n.primeFactors
      · have hd : p ^ (n.factorization p / 2) ∣ m :=
          Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q / 2)) hmem
        rw [hm1, Nat.dvd_one] at hd
        have hprime := Nat.prime_of_mem_primeFactors hmem
        have h0 : n.factorization p / 2 = 0 := by
          by_contra hne; have := Nat.one_lt_pow hne hprime.one_lt; omega
        omega
      · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem; omega
  by_cases hsf : Squarefree n
  · rw [ite_eq_left (hsqf.mp hsf), ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · rw [ite_eq_right (fun h1 => hsf (hsqf.mpr h1)), ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp

theorem inv_sq_tail_le (D : ℕ) : (∑' n : ℕ, if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤
    if D = 0 then 2 else 2 / (D : ℝ) := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div]
  have hsub : Summable (fun n : ℕ => if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
    hsum.of_nonneg_of_le (fun n => by split <;> positivity) (fun n => by split <;> [exact le_rfl; positivity])
  have hpartial (M : ℕ) : (∑ n ∈ range M, if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤
      if D = 0 then 2 else 2 / (D : ℝ) := by
    by_cases hD0 : D = 0
    · subst hD0; simp only [↓reduceIte]
      have htel (k : ℕ) : (∑ n ∈ Icc 2 (k + 1), (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [show k + 1 + 1 = (k + 1) + 1 from rfl, sum_Icc_add_one (by omega)]
          have h1 : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
            push_cast; field_simp; nlinarith
          linarith
      cases M with
      | zero => simp
      | succ M =>
        cases M with
        | zero => simp
        | succ M =>
          have hsplit : (∑ n ∈ range (M + 2), if 0 < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
              1 + ∑ n ∈ Icc 2 (M + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
            have h0 : range (M + 2) = {0} ∪ ({1} ∪ Icc 2 (M + 1)) := by ext n; simp; omega
            rw [h0, sum_union (by simp), sum_union (by simp), sum_singleton, sum_singleton]
            simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_lt_one, Nat.cast_one, one_pow, div_one]
            congr 1; exact sum_congr rfl fun n hn => ite_eq_left (by have := (mem_Icc.mp hn).1; omega)
          rw [hsplit]
          have h1 := htel M
          have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
          linarith
    · rw [ite_eq_right hD0]
      have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
      have htel (k : ℕ) : (∑ n ∈ Icc (D + 1) (D + k), (1 : ℝ) / (n : ℝ) ^ 2) ≤
          1 / (D : ℝ) - 1 / ((D + k : ℕ) : ℝ) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show D + (k + 1) = (D + k) + 1 by omega, sum_Icc_add_one (by omega)]
          have hDk : (0 : ℝ) < ((D + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < D + k by omega)
          have h1 : (1 : ℝ) / (((D + k + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / ((D + k : ℕ) : ℝ) - 1 / ((D + k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; nlinarith
          linarith
      by_cases hMD : M ≤ D + 1
      · have hz : (∑ n ∈ range M, if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) = 0 :=
          sum_eq_zero fun n hn => ite_eq_right (by have := mem_range.mp hn; omega)
        rw [hz]; positivity
      · have heq : (∑ n ∈ range M, if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) =
            ∑ n ∈ Icc (D + 1) (M - 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [← sum_filter]; congr 1; ext n; simp; omega
        rw [heq, show M - 1 = D + (M - 1 - D) by omega]
        have h1 := htel (M - 1 - D)
        have h2 : (0 : ℝ) ≤ 1 / ((D + (M - 1 - D) : ℕ) : ℝ) := by positivity
        have h3 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
        have h4 : (2 : ℝ) / (D : ℝ) = 2 * (1 / (D : ℝ)) := by ring
        linarith
  exact hsub.tsum_le_of_sum_range_le hpartial

theorem sqfPairCompat_gcd_dvd {h l : ℕ} {b : ℤ} {d₁ d₂ : ℕ}
    (hc : sqfPairCompat h l b d₁ d₂) : (Nat.gcd d₁ d₂) ^ 2 ∣ h := by
  obtain ⟨r, _, _, h1, h2⟩ := hc
  exact (Nat.dvd_add_right ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d₁ d₂) 2).trans h1)).mp
    ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right d₁ d₂) 2).trans h2)

theorem inv_lcm_le_gcd_sq {l d₁ d₂ : ℕ} (hl : 1 ≤ l) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (1 : ℝ) / (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ) ≤
      ((Nat.gcd d₁ d₂ : ℝ) ^ 2) / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) := by
  have hLpos : 0 < Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) :=
    Nat.lcm_pos hl (Nat.lcm_pos (pow_pos hd₁ 2) (pow_pos hd₂ 2))
  have hLge : Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ≤ Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) :=
    Nat.le_of_dvd hLpos (Nat.dvd_lcm_right _ _)
  have hgcd_sq : Nat.gcd (d₁ ^ 2) (d₂ ^ 2) = (Nat.gcd d₁ d₂) ^ 2 := by
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left d₁ d₂
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right d₁ d₂
    set g := Nat.gcd d₁ d₂
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
    have ha' : d₁ = g * a := ha
    have hb' : d₂ = g * b := hb
    have hcop : Nat.Coprime a b := by
      have h1 : g * Nat.gcd a b = g := by rw [← Nat.gcd_mul_left, ← ha', ← hb']
      exact Nat.eq_of_mul_eq_mul_left hg0 (by simpa using h1)
    calc Nat.gcd (d₁ ^ 2) (d₂ ^ 2)
        = Nat.gcd ((g * a) ^ 2) ((g * b) ^ 2) := by rw [ha', hb']
      _ = Nat.gcd (g ^ 2 * a ^ 2) (g ^ 2 * b ^ 2) := by rw [mul_pow, mul_pow]
      _ = g ^ 2 * Nat.gcd (a ^ 2) (b ^ 2) := Nat.gcd_mul_left _ _ _
      _ = g ^ 2 := by rw [(hcop.pow 2 2).gcd_eq_one, mul_one]
  have hlcm_sq : Nat.lcm (d₁ ^ 2) (d₂ ^ 2) * (Nat.gcd d₁ d₂) ^ 2 = d₁ ^ 2 * d₂ ^ 2 := by
    rw [← hgcd_sq, Nat.lcm_mul_gcd]
  have hgpos : (0 : ℝ) < (Nat.gcd d₁ d₂ : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left d₂ hd₁) 2
  have hden : ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) / ((Nat.gcd d₁ d₂ : ℝ) ^ 2) ≤
      (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ) := by
    rw [div_le_iff₀ hgpos]
    have hcast : (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) * (Nat.gcd d₁ d₂ : ℝ) ^ 2 =
        (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by exact_mod_cast hlcm_sq
    rw [← hcast]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLge) hgpos.le
  calc (1 : ℝ) / (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ)
      ≤ 1 / (((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) / ((Nat.gcd d₁ d₂ : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by
            have hp1 : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
            have hp2 : (0 : ℝ) < d₂ := by exact_mod_cast hd₂
            positivity) hden
    _ = ((Nat.gcd d₁ d₂ : ℝ) ^ 2) / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) := by rw [one_div_div]

theorem gcd_pair_piece {h g : ℕ} (hg : g ∈ h.divisors) (K₁ K₂ : ℕ) :
    Summable (fun p : ℕ × ℕ => if g ∣ p.1 ∧ g ∣ p.2 ∧ K₁ < p.1 ∧ K₂ < p.2 then
        (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) ∧
    (∑' p : ℕ × ℕ, if g ∣ p.1 ∧ g ∣ p.2 ∧ K₁ < p.1 ∧ K₂ < p.2 then
        (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) ≤
      ((if K₁ / g = 0 then 2 else 2 / ((K₁ / g : ℕ) : ℝ)) *
       (if K₂ / g = 0 then 2 else 2 / ((K₂ / g : ℕ) : ℝ))) / (g : ℝ) ^ 2 := by
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div]
  let f1 (a : ℕ) : ℝ := if K₁ / g < a then (1 : ℝ) / (a : ℝ) ^ 2 else 0
  let f2 (b : ℕ) : ℝ := if K₂ / g < b then (1 : ℝ) / (b : ℝ) ^ 2 else 0
  have hf1 : Summable f1 :=
    hbase.of_nonneg_of_le (fun a => by dsimp [f1]; split <;> positivity)
      (fun a => by dsimp [f1]; split <;> [exact le_rfl; positivity])
  have hf2 : Summable f2 :=
    hbase.of_nonneg_of_le (fun b => by dsimp [f2]; split <;> positivity)
      (fun b => by dsimp [f2]; split <;> [exact le_rfl; positivity])
  have hprod : Summable (fun q : ℕ × ℕ => (1 / (g : ℝ) ^ 2) * (f1 q.1 * f2 q.2)) :=
    (hf1.mul_of_nonneg hf2 (fun a => by dsimp [f1]; split <;> positivity)
      (fun b => by dsimp [f2]; split <;> positivity)).mul_left _
  let emb : ℕ × ℕ → ℕ × ℕ := fun q => (g * q.1, g * q.2)
  have hinj : Function.Injective emb := fun q₁ q₂ heq =>
    Prod.ext (Nat.eq_of_mul_eq_mul_left hg0 (congrArg Prod.fst heq))
      (Nat.eq_of_mul_eq_mul_left hg0 (congrArg Prod.snd heq))
  let F : ℕ × ℕ → ℝ := fun p =>
    if g ∣ p.1 ∧ g ∣ p.2 ∧ K₁ < p.1 ∧ K₂ < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0
  have hcomp (q : ℕ × ℕ) : F (emb q) = (1 / (g : ℝ) ^ 2) * (f1 q.1 * f2 q.2) := by
    dsimp only [F, emb, f1, f2]
    have hk1 : K₁ < g * q.1 ↔ K₁ / g < q.1 := by rw [Nat.div_lt_iff_lt_mul hg0, Nat.mul_comm]
    have hk2 : K₂ < g * q.2 ↔ K₂ / g < q.2 := by rw [Nat.div_lt_iff_lt_mul hg0, Nat.mul_comm]
    simp only [dvd_mul_right, true_and, hk1, hk2]
    by_cases h1 : K₁ / g < q.1 <;> by_cases h2 : K₂ / g < q.2
    · simp only [h1, h2, and_self, ↓reduceIte]; push_cast
      have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
      field_simp [hgr]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hsupp : Function.support F ⊆ Set.range emb := by
    intro p hp
    simp only [F, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨⟨⟨a, ha⟩, ⟨c, hc⟩, _, _⟩, _⟩ := hp
    exact ⟨(a, c), Prod.ext ha.symm hc.symm⟩
  have hzero : ∀ p ∉ Set.range emb, F p = 0 := fun p hp => by
    by_contra hne; exact hp (hsupp hne)
  have hs : Summable F := by
    rw [← hinj.summable_iff hzero]; simpa only [Function.comp_def, hcomp] using hprod
  refine ⟨hs, ?_⟩
  rw [← hinj.tsum_eq hsupp]; simp_rw [hcomp, tsum_mul_left]
  rw [← tsum_mul_tsum_of_summable_norm hf1.norm hf2.norm, one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (inv_sq_tail_le (K₁ / g)) (inv_sq_tail_le (K₂ / g))
    (tsum_nonneg fun _ => by dsimp [f2]; split <;> positivity) (by split <;> positivity)

theorem div_g_tail_bound {h g D : ℕ} (hg : g ∈ h.divisors) (hD : 1 ≤ D) :
    ((if D / g = 0 then (2 : ℝ) else 2 / ((D / g : ℕ) : ℝ)) * 2) / (g : ℝ) ^ 2 ≤ 8 / ((D : ℝ) * (g : ℝ)) := by
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  have hgr : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg0
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hDg : D / g = 0
  · rw [ite_eq_left hDg]
    have hDlt : (D : ℝ) < (g : ℝ) := by exact_mod_cast (Nat.div_eq_zero_iff.mp hDg).resolve_left hg0.ne'
    rw [div_le_div_iff₀ (sq_pos_of_pos hgr) (mul_pos hDr hgr)]; nlinarith
  · rw [ite_eq_right hDg]
    have hDg1 : 1 ≤ D / g := Nat.pos_of_ne_zero hDg
    have hle : (D : ℝ) ≤ 2 * (g : ℝ) * ((D / g : ℕ) : ℝ) := by
      have hq := Nat.div_add_mod D g; have hm : D % g < g := Nat.mod_lt D hg0
      have h2 : g ≤ g * (D / g) := Nat.le_mul_of_pos_right g hDg1
      exact_mod_cast (show D ≤ 2 * g * (D / g) by nlinarith)
    have hDgr : (0 : ℝ) < ((D / g : ℕ) : ℝ) := by exact_mod_cast hDg1
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (mul_pos hDgr (sq_pos_of_pos hgr)) (mul_pos hDr hgr)]
    nlinarith

theorem sqfPairTerm_tail {h l D : ℕ} (hh : 1 ≤ h) (hl : 1 ≤ l) (hD : 1 ≤ D) (b : ℤ) :
    Summable (sqfPairTerm h l b) ∧
    |sqfPairDensity h l b - ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, sqfPairTerm h l b (d₁, d₂)| ≤
      16 * (l : ℝ) * (h : ℝ) / (D : ℝ) := by
  have hbound (p : ℕ × ℕ) : |sqfPairTerm h l b p| ≤
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (Nat.gcd p.1 p.2) ^ 2 ∣ h then
        (l : ℝ) * ((Nat.gcd p.1 p.2 : ℝ) ^ 2) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0 := by
    unfold sqfPairTerm
    split_ifs with h1 h2
    · have hmu1 : |(μ p.1 : ℝ)| ≤ 1 := by rcases moebius_eq_or p.1 with h' | h' | h' <;> simp [h']
      have hmu2 : |(μ p.2 : ℝ)| ≤ 1 := by rcases moebius_eq_or p.2 with h' | h' | h' <;> simp [h']
      simp only [abs_div, abs_mul, Nat.abs_cast]
      have h12 : |(μ p.1 : ℝ)| * |(μ p.2 : ℝ)| ≤ 1 :=
        (mul_le_mul hmu1 hmu2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hinv := inv_lcm_le_gcd_sq hl h1.1 h1.2.1
      calc |(μ p.1 : ℝ)| * |(μ p.2 : ℝ)| * (l : ℝ) / (Nat.lcm l (Nat.lcm (p.1 ^ 2) (p.2 ^ 2)) : ℝ)
          ≤ (l : ℝ) * (1 / (Nat.lcm l (Nat.lcm (p.1 ^ 2) (p.2 ^ 2)) : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity)
        _ ≤ (l : ℝ) * (((Nat.gcd p.1 p.2 : ℝ) ^ 2) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg l)
        _ = _ := by rw [mul_div_assoc]
    · exfalso; exact h2 ⟨h1.1, h1.2.1, sqfPairCompat_gcd_dvd h1.2.2⟩
    · rw [abs_zero]; positivity
    · simp
  have hsum_maj : Summable (fun p : ℕ × ℕ => (l : ℝ) * ∑ g ∈ h.divisors,
      if g ∣ p.1 ∧ g ∣ p.2 ∧ 0 < p.1 ∧ 0 < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) :=
    (summable_sum fun g hg => (gcd_pair_piece hg 0 0).1).mul_left _
  have hsum_term : Summable (sqfPairTerm h l b) := by
    refine Summable.of_norm_bounded hsum_maj fun p => ?_
    rw [Real.norm_eq_abs]; refine (hbound p).trans ?_
    split_ifs with h1
    · rw [mul_sum]
      have hg_mem : Nat.gcd p.1 p.2 ∈ h.divisors :=
        Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans h1.2.2, by omega⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun g => (l : ℝ) * _)
        (fun g _ => by split <;> positivity) hg_mem)
      rw [ite_eq_left ⟨Nat.gcd_dvd_left p.1 p.2, Nat.gcd_dvd_right p.1 p.2, h1.1, h1.2.1⟩, mul_div_assoc]
    · exact mul_nonneg (Nat.cast_nonneg l) (sum_nonneg fun g _ => by split <;> positivity)
  refine ⟨hsum_term, ?_⟩
  let box : Finset (ℕ × ℕ) := Icc 1 D ×ˢ Icc 1 D
  rw [(Finset.sum_product _ _ _).symm, sqfPairDensity]
  have hdiff : (∑' p : ℕ × ℕ, sqfPairTerm h l b p) - ∑ p ∈ box, sqfPairTerm h l b p =
      ∑' p : ℕ × ℕ, if p ∉ box then sqfPairTerm h l b p else 0 := by
    have hfin : ∑ p ∈ box, sqfPairTerm h l b p = ∑' p : ℕ × ℕ, if p ∈ box then sqfPairTerm h l b p else 0 := by
      rw [tsum_eq_sum (s := box) (fun p hp => ite_eq_right hp)]
      exact sum_congr rfl fun p hp => (ite_eq_left hp).symm
    have hs1 : Summable (fun p => if p ∈ box then sqfPairTerm h l b p else 0) :=
      summable_of_ne_finset_zero (s := box) (fun p hp => ite_eq_right hp)
    have hs2 : Summable (fun p => if p ∉ box then sqfPairTerm h l b p else 0) :=
      Summable.of_norm_bounded hsum_term.norm fun p => by split <;> simp
    rw [hfin, sub_eq_iff_eq_add', ← hs1.tsum_add hs2]
    congr 1; ext p; by_cases hp : p ∈ box <;> simp [hp]
  rw [hdiff]
  have hrhs_sum : Summable (fun p : ℕ × ℕ => (l : ℝ) * ∑ g ∈ h.divisors,
      ((if g ∣ p.1 ∧ g ∣ p.2 ∧ D < p.1 ∧ 0 < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) +
       (if g ∣ p.1 ∧ g ∣ p.2 ∧ 0 < p.1 ∧ D < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0))) :=
    (summable_sum fun g hg => (gcd_pair_piece hg D 0).1.add (gcd_pair_piece hg 0 D).1).mul_left _
  have htail_pt (p : ℕ × ℕ) : ‖if p ∉ box then sqfPairTerm h l b p else 0‖ ≤
      (l : ℝ) * ∑ g ∈ h.divisors,
        ((if g ∣ p.1 ∧ g ∣ p.2 ∧ D < p.1 ∧ 0 < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) +
         (if g ∣ p.1 ∧ g ∣ p.2 ∧ 0 < p.1 ∧ D < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0)) := by
    rw [Real.norm_eq_abs]; by_cases hp : p ∉ box
    · rw [ite_eq_left hp]; refine (hbound p).trans ?_
      split_ifs with h1
      · have hnot : D < p.1 ∨ D < p.2 := by
          by_contra hle; push Not at hle
          exact hp (mem_product.mpr ⟨mem_Icc.mpr ⟨h1.1, hle.1⟩, mem_Icc.mpr ⟨h1.2.1, hle.2⟩⟩)
        have hg_mem : Nat.gcd p.1 p.2 ∈ h.divisors :=
          Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans h1.2.2, by omega⟩
        rw [mul_sum]
        refine le_trans ?_ (Finset.single_le_sum (f := fun g => (l : ℝ) * _)
          (fun g _ => mul_nonneg (Nat.cast_nonneg l) (add_nonneg (by split <;> positivity) (by split <;> positivity))) hg_mem)
        rcases hnot with hd1 | hd2
        · rw [ite_eq_left ⟨Nat.gcd_dvd_left p.1 p.2, Nat.gcd_dvd_right p.1 p.2, hd1, h1.2.1⟩, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
          exact le_add_of_nonneg_right (by split <;> positivity)
        · rw [ite_eq_left (c := Nat.gcd p.1 p.2 ∣ p.1 ∧ Nat.gcd p.1 p.2 ∣ p.2 ∧ 0 < p.1 ∧ D < p.2)
              ⟨Nat.gcd_dvd_left p.1 p.2, Nat.gcd_dvd_right p.1 p.2, h1.1, hd2⟩, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
          exact le_add_of_nonneg_left (by split <;> positivity)
      · exact mul_nonneg (Nat.cast_nonneg l) (sum_nonneg fun g _ =>
          add_nonneg (by split <;> positivity) (by split <;> positivity))
    · rw [ite_eq_right hp, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg l) (sum_nonneg fun g _ =>
        add_nonneg (by split <;> positivity) (by split <;> positivity))
  have hs_abs : Summable (fun p => ‖if p ∉ box then sqfPairTerm h l b p else 0‖) :=
    hsum_term.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by split <;> simp)
  refine ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_abs).trans
    (hs_abs.tsum_le_tsum htail_pt hrhs_sum)).trans ?_
  rw [tsum_mul_left, tsum_finset_sum' _ _ (fun g hg => (gcd_pair_piece hg D 0).1.add (gcd_pair_piece hg 0 D).1)]
  calc (l : ℝ) * _ ≤ (l : ℝ) * ∑ g ∈ h.divisors, (16 / (D : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun g hg => ?_) (Nat.cast_nonneg l)
          rw [(gcd_pair_piece hg D 0).1.tsum_add (gcd_pair_piece hg 0 D).1]
          have hb1 := (gcd_pair_piece hg D 0).2; have hb2 := (gcd_pair_piece hg 0 D).2
          simp only [Nat.zero_div, ↓reduceIte] at hb1 hb2; rw [mul_comm (2 : ℝ)] at hb2
          have hd := div_g_tail_bound hg hD
          have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hg
          have hdg : 16 / ((D : ℝ) * (g : ℝ)) ≤ 16 / (D : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          have h88 : 8 / ((D : ℝ) * (g : ℝ)) + 8 / ((D : ℝ) * (g : ℝ)) = 16 / ((D : ℝ) * (g : ℝ)) := by ring
          linarith
       _ = (l : ℝ) * ((h.divisors.card : ℝ) * (16 / (D : ℝ))) := by simp
       _ ≤ (l : ℝ) * ((h : ℝ) * (16 / (D : ℝ))) := by
          gcongr
          have hsub : h.divisors ⊆ Icc 1 h := fun g hg =>
            mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)⟩
          exact_mod_cast (card_le_card hsub).trans (by simp)
       _ = 16 * (l : ℝ) * (h : ℝ) / (D : ℝ) := by ring

end
end AllScalesEPSElliott
