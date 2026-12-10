import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset

private def hit (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem hit_nonneg (p m : ℕ) : 0 ≤ hit p m := by unfold hit; split <;> norm_num

/-- An interval of length Y contains at most Y/p + 1 multiples of p, independently of its start. -/
private theorem shifted_hits (Y p z : ℕ) :
    (∑ i ∈ range Y, hit p (i + 1 + z)) ≤ (Y : ℝ) / p + 1 := by
  let h (j : ℕ) : ℕ := if p ∣ j + 1 then 1 else 0
  have hsum (b : ℕ) : ∑ i ∈ range b, h i = b / p := by
    simpa only [h, ← Finset.card_filter] using Nat.card_multiples b p
  have hshift := Finset.sum_range_add h z Y
  rw [hsum, hsum] at hshift
  have hnat : ∑ i ∈ range Y, h (z + i) ≤ Y / p + 1 := by
    have := Nat.add_div_le_div_add_div_add_one z Y p
    lia
  have hc : (∑ i ∈ range Y, (h (z + i) : ℝ)) ≤ (Y / p : ℕ) + (1 : ℝ) := by
    exact_mod_cast hnat
  calc
    _ = ∑ i ∈ range Y, (h (z + i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [h, hit, show z + i + 1 = i + 1 + z by lia]
      split <;> simp
    _ ≤ _ := hc.trans (add_le_add_left Nat.cast_div_le _)

private def hits (r m : ℕ) : ℝ := ∑ p ∈ r.primeFactors, hit p m

private theorem hits_nonneg (r m : ℕ) : 0 ≤ hits r m :=
  Finset.sum_nonneg fun p _ => hit_nonneg p m

private theorem one_le_hits {r m : ℕ} (hr : r ≠ 0) (h : ¬r.Coprime m) : 1 ≤ hits r m := by
  obtain ⟨p, hp, hpr, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have := Finset.single_le_sum (f := fun q => hit q m)
    (fun q _ => hit_nonneg q m) (hp.mem_primeFactors hpr hr)
  simpa [hit, hpm, hits] using this

private def factorDefect (f g : ℕ → ℂ) (r m z : ℕ) : ℂ :=
  f (r * m) * g (r * (m + z)) - (f r * g r) * (f m * g (m + z))

private theorem factor_defect_bound (f g : ℕ → ℂ) {r m z : ℕ} (hr : r ≠ 0)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    ‖factorDefect f g r m z‖ ≤ 2 * (hits r m + hits r (m + z)) := by
  have hb (a b : ℕ) : ‖f a * g b‖ ≤ 1 := by
    simpa only [norm_mul, one_mul] using
      mul_le_mul (hf a) (hg b) (norm_nonneg _) zero_le_one
  have ht : ‖factorDefect f g r m z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hu := mul_le_mul (hb r r) (hb m (m + z)) (norm_nonneg _) zero_le_one
    rw [← norm_mul] at hu
    linarith only [hu, hb (r * m) (r * (m + z))]
  by_cases h : r.Coprime m
  · by_cases h' : r.Coprime (m + z)
    · have hz : factorDefect f g r m z = 0 := by
        simp only [factorDefect, hmf _ _ h, hmg _ _ h']
        ring
      rw [hz, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hits_nonneg ..) (hits_nonneg ..))
    · linarith only [ht, one_le_hits hr h', hits_nonneg r m]
  · linarith only [ht, one_le_hits hr h, hits_nonneg r (m + z)]

/-- Difference of the two normalized correlations over m = 1, ..., Y. -/
noncomputable def nonCoprimeDefect (f g : ℕ → ℂ) (r z Y : ℕ) : ℂ :=
  (∑ i ∈ range Y, factorDefect f g r (i + 1) z) / (Y : ℂ)

/-- Absolute error of prime-factor extraction before inserting a bounded test on the prefix. -/
theorem nonCoprimeDefect_absolute (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    (∑ i ∈ range Y, ‖f (r*(i+1))*g (r*(i+1+z)) - (f r*g r)*(f (i+1)*g (i+1+z))‖) / Y ≤
      4 * ∑ p ∈ r.primeFactors, (1 / (p : ℝ) + 1 / (Y : ℝ)) := by
  have hshift (s : ℕ) : (∑ i ∈ range Y, hits r (i + 1 + s)) ≤
      ∑ p ∈ r.primeFactors, ((Y : ℝ) / p + 1) := by
    unfold hits
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ => shifted_hits Y p s
  have hnorm := Finset.sum_le_sum (s := range Y)
    fun i _ => factor_defect_bound f g (m := i+1) (z := z) hr hf hg hmf hmg
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hnorm
  have hzero := hshift 0
  simp only [Nat.add_zero] at hzero
  have hu : (∑ i ∈ range Y, ‖factorDefect f g r (i + 1) z‖) ≤
      4 * ∑ p ∈ r.primeFactors, ((Y : ℝ) / p + 1) := by
    linarith only [hnorm, hzero, hshift z]
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [div_le_iff₀ hy]
  change (∑ i ∈ range Y, ‖factorDefect f g r (i + 1) z‖) ≤ _
  convert hu using 1
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  field_simp

/-- Uniform error of extracting two multiplicative factors. No squarefree hypothesis on r is needed. -/
theorem nonCoprimeDefect_le (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    ‖nonCoprimeDefect f g r z Y‖ ≤
      4 * ∑ p ∈ r.primeFactors, (1 / (p : ℝ) + 1 / (Y : ℝ)) := by
  rw [nonCoprimeDefect,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg Y)).trans
    (nonCoprimeDefect_absolute f g z hr hY hf hg hmf hmg)

/-- An explicit small-prime cutoff and a lower bound on Y control both terms per prime. -/
theorem nonCoprimeDefect_cutoff (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {T : ℝ} (hT : 0 < T) (hTY : T ≤ Y) (hpT : ∀ p ∈ r.primeFactors, T ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 8 * r.primeFactors.card / T := by
  refine (nonCoprimeDefect_le f g z hr hY hf hg hmf hmg).trans ?_
  have hs := Finset.sum_le_sum (s := r.primeFactors) fun p hp =>
    add_le_add (one_div_le_one_div_of_le hT (hpT p hp)) (one_div_le_one_div_of_le hT hTY)
  calc
    _ ≤ 4 * ∑ _p ∈ r.primeFactors, (1 / T + 1 / T) := by gcongr
    _ = _ := by simp; ring

/-- The two prime supplies may have different lower cutoffs. The bound includes both endpoint costs. -/
theorem nonCoprimeDefect_two_supplies (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0)
    (hY : 0 < Y) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    (P Q : Finset ℕ) (hPQ : r.primeFactors ⊆ P ∪ Q)
    {T H : ℝ} (hT : 0 < T) (hH : 0 < H)
    (hp : ∀ p ∈ P, H ≤ p) (hq : ∀ p ∈ Q, T ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 4 *
      ((Q.card : ℝ) / T + P.card / H + (Q.card + P.card : ℝ) / Y) := by
  let F (p : ℕ) := 1 / (p : ℝ) + 1 / (Y : ℝ)
  have hF (p : ℕ) : 0 ≤ F p := by dsimp [F]; positivity
  have supply (s : Finset ℕ) {A : ℝ} (hA : 0 < A) (hs : ∀ p ∈ s, A ≤ p) :
      (∑ p ∈ s, F p) ≤ s.card * (1 / A + 1 / Y) := by
    calc
      _ ≤ ∑ _p ∈ s, (1 / A + 1 / Y) := Finset.sum_le_sum fun p hp =>
        add_le_add (one_div_le_one_div_of_le hA (hs p hp)) (le_refl (1 / (Y : ℝ)))
      _ = _ := by simp [mul_add]
  have hsub : (∑ p ∈ r.primeFactors, F p) ≤ ∑ p ∈ P ∪ Q, F p :=
    Finset.sum_le_sum_of_subset_of_nonneg hPQ fun p _ _ => hF p
  have hs : (∑ p ∈ P ∪ Q, F p) ≤ (∑ p ∈ P, F p) + ∑ p ∈ Q, F p := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hF p)
  refine (nonCoprimeDefect_le f g z hr hY hf hg hmf hmg).trans ?_
  change 4 * (∑ p ∈ r.primeFactors, F p) ≤ _
  calc
    _ ≤ 4 * (P.card * (1 / H + 1 / Y) + Q.card * (1 / T + 1 / Y)) :=
      mul_le_mul_of_nonneg_left (hsub.trans (hs.trans (add_le_add (supply P hH hp)
        (supply Q hT hq)))) (by norm_num)
    _ = _ := by ring

/-- With at most 101 log L primes above L^C and a normalizing interval at least
L^C long, the defect is bounded by an explicit multiple of log L / L^C. -/
theorem nonCoprimeDefect_padding (f g : ℕ → ℂ) {r Y C : ℕ} (z : ℕ) (hr : r ≠ 0)
    (hY : 0 < Y) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {L : ℝ} (hL : 0 < L) (hYcut : L ^ C ≤ Y)
    (hcard : (r.primeFactors.card : ℝ) ≤ 101 * Real.log L)
    (hcut : ∀ p ∈ r.primeFactors, L ^ C ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 808 * Real.log L / L ^ C := by
  refine (nonCoprimeDefect_cutoff f g z hr hY hf hg hmf hmg (pow_pos hL C) hYcut hcut).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [hcard]) (pow_pos hL C).le

private theorem multiplicity_log_bound {L : ℝ} {J : ℕ} (hL : 1 ≤ L)
    (hJ : (J : ℝ) ≤ Real.log L / 4) :
    Real.exp J * (2 : ℝ) ^ J * Real.log L ≤ 2 * L := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ J ≤ Real.exp J := by
    calc
      _ ≤ Real.exp 1 ^ J := pow_le_pow_left₀ (by norm_num) h2 J
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have he : Real.exp J * (2 : ℝ) ^ J ≤ Real.sqrt L := by
    refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.le_log_iff_exp_le (Real.sqrt_pos.mpr hL0),
      Real.log_sqrt hL0.le]
    linarith only [hJ]
  have hl : Real.log L ≤ 2 * Real.sqrt L := by
    linarith only [Real.log_sqrt hL0.le, Real.log_le_self (Real.sqrt_nonneg L)]
  have h := mul_le_mul he hl (Real.log_nonneg hL) (Real.sqrt_nonneg _)
  nlinarith only [h, Real.sq_sqrt hL0.le]

/-- Sum over all bins and all subsets of the J bands. The per-bin/subset majorant can
include the total positive weight S V*. At the minimal cutoff exponent C = 10,
the logarithm and the two multiplicities still leave eight inverse powers of L. -/
theorem nonCoprimeError_aggregate {ι : Type*} (bins : Finset ι) (J C : ℕ)
    (E : ι → Finset (Fin J) → ℝ) {L M K : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hC : 10 ≤ C) (hJ : (J : ℝ) ≤ Real.log L / 4)
    (hb : (bins.card : ℝ) ≤ K * L * Real.exp J)
    (he : ∀ b ∈ bins, ∀ I ∈ (univ : Finset (Fin J)).powerset,
      E b I ≤ M * Real.log L / L ^ C) :
    (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, E b I) ≤
      2 * K * M / L ^ 8 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, E b I) ≤
      bins.card * (2 ^ J * (M * Real.log L / L ^ C)) := by
    calc
      _ ≤ ∑ _b ∈ bins, ∑ _I ∈ (univ : Finset (Fin J)).powerset, M * Real.log L / L ^ C :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum (he b hb)
      _ = _ := by simp
  have hpow := pow_le_pow_right₀ hL hC
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  refine hs.trans ?_
  calc
    _ ≤ (K * L * Real.exp J) * (2 ^ J * (M * Real.log L / L ^ C)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (K * M * L) * (Real.exp J * 2 ^ J * Real.log L) / L ^ C := by ring
    _ ≤ (K * M * L) * (2 * L) / L ^ 10 := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (multiplicity_log_bound hL hJ) (by positivity))
        (pow_pos hL0 _) hpow
    _ = _ := by field_simp

/-- The aggregated estimate for actual weighted correlations. The positive weights in each
bin and subset may have total mass at most M, for example M = S V*. -/
theorem nonCoprimeDefect_weighted_aggregate {ι κ : Type*} (bins : Finset ι) (J C : ℕ)
    (terms : ι → Finset (Fin J) → Finset κ) (wgt : ι → Finset (Fin J) → κ → ℝ)
    (r z Y : κ → ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {L M K : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 10 ≤ C)
    (hJ : (J : ℝ) ≤ Real.log L / 4) (hb : (bins.card : ℝ) ≤ K * L * Real.exp J)
    (hw : ∀ b I k, 0 ≤ wgt b I k) (hmass : ∀ b I, ∑ k ∈ terms b I, wgt b I k ≤ M)
    (hr : ∀ k, r k ≠ 0) (hY : ∀ k, 0 < Y k) (hYcut : ∀ k, L ^ C ≤ Y k)
    (hcard : ∀ k, ((r k).primeFactors.card : ℝ) ≤ 101 * Real.log L)
    (hcut : ∀ k, ∀ p ∈ (r k).primeFactors, L ^ C ≤ p) :
    (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, ∑ k ∈ terms b I,
      wgt b I k * ‖nonCoprimeDefect f g (r k) (z k) (Y k)‖) ≤
        1616 * K * M / L ^ 8 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hnon : 0 ≤ 808 * Real.log L / L ^ C :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (pow_pos hL0 _).le
  have hterms (b : ι) (I : Finset (Fin J)) :
      (∑ k ∈ terms b I, wgt b I k * ‖nonCoprimeDefect f g (r k) (z k) (Y k)‖) ≤
        (808 * M) * Real.log L / L ^ C := by
    calc
      _ ≤ ∑ k ∈ terms b I, wgt b I k * (808 * Real.log L / L ^ C) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (nonCoprimeDefect_padding f g (z k) (hr k) (hY k) hf hg hmf hmg
            hL0 (hYcut k) (hcard k) (hcut k)) (hw b I k)
      _ ≤ M * (808 * Real.log L / L ^ C) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hmass b I) hnon
      _ = _ := by ring
  refine (nonCoprimeError_aggregate bins J C _ hL (M := 808 * M) (by positivity) hK
    hC hJ hb (fun b _ I _ => hterms b I)).trans_eq ?_
  ring

end AllScalesEPSElliott
