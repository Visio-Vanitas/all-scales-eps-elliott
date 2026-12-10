import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Real Finset

private theorem count_positive_sites {L : ℝ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ (p : ℝ) ≤ exp L) : (P.card : ℝ) ≤ exp L := by
  have hsub : P ⊆ Icc 1 ⌊exp L⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1, Nat.le_floor (hP p hp).2⟩
  have H := card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_one_sub_one] at H
  exact (Nat.cast_le.mpr H).trans (Nat.floor_le (exp_pos _).le)

private theorem tuple_value {J : ℕ} {L : ℝ} (a : Fin J → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ exp L) : ∏ i, a i ≤ exp (J*L) := by
  rw [exp_nat_mul]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ (ha i).1) (fun i _ ↦ (ha i).2)).trans_eq (by simp)

/-- The external copy indices in q:trace cost exp(O(Jk)), even for supplies
where some tuples exceed every active bin. No inactive copy is removed.
This replaces the geometric-band estimate |D| ≤ exp(2L) in (5.4). -/
theorem trace_external_dimension {J : ℕ} {L : ℝ} (hJ : 1 ≤ J) (hL : 2 ≤ L)
    (P : Fin J → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, 0 < p ∧ (p : ℝ) ≤ exp L) :
    (Fintype.card ((i : Fin J) → P i) : ℝ)^2 * ⌈exp (103*L)⌉₊ ≤
      exp (212*(J : ℝ)*(⌊L⌋₊ : ℕ)) := by
  let D : ℝ := Fintype.card ((i : Fin J) → P i)
  have hD : D ≤ exp (J*L) := by
    dsimp [D]
    rw [Fintype.card_pi]
    push_cast
    simpa using tuple_value (fun i ↦ ((P i).card : ℝ))
      (fun i ↦ ⟨by positivity, count_positive_sites _ (hP i)⟩)
  have hE : 2 ≤ exp L := (by linarith only [Real.add_one_le_exp L, hL])
  have hM : (⌈exp (103*L)⌉₊ : ℕ) ≤ exp (104*L) := by
    have he : 1 ≤ exp (103*L) := one_le_exp (by linarith)
    have hh := mul_le_mul_of_nonneg_left hE (exp_pos (103*L)).le
    rw [← exp_add, show 103*L+L=104*L by ring] at hh
    linarith only [hh, he, Nat.ceil_lt_add_one (exp_pos (103*L)).le]
  have hk : L/2 ≤ (⌊L⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one L, hL]
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  calc
    _ ≤ (exp (J*L))^2 * exp (104*L) := by gcongr
    _ = exp (2*((J:ℝ)*L)+104*L) := by rw [← exp_nat_mul, ← exp_add]; norm_num
    _ ≤ _ := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg J),
        mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ L)]

/-- Size of a rank-witness row when the prime in one column is resampled.
The remaining J columns contribute at most exp(JL), and the recorded
padding and shift vector are unchanged between the two assignments. -/
theorem trace_rank_displacement {J n : ℕ} {L h : ℝ} (hh : 0 ≤ h) (q : Fin n → ℝ)
    (c : Fin n → Fin J → ℝ) (x x' sign : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ exp (100*L+1))
    (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ exp L)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ exp L) (hx' : ∀ i, 0 ≤ x' i ∧ x' i ≤ exp L)
    (hsign : ∀ i, |sign i| ≤ 1) :
    |∑ i, sign i * h * q i * (∏ j, c i j) * (x i-x' i)| ≤
      n*h*exp (((J : ℝ)+101)*L+1) := by
  calc
    _ ≤ ∑ i, |sign i * h * q i * (∏ j, c i j) * (x i-x' i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 1*h*exp (100*L+1)*exp (J*L)*exp L := by
      apply sum_le_sum
      intro i _
      have H : |x i-x' i| ≤ exp L := abs_le.mpr
        ⟨by linarith only [(hx' i).2,(hx i).1], by linarith only [(hx i).2,(hx' i).1]⟩
      simp only [abs_mul, abs_of_nonneg hh, abs_of_nonneg (hq i).1,
        abs_of_nonneg (prod_nonneg (fun j _ ↦ (hc i j).1))]
      have hprod : 0 ≤ ∏ j, c i j := prod_nonneg fun j _ ↦ (hc i j).1
      have hq0 := (hq i).1
      gcongr <;> first | exact hsign i | exact (hq i).2 | exact tuple_value _ (hc i)
    _ = _ := by
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
      rw [mul_assoc h, ← exp_add, mul_assoc h, ← exp_add]
      rw [show 100*L+1+(J : ℝ)*L+L = ((J:ℝ)+101)*L+1 by ring]
      ring

/-- In the rank estimate d is the number of possible distinct prime
divisors of a nonzero integer of size at most M. Its log cost remains
O(log L) for J ≤ log L, although the original O(L) size for d can grow. -/
theorem trace_rank_log_budget {J n : ℕ} {L h M : ℝ} (hL : 128 ≤ L)
    (hJ : (J : ℝ) ≤ log L) (hn : (n : ℝ) ≤ 2*L) (hh : 0 ≤ h) (hhs : h ≤ exp L)
    (hM : 2 ≤ M) (hmax : M ≤ n*h*exp (((J : ℝ)+101)*L+1)) :
    log (⌊log M / log 2⌋₊ : ℕ) ≤ 3*log L := by
  have hL0 : 0 < L := by linarith
  have he : 2 ≤ exp L := by linarith [add_one_le_exp L]
  have hn' : (n : ℝ) ≤ exp (2*L) := by
    have HL : L ≤ exp L := by linarith [add_one_le_exp L]
    rw [show 2*L=L+L by ring, exp_add]
    exact hn.trans (mul_le_mul he HL hL0.le (exp_pos _).le)
  have hlarge : M ≤ exp (((J:ℝ)+105)*L) := by
    apply hmax.trans
    calc
      _ ≤ exp (2*L) * exp L * exp (((J : ℝ)+101)*L+1) := by gcongr
      _ ≤ _ := by rw [← exp_add, ← exp_add]; apply exp_le_exp.mpr; linarith
  have hlog2 : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : 0 < log 2 := by linarith
  have hd : (⌊log M/log 2⌋₊ : ℝ) ≤ L^3 := by
    apply (Nat.floor_le (div_nonneg (log_nonneg (by linarith)) h2.le)).trans
    rw [div_le_iff₀ h2]
    have hlog := (Real.log_le_iff_le_exp (by linarith : 0 < M)).mpr hlarge
    have hj' : (J : ℝ) ≤ L := hJ.trans (log_le_self hL0.le)
    nlinarith only [hlog, mul_le_mul_of_nonneg_right hj' hL0.le,
      mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL), mul_le_mul_of_nonneg_left hlog2 (pow_nonneg hL0.le 3),
      mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hfloor : 1 ≤ ⌊log M / log 2⌋₊ := by
    apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ h2, one_mul]
    exact log_le_log (by norm_num) hM
  have hdr := log_le_log (by exact_mod_cast (show 0 < ⌊log M/log 2⌋₊ by omega)) hd
  simpa only [log_pow, Nat.cast_ofNat] using hdr

/-- Finite-law CRT budget for at most t active prime coordinates and a
coprime modulus l ≤ exp L. The left side is the interval discrepancy
upper bound (product of the moduli divided by the interval length). -/
theorem trace_crt_interval_budget {L A N : ℝ} {t l : ℕ} (P : Finset ℕ)
    (hL : 0 ≤ L) (ht : 1 ≤ t) (hP : ∀ p ∈ P, (p : ℝ) ≤ exp L) (hcard : P.card ≤ t)
    (hl : (l : ℝ) ≤ exp L) (hN : exp (L^A/2) ≤ N) :
    (l : ℝ)*(∏ p ∈ P, (p : ℝ))/N ≤ exp (2*(t:ℝ)*L - L^A/2) := by
  have hn : 0 < N := (exp_pos _).trans_le hN
  have hp : (∏ p ∈ P, (p : ℝ)) ≤ exp (t*L) := by
    calc
      _ ≤ ∏ _p ∈ P, exp L := Finset.prod_le_prod₀ (by intros; positivity) hP
      _ = exp (P.card*L) := by simp [exp_nat_mul]
      _ ≤ _ := by gcongr
  rw [exp_sub, div_le_div_iff₀ hn (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hl hp (prod_nonneg (by intros; positivity)) (exp_pos _).le)
    (exp_pos _).le).trans
  apply mul_le_mul _ hN (exp_pos _).le (exp_pos _).le
  rw [← exp_add]; apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ)≤t by exact_mod_cast ht) hL]

/-- The error of decoding B bits per CRT coordinate is bounded independently
of the modulus. This is the prefactor in §3's dyadic coding union bound. -/
theorem trace_decoding_budget {l : ℕ} {L : ℝ} (hL : 2 ≤ L) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ (p : ℝ) ≤ exp L) (hl : (l : ℝ) ≤ exp L) :
    2*((l : ℝ)+∑ p ∈ P, (p : ℝ)) ≤ exp (3*L) := by
  have h4 : 4 ≤ exp L := by
    calc (4 : ℝ) ≤ (exp 1)^2 := by nlinarith [exp_one_gt_two]
         _ = exp 2 := by rw [← exp_nat_mul]; norm_num
         _ ≤ exp L := exp_le_exp.mpr hL
  have hsum : (∑ p ∈ P, (p : ℝ)) ≤ (exp L)^2 := by
    calc
      _ ≤ ∑ _p ∈ P, exp L := sum_le_sum fun p hp ↦ (hP p hp).2
      _ = (P.card : ℝ)*exp L := by simp
      _ ≤ _ := by rw [sq]; gcongr; exact count_positive_sites P hP
  rw [show 3*L = (3 : ℕ)*L by norm_num, exp_nat_mul]
  nlinarith only [hsum, hl, mul_nonneg (sq_nonneg (exp L)) (sub_nonneg.mpr h4),
    mul_nonneg (exp_pos L).le (sub_nonneg.mpr h4)]

end AllScalesEPSElliott
