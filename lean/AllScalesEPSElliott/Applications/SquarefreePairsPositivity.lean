import AllScalesEPSElliott.Applications.SquarefreePairs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Uniform explicit positivity `1 / 100 ≤ sqfPairDensity h 1 0` for every shift `h ≥ 1`,
proved unconditionally via the elementary prime-square union bound on `[X, 2X]`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

private theorem prime_sq_sum_le (M : ℕ) :
    (∑ p ∈ Nat.primesLE M, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 493 / 1000 := by
  have hsplit : Nat.primesLE M ⊆ {2, 3, 5, 7} ∪ (Icc 4 (M + 4)).image (fun m : ℕ => 2 * m + 1) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    have hpM := Nat.le_of_mem_primesLE hp
    by_cases hle : p ≤ 7
    · have hp2 : 2 ≤ p := hpr.two_le
      interval_cases p
      · simp
      · simp
      · exfalso; exact absurd hpr (by decide)
      · simp
      · exfalso; exact absurd hpr (by decide)
      · simp
    · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
      refine mem_union_right _ (mem_image.mpr ⟨(p - 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      omega
  have hsum1 : (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2) =
      1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by norm_num
  have htel (k : ℕ) : (∑ m ∈ Icc 4 (k + 4), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / 14 - 1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 4 ≤ k + 4 + 1)]
      have h1 : (1 : ℝ) / (((2 * (k + 4 + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * (k + 4 + 1) + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; nlinarith
      linarith
  have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1) ↑(Icc 4 (M + 4)) := fun a _ b _ h => by
    dsimp only at h; omega
  have hsum_img : (∑ p ∈ (Icc 4 (M + 4)).image (fun m : ℕ => 2 * m + 1), (1 : ℝ) / (p : ℝ) ^ 2) =
      ∑ m ∈ Icc 4 (M + 4), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_image hinj
  calc (∑ p ∈ Nat.primesLE M, (1 : ℝ) / (p : ℝ) ^ 2)
      ≤ ∑ p ∈ {2, 3, 5, 7} ∪ (Icc 4 (M + 4)).image (fun m : ℕ => 2 * m + 1), (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2) +
          ∑ p ∈ (Icc 4 (M + 4)).image (fun m : ℕ => 2 * m + 1), (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
    _ = (1 / 4 + 1 / 9 + 1 / 25 + 1 / 49) +
          ∑ m ∈ Icc 4 (M + 4), (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hsum1, hsum_img]
    _ ≤ (1 / 4 + 1 / 9 + 1 / 25 + 1 / 49) + 1 / 14 := by
          have h1 := htel M
          have h2 : (0 : ℝ) ≤ 1 / (2 * ((2 * (M + 4) + 1 : ℕ) : ℝ)) := by positivity
          linarith
    _ ≤ 493 / 1000 := by norm_num

/-- Uniform explicit positivity `1 / 100 ≤ sqfPairDensity h 1 0` for EVERY shift `h ≥ 1`. -/
theorem sqfPairDensity_pos_unrestricted {h : ℕ} (hh : 1 ≤ h) :
    (1 : ℝ) / 100 ≤ sqfPairDensity h 1 0 := by
  have hprime_sq_sum := prime_sq_sum_le
  have hlower (X : ℝ) (hX : 3 ≤ X) :
      (1 : ℝ) / 100 - 6 * sqrt (2 * X + h) / X - 3 / X ≤
        (1 / X) * (∑ n ∈ (Icc ⌈X⌉₊ ⌊X + X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ 0 [ZMOD (1 : ℤ)]),
          ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) := by
    let I := Icc ⌈X⌉₊ ⌊X + X⌋₊
    let M : ℕ := ⌊sqrt (2 * X + h)⌋₊
    have hI_eq : (I.filter fun n : ℕ => (n : ℤ) ≡ 0 [ZMOD (1 : ℤ)]) = I := by
      ext n; simp [Int.modEq_one]
    rw [hI_eq]
    have hpt (n : ℕ) (hn : n ∈ I) :
        1 - ∑ p ∈ Nat.primesLE M, ((if p ^ 2 ∣ n then (1 : ℝ) else 0) + (if p ^ 2 ∣ n + h then 1 else 0)) ≤
          (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2 := by
      have hn0 : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.mpr (by linarith)) (mem_Icc.mp hn).1
      have hnh0 : 0 < n + h := by omega
      have hle_M (m : ℕ) (hm0 : 0 < m) (hm_le : m ≤ ⌊X + X⌋₊ + h) (hnot : ¬Squarefree m) :
          ∃ p ∈ Nat.primesLE M, p ^ 2 ∣ m := by
        rw [Nat.squarefree_iff_prime_squarefree] at hnot; push Not at hnot
        obtain ⟨p, hp, hpp⟩ := hnot
        have hpsq : p ^ 2 ∣ m := by simpa [sq] using hpp
        have hple : (p : ℝ) ≤ sqrt (2 * X + h) := by
          have h1 : (p ^ 2 : ℕ) ≤ m := Nat.le_of_dvd hm0 hpsq
          have hfl : (⌊X + X⌋₊ : ℝ) ≤ 2 * X := (Nat.floor_le (by linarith)).trans (by linarith)
          have h2 : (p : ℝ) ^ 2 ≤ 2 * X + h := by
            have : ((p ^ 2 : ℕ) : ℝ) ≤ (⌊X + X⌋₊ : ℝ) + h := by exact_mod_cast (h1.trans hm_le)
            push_cast at this; linarith
          exact (le_sqrt (Nat.cast_nonneg p) (by positivity)).mpr h2
        exact ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_floor hple, hp⟩, hpsq⟩
      by_cases hsf1 : Squarefree n
      · by_cases hsf2 : Squarefree (n + h)
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf1,
              ArithmeticFunction.moebius_apply_of_squarefree hsf2]
          simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
          have hsq1 (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq1, hsq1, one_mul]
          have hnn : 0 ≤ ∑ p ∈ Nat.primesLE M,
              ((if p ^ 2 ∣ n then (1 : ℝ) else 0) + (if p ^ 2 ∣ n + h then 1 else 0)) :=
            sum_nonneg fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)
          linarith
        · obtain ⟨p, hp, hpsq⟩ := hle_M (n + h) hnh0 (by have := (mem_Icc.mp hn).2; omega) hsf2
          have h1 : (1 : ℝ) ≤ ∑ q ∈ Nat.primesLE M,
              ((if q ^ 2 ∣ n then (1 : ℝ) else 0) + (if q ^ 2 ∣ n + h then 1 else 0)) := by
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)) hp)
            rw [ite_eq_left hpsq]
            have h0 : (0 : ℝ) ≤ if p ^ 2 ∣ n then 1 else 0 := by split <;> positivity
            linarith
          have hnn : 0 ≤ (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2 := by positivity
          linarith
      · obtain ⟨p, hp, hpsq⟩ := hle_M n hn0 (by have := (mem_Icc.mp hn).2; omega) hsf1
        have h1 : (1 : ℝ) ≤ ∑ q ∈ Nat.primesLE M,
            ((if q ^ 2 ∣ n then (1 : ℝ) else 0) + (if q ^ 2 ∣ n + h then 1 else 0)) := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)) hp)
          rw [ite_eq_left hpsq]
          have h0 : (0 : ℝ) ≤ if p ^ 2 ∣ n + h then 1 else 0 := by split <;> positivity
          linarith
        have hnn : 0 ≤ (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2 := by positivity
        linarith
    have hsum_pt := sum_le_sum hpt
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm] at hsum_pt
    have hIcard : X - 3 ≤ (I.card : ℝ) := by
      have hcnt := (abs_le.mp (card_closedInterval_modEq_error (by linarith : 1 ≤ X) (by linarith : 0 ≤ X) le_rfl 0)).1
      change -3 ≤ ((I.filter fun n : ℕ => (n : ℤ) ≡ 0 [ZMOD (1 : ℤ)]).card : ℝ) - X / (1 : ℕ) at hcnt
      rw [hI_eq, Nat.cast_one, div_one] at hcnt; linarith
    have hp_cnt (p : ℕ) (hp : p ∈ Nat.primesLE M) :
        (∑ n ∈ I, ((if p ^ 2 ∣ n then (1 : ℝ) else 0) + (if p ^ 2 ∣ n + h then 1 else 0))) ≤
          2 * X / (p : ℝ) ^ 2 + 6 := by
      have hp0 : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
      rw [sum_add_distrib]
      have hc1 : (∑ n ∈ I, if p ^ 2 ∣ n then (1 : ℝ) else 0) ≤ X / (p : ℝ) ^ 2 + 3 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have heq : I.filter (fun n : ℕ => p ^ 2 ∣ n) =
            I.filter (fun n : ℕ => (n : ℤ) ≡ 0 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) := by
          ext n; simp only [mem_filter, and_congr_right_iff]; intro _
          rw [Int.modEq_zero_iff_dvd]; exact_mod_cast Iff.rfl
        rw [heq]
        have hcard := (abs_le.mp (card_closedInterval_modEq_error (by linarith : 1 ≤ X) (by linarith : 0 ≤ X)
          (pow_pos hp0 2) 0)).2
        rw [show ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 by push_cast; rfl] at hcard
        linarith
      have hc2 : (∑ n ∈ I, if p ^ 2 ∣ n + h then (1 : ℝ) else 0) ≤ X / (p : ℝ) ^ 2 + 3 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have heq : I.filter (fun n : ℕ => p ^ 2 ∣ n + h) =
            I.filter (fun n : ℕ => (n : ℤ) ≡ -(h : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)]) := by
          ext n; simp only [mem_filter, and_congr_right_iff]; intro _
          rw [Int.modEq_iff_dvd, show -(h : ℤ) - (n : ℤ) = -((n + h : ℕ) : ℤ) by push_cast; ring,
              dvd_neg, Int.natCast_dvd_natCast]
        rw [heq]
        have hcard := (abs_le.mp (card_closedInterval_modEq_error (by linarith : 1 ≤ X) (by linarith : 0 ≤ X)
          (pow_pos hp0 2) (-(h : ℤ)))).2
        rw [show ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 by push_cast; rfl] at hcard
        linarith
      have h2x : 2 * X / (p : ℝ) ^ 2 = X / (p : ℝ) ^ 2 + X / (p : ℝ) ^ 2 := by ring
      linarith
    have hbad : (∑ p ∈ Nat.primesLE M, ∑ n ∈ I,
        ((if p ^ 2 ∣ n then (1 : ℝ) else 0) + (if p ^ 2 ∣ n + h then 1 else 0))) ≤
        2 * X * (493 / 1000) + 6 * sqrt (2 * X + h) := by
      calc _ ≤ ∑ p ∈ Nat.primesLE M, (2 * X / (p : ℝ) ^ 2 + 6) := sum_le_sum hp_cnt
           _ = 2 * X * (∑ p ∈ Nat.primesLE M, (1 : ℝ) / (p : ℝ) ^ 2) + 6 * ((Nat.primesLE M).card : ℝ) := by
              rw [sum_add_distrib, mul_sum]; simp [div_eq_mul_inv, mul_comm]
           _ ≤ 2 * X * (493 / 1000) + 6 * sqrt (2 * X + h) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left (hprime_sq_sum M) (by linarith)
              · have hMcard : ((Nat.primesLE M).card : ℝ) ≤ (M : ℝ) := by
                  exact_mod_cast (card_le_card (show Nat.primesLE M ⊆ Icc 1 M by
                    intro p hp; exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩)).trans
                    (by simp)
                exact mul_le_mul_of_nonneg_left (hMcard.trans (Nat.floor_le (sqrt_nonneg _))) (by norm_num)
    have hXpos : 0 < X := by linarith
    have hdiv : (1 : ℝ) / 100 - 6 * sqrt (2 * X + h) / X - 3 / X ≤
        (1 / X) * (∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hXpos]; field_simp [hXpos.ne']
      linarith [hsum_pt, hIcard, hbad]
    exact hdiv
  by_contra hlt
  push Not at hlt
  set ε : ℝ := 1 / 100 - sqfPairDensity h 1 0 with hε_def
  have hε : 0 < ε := by linarith [hlt, hε_def]
  let D : ℕ := ⌈104 * (h : ℝ) / ε⌉₊ + 1
  have hD : 1 ≤ D := by omega
  have hDr : 104 * (h : ℝ) / ε < (D : ℝ) := by
    have : 104 * (h : ℝ) / ε ≤ ⌈104 * (h : ℝ) / ε⌉₊ := Nat.le_ceil _
    push_cast [D]; linarith
  have hD_err : 26 * (1 : ℝ) * (h : ℝ) / (D : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)]
    have h1 := (div_lt_iff₀ hε).mp hDr; linarith
  let X : ℝ := max 3 (max (100 * (h : ℝ)) (max (1000 * (D : ℝ) ^ 2 / ε) ((1000 * (D : ℝ) / ε) ^ 2)))
  have hX3 : 3 ≤ X := le_max_left _ _
  have hXh : 100 * (h : ℝ) ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hXD : 1000 * (D : ℝ) ^ 2 / ε ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hXsq : (1000 * (D : ℝ) / ε) ^ 2 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hXpos : 0 < X := by linarith
  have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsq_le : sqrt (2 * X + h) ≤ 2 * sqrt X := by
    have h4 : 2 * sqrt X = sqrt (4 * X) := by
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    rw [h4]; exact sqrt_le_sqrt (by linarith)
  have hroot_le : sqrt X / X ≤ ε / (1000 * (D : ℝ)) := by
    have hsq1 : 1000 * (D : ℝ) / ε ≤ sqrt X := by
      have := sqrt_le_sqrt hXsq; rwa [sqrt_sq (by positivity)] at this
    rw [div_le_div_iff₀ hXpos (by positivity)]
    have h1 := (div_le_iff₀ hε).mp hsq1
    have h2 : (sqrt X) ^ 2 = X := sq_sqrt hXpos.le
    nlinarith [sqrt_nonneg X]
  have hasy := (abs_le.mp (squarefree_pair_closedInterval_asymptotic (by linarith : 1 ≤ X) hXpos hh le_rfl hD 0)).2
  simp only [Nat.cast_one, one_mul, show X + X + (h : ℝ) = 2 * X + h by ring] at hasy
  have hlo := hlower X hX3
  have h1X : (D : ℝ) ^ 2 / X ≤ ε / 1000 := by
    rw [div_le_div_iff₀ hXpos (by norm_num)]; have := (div_le_iff₀ hε).mp hXD; linarith
  have h1X' : 1 / X ≤ ε / 1000 := by
    have : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hD1r
    exact (div_le_div_of_nonneg_right this hXpos.le).trans h1X
  have hrt1 : sqrt (2 * X + h) / X ≤ 2 * ε / (1000 * (D : ℝ)) := by
    calc sqrt (2 * X + h) / X ≤ (2 * sqrt X) / X := div_le_div_of_nonneg_right hsq_le hXpos.le
         _ = 2 * (sqrt X / X) := by ring
         _ ≤ 2 * (ε / (1000 * (D : ℝ))) := mul_le_mul_of_nonneg_left hroot_le (by norm_num)
         _ = 2 * ε / (1000 * (D : ℝ)) := by ring
  have hrtD : (D : ℝ) * sqrt (2 * X + h) / X ≤ 2 * ε / 1000 := by
    calc (D : ℝ) * sqrt (2 * X + h) / X = (D : ℝ) * (sqrt (2 * X + h) / X) := by ring
         _ ≤ (D : ℝ) * (2 * ε / (1000 * (D : ℝ))) := mul_le_mul_of_nonneg_left hrt1 (by positivity)
         _ = 2 * ε / 1000 := by field_simp [show (D : ℝ) ≠ 0 by positivity]
  have hrt0 : sqrt (2 * X + h) / X ≤ 2 * ε / 1000 := by
    calc sqrt (2 * X + h) / X ≤ 1 * (sqrt (2 * X + h) / X) := by ring_nf; exact le_rfl
         _ ≤ (D : ℝ) * (sqrt (2 * X + h) / X) := mul_le_mul_of_nonneg_right hD1r (by positivity)
         _ = (D : ℝ) * sqrt (2 * X + h) / X := by ring
         _ ≤ 2 * ε / 1000 := hrtD
  have hcomb : (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (2 * X + h) + 1) / X ≤ ε / 4 := by
    have : (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (2 * X + h) + 1) / X =
        3 * ((D : ℝ) ^ 2 / X) + 3 * ((D : ℝ) * sqrt (2 * X + h) / X) +
        3 * (sqrt (2 * X + h) / X) + 1 / X := by ring
    rw [this]; linarith
  have h6 : 6 * sqrt (2 * X + h) / X = 6 * (sqrt (2 * X + h) / X) := by ring
  have h3 : 3 / X = 3 * (1 / X) := by ring
  linarith [hasy, hlo, hD_err, hcomb, hrt0, h1X', hε_def, hε, h6, h3]

end
end AllScalesEPSElliott
