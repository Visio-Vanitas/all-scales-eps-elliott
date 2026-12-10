import AllScalesEPSElliott.Applications.SquarefreePairsSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Elementary quantitative asymptotic for simultaneous squarefree pairs `(n, n + h)` in
arithmetic progressions `n ≡ b (mod l)` on closed intervals `[X, X + H]` and prefix
intervals `[1, X]`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- Exact closed-interval count of simultaneous squarefree pairs `(n, n + h)` in `n ≡ b (mod l)`. -/
theorem squarefree_pair_closedInterval_asymptotic {X H : ℝ} (hX : 1 ≤ X) (hH : 0 < H)
    {h l D : ℕ} (hh : 1 ≤ h) (hl : 1 ≤ l) (hD : 1 ≤ D) (b : ℤ) :
    |((l / H) * (∑ n ∈ (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
        ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2))) - sqfPairDensity h l b| ≤
      26 * (l : ℝ) * (h : ℝ) / (D : ℝ) +
        (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + H + h) + 1) / H := by
  let I := (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])
  let N := ⌊X + H⌋₊ + h
  let M : ℕ := ⌊sqrt (X + H + h)⌋₊
  have hceil1 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hmu_sq_le (m : ℕ) : 0 ≤ (μ m : ℝ) ^ 2 ∧ (μ m : ℝ) ^ 2 ≤ 1 := by
    rcases moebius_eq_or m with h' | h' | h' <;> simp [h']
  have hmu_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by rcases moebius_eq_or d with h' | h' | h' <;> simp [h']
  have hN1 (n : ℕ) (hn : n ∈ I) : 0 < n ∧ n ≤ N := by
    have hi := mem_Icc.mp (mem_filter.mp hn).1; omega
  have hN2 (n : ℕ) (hn : n ∈ I) : 0 < n + h ∧ n + h ≤ N := by
    have hi := mem_Icc.mp (mem_filter.mp hn).1; omega
  have hsplit_pt (n : ℕ) (hn : n ∈ I) :
      (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2 -
        (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
      (∑ d₁ ∈ Icc 1 N, if D < d₁ ∧ d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) * (μ (n + h) : ℝ) ^ 2 +
      (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 N, if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) := by
    have h1 := moebius_sq_eq_sum_sq_dvd (hN1 n hn).1 (hN1 n hn).2
    have h2 := moebius_sq_eq_sum_sq_dvd (hN2 n hn).1 (hN2 n hn).2
    have hsp (m : ℕ) (hm : m ≤ N) (hm0 : 0 < m) :
        (∑ d ∈ Icc 1 N, if d ^ 2 ∣ m then (μ d : ℝ) else 0) =
        (∑ d ∈ Icc 1 D, if d ^ 2 ∣ m then (μ d : ℝ) else 0) +
        (∑ d ∈ Icc 1 N, if D < d ∧ d ^ 2 ∣ m then (μ d : ℝ) else 0) := by
      have hcut (d : ℕ) (hd : N < d) : ¬d ^ 2 ∣ m := fun hdvd => by
        have hle : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
        have := hle.trans (Nat.le_of_dvd hm0 hdvd); omega
      rw [← sum_filter_add_sum_filter_not (Icc 1 N) (· ≤ D)]
      congr 1
      · rw [show (Icc 1 N).filter (· ≤ D) = Icc 1 (min N D) by ext d; simp; omega]
        by_cases hND : N ≤ D
        · rw [min_eq_left hND]; apply sum_subset (Icc_subset_Icc_right hND)
          intro d hd hnot; exact ite_eq_right (hcut d (by simp at hd hnot; omega))
        · rw [min_eq_right (le_of_not_ge hND)]
      · rw [sum_filter]; apply sum_congr rfl; intro d _
        by_cases hle : d ≤ D
        · rw [ite_eq_right (not_not.mpr hle), ite_eq_right (fun h => (not_lt_of_ge hle) h.1)]
        · rw [ite_eq_left hle]; by_cases hdvd : d ^ 2 ∣ m <;> simp [lt_of_not_ge hle, hdvd]
    have hpe1 :
        (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
        (∑ d₁ ∈ Icc 1 D, if d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) *
        (∑ d₂ ∈ Icc 1 D, if d₂ ^ 2 ∣ n + h then (μ d₂ : ℝ) else 0) := by
      rw [sum_mul]; apply sum_congr rfl; intro d₁ _; rw [mul_sum]; apply sum_congr rfl; intro d₂ _
      by_cases b' : d₁ ^ 2 ∣ n <;> by_cases c' : d₂ ^ 2 ∣ n + h <;> simp [b', c']
    have hpe2 :
        (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 N, if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
        (∑ d₁ ∈ Icc 1 D, if d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) *
        (∑ d₂ ∈ Icc 1 N, if D < d₂ ∧ d₂ ^ 2 ∣ n + h then (μ d₂ : ℝ) else 0) := by
      rw [sum_mul]; apply sum_congr rfl; intro d₁ _; rw [mul_sum]; apply sum_congr rfl; intro d₂ _
      by_cases a : D < d₂ <;> by_cases b' : d₁ ^ 2 ∣ n <;> by_cases c' : d₂ ^ 2 ∣ n + h <;> simp [a, b', c']
    rw [h1, hsp n (hN1 n hn).2 (hN1 n hn).1, hpe1, hpe2, h2.trans (hsp (n + h) (hN2 n hn).2 (hN2 n hn).1)]; ring
  have hcount_pair (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
      |((I.filter fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h).card : ℝ) -
        (if sqfPairCompat h l b d₁ d₂ then H / (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ) else 0)| ≤ 3 := by
    let L := Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2))
    have hLpos : 1 ≤ L := Nat.lcm_pos hl (Nat.lcm_pos (pow_pos hd₁ 2) (pow_pos hd₂ 2))
    by_cases hc : sqfPairCompat h l b d₁ d₂
    · rw [ite_eq_left hc]
      obtain ⟨r, hrL, hrb, hr1, hr2⟩ := hc
      have hset : I.filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h) =
          (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD (L : ℤ)]) := by
        ext n; simp only [I, mem_filter]
        constructor
        · rintro ⟨⟨hi, hnb⟩, hn1, hn2⟩
          refine ⟨hi, Int.modEq_iff_dvd.mpr ?_⟩
          have hl_dvd : (l : ℤ) ∣ (n : ℤ) - r := Int.modEq_iff_dvd.mp (hnb.trans hrb.symm).symm
          have hd1_dvd : ((d₁ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - r :=
            dvd_sub (Int.natCast_dvd_natCast.mpr hn1) (Int.natCast_dvd_natCast.mpr hr1)
          have hd2_dvd : ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - r := by
            have := dvd_sub (Int.natCast_dvd_natCast.mpr hn2) (Int.natCast_dvd_natCast.mpr hr2)
            simpa [show ((n + h : ℕ) : ℤ) - ((r + h : ℕ) : ℤ) = (n : ℤ) - r by push_cast; ring] using this
          have h12 : ((Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℕ) : ℤ) ∣ (n : ℤ) - r :=
            Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hd1_dvd) (Int.natCast_dvd.mp hd2_dvd))
          have hall : ((L : ℕ) : ℤ) ∣ (n : ℤ) - r :=
            Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hl_dvd) (Int.natCast_dvd.mp h12))
          simpa [dvd_sub_comm] using hall
        · rintro ⟨hi, hnr⟩
          have hL_dvd : ((L : ℕ) : ℤ) ∣ (n : ℤ) - r := by simpa using Int.modEq_iff_dvd.mp hnr.symm
          have hl_dvd : (l : ℤ) ∣ (n : ℤ) - r := (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans hL_dvd
          have hd1_dvd : ((d₁ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - r :=
            (Int.natCast_dvd_natCast.mpr ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))).trans hL_dvd
          have hd2_dvd : ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - r :=
            (Int.natCast_dvd_natCast.mpr ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))).trans hL_dvd
          refine ⟨⟨hi, (Int.modEq_iff_dvd.mpr (by simpa [dvd_sub_comm] using hl_dvd)).trans hrb⟩, ?_, ?_⟩
          · exact Int.natCast_dvd_natCast.mp (by simpa using dvd_add hd1_dvd (Int.natCast_dvd_natCast.mpr hr1))
          · have h2' : ((d₂ ^ 2 : ℕ) : ℤ) ∣ ((n + h : ℕ) : ℤ) := by
              convert dvd_add hd2_dvd (Int.natCast_dvd_natCast.mpr hr2) using 1
              push_cast; ring
            exact Int.natCast_dvd_natCast.mp h2'
      rw [hset]
      exact card_closedInterval_modEq_error (by linarith : 1 ≤ X) hH.le hLpos r
    · rw [ite_eq_right hc, sub_zero]
      have hempty : I.filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h) = ∅ := by
        rw [filter_eq_empty_iff]; intro n hn hdiv; exfalso; apply hc
        refine ⟨n % L, Nat.mod_lt n hLpos, ?_, ?_, ?_⟩
        · have hmod : ((n % L : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (l : ℤ)] :=
            (Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans
              (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.mod_modEq n L)).symm))).symm
          exact hmod.trans (mem_filter.mp hn).2
        · exact (Nat.dvd_mod_iff ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))).mpr hdiv.1
        · have hmod : (n % L + h) ≡ (n + h) [MOD d₂ ^ 2] :=
            ((Nat.mod_modEq n L).of_dvd ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))).add_right h
          exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod (Nat.dvd_iff_mod_eq_zero.mp hdiv.2))
      rw [hempty, card_empty]; norm_num
  have hzero_sq {n shift d : ℕ} (hn : n ∈ I) (hsh : shift ≤ h) (hd : M < d) : ¬d ^ 2 ∣ n + shift := by
    intro hdvd
    have hnle : n + shift ≤ ⌊X + H⌋₊ + h := by have := (mem_Icc.mp (mem_filter.mp hn).1).2; omega
    have hsq : (X + H + h : ℝ) < (d : ℝ) ^ 2 := by
      have hlt : sqrt (X + H + h) < (d : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hd)
      have hsq' := mul_self_lt_mul_self (sqrt_nonneg _) hlt
      rwa [mul_self_sqrt (by positivity), ← sq] at hsq'
    have hle : (d ^ 2 : ℕ) ≤ n + shift := Nat.le_of_dvd (by have := (hN1 n hn).1; omega) hdvd
    have hfl : (⌊X + H⌋₊ : ℝ) ≤ X + H := Nat.floor_le (by linarith)
    have hle1 : ((d ^ 2 : ℕ) : ℝ) ≤ ((n + shift : ℕ) : ℝ) := by exact_mod_cast hle
    have hle2 : ((n + shift : ℕ) : ℝ) ≤ (⌊X + H⌋₊ : ℝ) + h := by exact_mod_cast hnle
    have hle' : ((d ^ 2 : ℕ) : ℝ) ≤ X + H + h := hle1.trans (hle2.trans (by linarith))
    push_cast at hle'; linarith
  have hmain_err : |((l / H) * (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D,
      if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)) -
      ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, sqfPairTerm h l b (d₁, d₂)| ≤ 3 * (l : ℝ) * (D : ℝ) ^ 2 / H := by
    have hswap : (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D,
        if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
        ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D,
          (μ d₁ : ℝ) * (μ d₂ : ℝ) * ((I.filter fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h).card : ℝ) := by
      rw [sum_comm]; apply sum_congr rfl; intro d₁ _
      rw [sum_comm]; apply sum_congr rfl; intro d₂ _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap, mul_sum]; simp_rw [mul_sum]; rw [← sum_sub_distrib]; simp_rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc _ ≤ ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, 3 * (l : ℝ) / H := by
            apply sum_le_sum; intro d₁ hd₁
            refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d₂ hd₂ => ?_)
            have hd1 := (mem_Icc.mp hd₁).1; have hd2 := (mem_Icc.mp hd₂).1
            have hterm_eq : sqfPairTerm h l b (d₁, d₂) = (l / H) * ((μ d₁ : ℝ) * (μ d₂ : ℝ) *
                (if sqfPairCompat h l b d₁ d₂ then H / (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ) else 0)) := by
              unfold sqfPairTerm; by_cases hc : sqfPairCompat h l b d₁ d₂
              · simp only [hd1, hd2, hc, and_self, ↓reduceIte]; field_simp [hH.ne']
              · simp [hc]
            rw [hterm_eq, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l / H)]
            have h12 : |(μ d₁ : ℝ)| * |(μ d₂ : ℝ)| ≤ 1 :=
              (mul_le_mul (hmu_abs d₁) (hmu_abs d₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            calc (l / H) * (|(μ d₁ : ℝ)| * |(μ d₂ : ℝ)| * _) ≤ (l / H) * (1 * 3) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul h12 (hcount_pair d₁ d₂ hd1 hd2) (abs_nonneg _) zero_le_one) (by positivity)
                 _ = 3 * (l : ℝ) / H := by ring
         _ = 3 * (l : ℝ) * (D : ℝ) ^ 2 / H := by simp [sq]; ring
  have hrem1 : |∑ n ∈ I, (∑ d₁ ∈ Icc 1 N, if D < d₁ ∧ d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) * (μ (n + h) : ℝ) ^ 2| ≤
      2 * H / (D : ℝ) + 3 * sqrt (X + H + h) + 1 := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hstep1 : (∑ n ∈ I, |(∑ d₁ ∈ Icc 1 N, if D < d₁ ∧ d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) * (μ (n + h) : ℝ) ^ 2|) ≤
        ∑ d₁ ∈ (Icc 1 N).filter (fun d => D < d ∧ d ≤ M),
          ((I.filter fun n => d₁ ^ 2 ∣ n).card : ℝ) := by
      calc _ ≤ ∑ n ∈ I, ∑ d₁ ∈ Icc 1 N, if D < d₁ ∧ d₁ ^ 2 ∣ n then (1 : ℝ) else 0 := by
              apply sum_le_sum; intro n _
              rw [abs_mul, abs_of_nonneg (hmu_sq_le (n + h)).1]
              refine (mul_le_of_le_one_right (abs_nonneg _) (hmu_sq_le (n + h)).2).trans
                ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun d₁ _ => ?_))
              split_ifs <;> [exact hmu_abs d₁; simp]
           _ = ∑ d₁ ∈ Icc 1 N, ∑ n ∈ I, if D < d₁ ∧ d₁ ^ 2 ∣ n then (1 : ℝ) else 0 := sum_comm
           _ = ∑ d₁ ∈ (Icc 1 N).filter (fun d => D < d ∧ d ≤ M), ((I.filter fun n => d₁ ^ 2 ∣ n).card : ℝ) := by
              rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun d => D < d ∧ d ≤ M)]
              have hz : (∑ d₁ ∈ (Icc 1 N).filter (fun d => ¬(D < d ∧ d ≤ M)),
                  ∑ n ∈ I, if D < d₁ ∧ d₁ ^ 2 ∣ n then (1 : ℝ) else 0) = 0 := by
                apply sum_eq_zero; intro d₁ hd₁; apply sum_eq_zero; intro n hn
                have hnot := (mem_filter.mp hd₁).2
                apply ite_eq_right; rintro ⟨hD1, hdvd⟩
                have hMd : M < d₁ := by omega
                exact hzero_sq hn (Nat.zero_le h) hMd (by simpa using hdvd)
              rw [hz, add_zero]; apply sum_congr rfl; intro d₁ hd₁
              have hD1 := (mem_filter.mp hd₁).2.1
              simp only [hD1, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine hstep1.trans ?_
    have hsub_sum (d : ℕ) (hd1 : D < d) : ((I.filter fun n => d ^ 2 ∣ n).card : ℝ) ≤ H / (d : ℝ) ^ 2 + 3 := by
      have hsub : I.filter (fun n => d ^ 2 ∣ n) ⊆
          (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ 0 [ZMOD ((d ^ 2 : ℕ) : ℤ)]) := by
        intro n hn; obtain ⟨hnI, hdvd⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨(mem_filter.mp hnI).1, Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hdvd)⟩
      have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
      have herr := (abs_le.mp (card_closedInterval_modEq_error (by linarith : 1 ≤ X) hH.le
        (pow_pos (by omega : 0 < d) 2) 0)).2
      push_cast at herr hcard; linarith
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp [one_div]
    calc _ ≤ ∑ d ∈ (Icc 1 N).filter (fun d => D < d ∧ d ≤ M), (H / (d : ℝ) ^ 2 + 3) :=
            sum_le_sum fun d hd => hsub_sum d (mem_filter.mp hd).2.1
         _ = H * (∑ d ∈ (Icc 1 N).filter (fun d => D < d ∧ d ≤ M), (1 : ℝ) / (d : ℝ) ^ 2) +
              3 * (((Icc 1 N).filter (fun d => D < d ∧ d ≤ M)).card : ℝ) := by
            rw [sum_add_distrib, mul_sum]; simp [div_eq_mul_inv, mul_comm]
         _ ≤ H * (2 / (D : ℝ)) + 3 * (M : ℝ) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left _ hH.le
              have hsum_t : Summable (fun n : ℕ => if D < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
                hbase.of_nonneg_of_le (fun n => by split <;> positivity)
                  (fun n => by split <;> [exact le_rfl; positivity])
              have hle := hsum_t.sum_le_tsum ((Icc 1 N).filter (fun d => D < d ∧ d ≤ M)) (fun _ _ => by split <;> positivity)
              have htail := inv_sq_tail_le D; rw [ite_eq_right (by omega : D ≠ 0)] at htail
              refine le_trans ?_ (hle.trans htail)
              exact le_of_eq (sum_congr rfl fun d hd => (ite_eq_left (mem_filter.mp hd).2.1).symm)
            · gcongr; exact_mod_cast (card_le_card (show (Icc 1 N).filter (fun d => D < d ∧ d ≤ M) ⊆ Icc 1 M by
                intro d hd; exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2.2⟩)).trans (by simp)
         _ ≤ 2 * H / (D : ℝ) + 3 * sqrt (X + H + h) + 1 := by
            have hMfl : (M : ℝ) ≤ sqrt (X + H + h) := Nat.floor_le (sqrt_nonneg _)
            have hH2 : H * (2 / (D : ℝ)) = 2 * H / (D : ℝ) := by ring
            linarith
  have hrem2 : |∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 N,
      if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0| ≤
      8 * (h : ℝ) * H / (D : ℝ) + 3 * (D : ℝ) * sqrt (X + H + h) := by
    let T2 := (Icc 1 N).filter (fun d => D < d ∧ d ≤ M)
    have hswap : (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 N,
        if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
        ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ T2, (μ d₁ : ℝ) * (μ d₂ : ℝ) *
          ((I.filter fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h).card : ℝ) := by
      rw [sum_comm]; apply sum_congr rfl; intro d₁ _
      rw [sum_comm, ← sum_filter_add_sum_filter_not (Icc 1 N) (fun d => D < d ∧ d ≤ M)]
      have hz : (∑ d₂ ∈ (Icc 1 N).filter (fun d => ¬(D < d ∧ d ≤ M)),
          ∑ n ∈ I, if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) = 0 := by
        apply sum_eq_zero; intro d₂ hd₂; apply sum_eq_zero; intro n hn
        have hnot := (mem_filter.mp hd₂).2
        apply ite_eq_right; rintro ⟨hD2, _, hdvd2⟩
        exact hzero_sq hn le_rfl (by omega) hdvd2
      rw [hz, add_zero]; apply sum_congr rfl; intro d₂ hd₂
      have hD2 := (mem_filter.mp hd₂).2.1
      simp only [hD2, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hterm_le (d₁ : ℕ) (hd₁ : d₁ ∈ Icc 1 D) (d₂ : ℕ) (hd₂ : d₂ ∈ T2) :
        |(μ d₁ : ℝ) * (μ d₂ : ℝ) * ((I.filter fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h).card : ℝ)| ≤
        H * (if sqfPairCompat h l b d₁ d₂ then (Nat.gcd d₁ d₂ : ℝ) ^ 2 / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) else 0) + 3 := by
      have hd1 := (mem_Icc.mp hd₁).1; have hd2 := (mem_Icc.mp (mem_filter.mp hd₂).1).1
      simp only [abs_mul, Nat.abs_cast]
      have h12 : |(μ d₁ : ℝ)| * |(μ d₂ : ℝ)| ≤ 1 :=
        (mul_le_mul (hmu_abs d₁) (hmu_abs d₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hcnt : ((I.filter fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h).card : ℝ) ≤
          (if sqfPairCompat h l b d₁ d₂ then H / (Nat.lcm l (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℝ) else 0) + 3 := by
        have := (abs_le.mp (hcount_pair d₁ d₂ hd1 hd2)).2; linarith
      refine (mul_le_of_le_one_left (Nat.cast_nonneg _) h12).trans (hcnt.trans ?_)
      gcongr; split_ifs with hc
      · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (inv_lcm_le_gcd_sq hl hd1 hd2) hH.le
      · simp
    calc _ ≤ ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ T2,
            (H * (if sqfPairCompat h l b d₁ d₂ then (Nat.gcd d₁ d₂ : ℝ) ^ 2 / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) else 0) + 3) :=
            sum_le_sum fun d₁ hd₁ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂)
         _ = H * (∑ p ∈ Icc 1 D ×ˢ T2, if sqfPairCompat h l b p.1 p.2 then
              (Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) +
              3 * ((D : ℝ) * (T2.card : ℝ)) := by
            simp_rw [sum_add_distrib, ← mul_sum]
            rw [← Finset.sum_product (s := Icc 1 D) (t := T2) (f := fun p : ℕ × ℕ =>
              if sqfPairCompat h l b p.1 p.2 then (Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0)]
            simp [mul_left_comm, mul_comm]
         _ ≤ H * (8 * (h : ℝ) / (D : ℝ)) + 3 * (D : ℝ) * sqrt (X + H + h) := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_left _ hH.le
              have hs_all : Summable (fun p : ℕ × ℕ => ∑ g ∈ h.divisors,
                  if g ∣ p.1 ∧ g ∣ p.2 ∧ 0 < p.1 ∧ D < p.2 then (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) :=
                summable_sum fun g hg => (gcd_pair_piece hg 0 D).1
              have hpt_le (p : ℕ × ℕ) (hp : p ∈ Icc 1 D ×ˢ T2) :
                  (if sqfPairCompat h l b p.1 p.2 then (Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0) ≤
                  ∑ g ∈ h.divisors, if g ∣ p.1 ∧ g ∣ p.2 ∧ 0 < p.1 ∧ D < p.2 then
                    (g : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) else 0 := by
                split_ifs with hc
                · have hg_mem : Nat.gcd p.1 p.2 ∈ h.divisors :=
                    Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans (sqfPairCompat_gcd_dvd hc), by omega⟩
                  have hp1 : 0 < p.1 := (mem_Icc.mp (mem_product.mp hp).1).1
                  have hp2 : D < p.2 := (mem_filter.mp (mem_product.mp hp).2).2.1
                  refine le_trans ?_ (Finset.single_le_sum (fun g _ => by split <;> positivity) hg_mem)
                  rw [ite_eq_left ⟨Nat.gcd_dvd_left p.1 p.2, Nat.gcd_dvd_right p.1 p.2, hp1, hp2⟩]
                · exact sum_nonneg fun g _ => by split <;> positivity
              refine ((sum_le_sum hpt_le).trans (hs_all.sum_le_tsum (Icc 1 D ×ˢ T2)
                (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity))).trans ?_
              rw [tsum_finset_sum' _ _ fun g hg => (gcd_pair_piece hg 0 D).1]
              calc _ ≤ ∑ g ∈ h.divisors, (8 / (D : ℝ)) := by
                      apply sum_le_sum; intro g hg
                      have hb := (gcd_pair_piece hg 0 D).2
                      simp only [Nat.zero_div, ↓reduceIte] at hb; rw [mul_comm (2 : ℝ)] at hb
                      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hg
                      exact hb.trans ((div_g_tail_bound hg hD).trans
                        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)))
                   _ = (h.divisors.card : ℝ) * (8 / (D : ℝ)) := by simp
                   _ ≤ (h : ℝ) * (8 / (D : ℝ)) := by
                      gcongr
                      have hsub : h.divisors ⊆ Icc 1 h := fun g hg =>
                        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)⟩
                      exact_mod_cast (card_le_card hsub).trans (by simp)
                   _ = 8 * (h : ℝ) / (D : ℝ) := by ring
            · have hT2 : (T2.card : ℝ) ≤ sqrt (X + H + h) := by
                have hcard_le : T2.card ≤ M :=
                  (card_le_card (show T2 ⊆ Icc 1 M by
                    intro d hd; exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2.2⟩)).trans
                    (by simp)
                exact ((Nat.cast_le (α := ℝ)).mpr hcard_le).trans (Nat.floor_le (sqrt_nonneg _))
              rw [mul_assoc]; gcongr
         _ = 8 * (h : ℝ) * H / (D : ℝ) + 3 * (D : ℝ) * sqrt (X + H + h) := by ring
  have hsum_split : (∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2) -
      (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) =
      (∑ n ∈ I, (∑ d₁ ∈ Icc 1 N, if D < d₁ ∧ d₁ ^ 2 ∣ n then (μ d₁ : ℝ) else 0) * (μ (n + h) : ℝ) ^ 2) +
      (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 N, if D < d₂ ∧ d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n hn => hsplit_pt n hn
  have htail_ser := (sqfPairTerm_tail hh hl hD b).2
  have htri : |((l / H) * (∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)) - sqfPairDensity h l b| ≤
      (l / H) * |(∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2) -
        (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)| +
      |((l / H) * (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)) -
        ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, sqfPairTerm h l b (d₁, d₂)| +
      |(∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, sqfPairTerm h l b (d₁, d₂)) - sqfPairDensity h l b| := by
    have hmul_abs : |(l / H) * (∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2) -
        (l / H) * (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)| =
        (l / H) * |(∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2) -
        (∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ l / H by positivity)]
    have h1 := abs_sub_le ((l / H) * ∑ n ∈ I, (μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)
      ((l / H) * ∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)
      (sqfPairDensity h l b)
    have h2 := abs_sub_le ((l / H) * ∑ n ∈ I, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0)
      (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, sqfPairTerm h l b (d₁, d₂)) (sqfPairDensity h l b)
    linarith
  rw [hsum_split, abs_sub_comm (∑ d₁ ∈ Icc 1 D, _)] at htri
  have hrem_tot := (abs_add_le _ _).trans (add_le_add hrem1 hrem2)
  have hmul_rem := mul_le_mul_of_nonneg_left hrem_tot (show 0 ≤ l / H by positivity)
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h2l : 2 * (l : ℝ) / (D : ℝ) ≤ 2 * (l : ℝ) * (h : ℝ) / (D : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D); nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hcancel : (l / H) * (2 * H / (D : ℝ) + 3 * sqrt (X + H + h) + 1 +
      (8 * (h : ℝ) * H / (D : ℝ) + 3 * (D : ℝ) * sqrt (X + H + h))) =
      2 * (l : ℝ) / (D : ℝ) + 8 * (l : ℝ) * (h : ℝ) / (D : ℝ) +
        (l : ℝ) * ((3 * (D : ℝ) + 3) * sqrt (X + H + h) + 1) / H := by
    field_simp [hH.ne']; ring
  linarith [htri, hmul_rem, hcancel, hmain_err, htail_ser, h2l,
    show 2 * (l : ℝ) * (h : ℝ) / (D : ℝ) + 8 * (l : ℝ) * (h : ℝ) / (D : ℝ) + 16 * (l : ℝ) * (h : ℝ) / (D : ℝ) =
      26 * (l : ℝ) * (h : ℝ) / (D : ℝ) by ring,
    show 3 * (l : ℝ) * (D : ℝ) ^ 2 / H + (l : ℝ) * ((3 * (D : ℝ) + 3) * sqrt (X + H + h) + 1) / H =
      (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + H + h) + 1) / H by ring]

/-- Prefix `[1, X]` squarefree-pair asymptotic obtained directly from the closed-interval bound at `X₀ = 1, H₀ = X - 1`. -/
theorem squarefree_pair_prefix_asymptotic {X : ℝ} (hX : 3 ≤ X)
    {h l D : ℕ} (hh : 1 ≤ h) (hl : 1 ≤ l) (hD : 1 ≤ D) (b : ℤ) :
    |((l / X) * (∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
        ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2))) - sqfPairDensity h l b| ≤
      26 * (l : ℝ) * (h : ℝ) / (D : ℝ) +
        2 * (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / X +
        2 * (l : ℝ) / X := by
  have h1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
  have hHpos : 0 < X - 1 := by linarith
  have hXpos : 0 < X := by linarith
  have hcl := squarefree_pair_closedInterval_asymptotic (X := 1) (H := X - 1) le_rfl hHpos hh hl hD b
  rw [h1, show (1 : ℝ) + (X - 1) = X by ring] at hcl
  set S : ℝ := ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]),
      ((μ n : ℝ) ^ 2 * (μ (n + h) : ℝ) ^ 2)
  have hS0 : 0 ≤ S := sum_nonneg fun n _ => by positivity
  have hSle : S ≤ X := by
    calc S ≤ ∑ _n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)]), (1 : ℝ) :=
            sum_le_sum fun n _ => by
              rcases moebius_eq_or n with h1' | h1' | h1' <;>
              rcases moebius_eq_or (n + h) with h2' | h2' | h2' <;> simp [h1', h2']
         _ = (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)])).card : ℝ) := by simp
         _ ≤ ((Icc 1 ⌊X⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
         _ = (⌊X⌋₊ : ℝ) := by simp
         _ ≤ X := Nat.floor_le hXpos.le
  have hdiff : |(l / X) * S - (l / (X - 1)) * S| ≤ 2 * (l : ℝ) / X := by
    have heq : (l / X) * S - (l / (X - 1)) * S = -((l : ℝ) * S / (X * (X - 1))) := by
      field_simp [hXpos.ne', hHpos.ne']; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hX1 : X / 2 ≤ X - 1 := by linarith
    calc (l : ℝ) * S / (X * (X - 1)) ≤ (l : ℝ) * X / (X * (X / 2)) := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hSle (Nat.cast_nonneg l))
              (by positivity) (mul_le_mul_of_nonneg_left hX1 hXpos.le)
         _ = 2 * (l : ℝ) / X := by field_simp [hXpos.ne']
  have h2div : (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / (X - 1) ≤
      2 * (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) / X := by
    rw [div_le_div_iff₀ hHpos hXpos]
    have hnn : 0 ≤ (l : ℝ) * (3 * (D : ℝ) ^ 2 + (3 * (D : ℝ) + 3) * sqrt (X + h) + 1) := by positivity
    nlinarith
  exact (abs_sub_le _ ((l / (X - 1)) * S) _).trans (by linarith)

end
end AllScalesEPSElliott
