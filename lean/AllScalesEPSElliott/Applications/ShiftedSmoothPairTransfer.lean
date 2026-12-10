import AllScalesEPSElliott.Applications.ShiftedSmoothPairSieve
import AllScalesEPSElliott.LowFrequency.SmoothDeletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Dyadic test-function transfer on shifted pairs `(n, n + h)` restricted to any
arithmetic progression `n ≡ b [ZMOD M]`, transferring bounded tests of the entire
signed valuation vector on `shiftedPrimes z M h` to `independentJumpLaw .total`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- Smooth-pair map on `shiftedPrimes z M h`. -/
def shiftedSmoothPair (z M h n : ℕ) : ℕ × ℕ :=
  (smoothPartOn (shiftedPrimes z M h) n, smoothPartOn (shiftedPrimes z M h) (n + h))

/-- Signed valuation vector on `shiftedPrimes z M h`. -/
def shiftedSmoothState (z M h : ℕ) (j : ℕ × ℕ) : shiftedPrimes z M h → ℤ :=
  fun p => pairValuation j.1 j.2 p

theorem admissibleShiftedPair_valuation_injective {z M h : ℕ} {i j : ℕ × ℕ}
    (hi : admissibleShiftedPair z M h i) (hj : admissibleShiftedPair z M h j)
    (heq : shiftedSmoothState z M h i = shiftedSmoothState z M h j) : i = j := by
  have hv (p : ℕ) : i.1.factorization p = j.1.factorization p ∧ i.2.factorization p = j.2.factorization p := by
    by_cases hp : p ∈ shiftedPrimes z M h
    · have h1 := congrFun heq ⟨p, hp⟩
      change (i.2.factorization p : ℤ) - i.1.factorization p =
        (j.2.factorization p : ℤ) - j.1.factorization p at h1
      have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have zero (k : ℕ × ℕ) (hk : admissibleShiftedPair z M h k) :
          k.1.factorization p = 0 ∨ k.2.factorization p = 0 := by
        by_cases hd : p ∣ k.1
        · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd fun hd' =>
            Nat.not_coprime_of_dvd_of_dvd hpr.one_lt hd hd' hk.2.2.1)
        · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
      rcases zero i hi with ha | ha <;> rcases zero j hj with hb | hb <;> omega
    · have hz {a : ℕ} (hs : a.primeFactors ⊆ shiftedPrimes z M h) : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem => hp (hs hmem)
      rw [hz hi.2.2.2.1, hz hj.2.2.2.1, hz hi.2.2.2.2, hz hj.2.2.2.2]
      exact ⟨rfl, rfl⟩
  exact Prod.ext (Nat.eq_of_factorization_eq hi.1 hj.1 fun p => (hv p).1)
    (Nat.eq_of_factorization_eq hi.2.1 hj.2.1 fun p => (hv p).2)

theorem shiftedPairModelMass_sum_le_one {z M h : ℕ} (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, admissibleShiftedPair z M h j) :
    ∑ j ∈ S, shiftedPairModelMass z M h j ≤ 1 := by
  let P := shiftedPrimes z M h
  let μ := independentJumpLaw .total (fun p : P => (p : ℕ))
  let probs (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num)
        (by exact_mod_cast Nat.two_le_of_mem_primesLE (mem_filter.mp p.2).1))
  let _ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  change (∑ j ∈ S, μ.real {shiftedSmoothState z M h j}) ≤ 1
  rw [← Finset.sum_image (g := shiftedSmoothState z M h) (f := fun x => μ.real {x})
    (fun i hi j hj eq => admissibleShiftedPair_valuation_injective (hS i hi) (hS j hj) eq),
    sum_measureReal_singleton]
  exact measureReal_le_one

private theorem shifted_finite_test_transfer {α β γ : Type*} [DecidableEq β] [MeasurableSpace γ]
    [Countable γ] [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ]
    (I : Finset α) (S : Finset β) (g : α → β) (e : β → γ) (hinj : Set.InjOn e S)
    (F : γ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ n ∈ I, F (e (g n))) - (I.card : ℂ) * ∫ x, F x ∂μ‖ ≤
      2 * B * (((I.filter (fun n => g n ∉ S)).card : ℝ) +
        ∑ d ∈ S, |((I.filter (fun n => g n = d)).card : ℝ) - I.card * μ.real {e d}|) := by
  let count (d : β) := ((I.filter (fun n => g n = d)).card : ℝ)
  let A := I.filter (fun n => g n ∈ S); let U := I.filter (fun n => g n ∉ S)
  let N : ℝ := I.card; let T := S.image e
  let D := ∑ d ∈ S, |count d - N * μ.real {e d}|
  have hT : MeasurableSet (T : Set γ) := T.measurableSet
  have hFi : Integrable F μ := .of_bound (measurable_of_countable _).aestronglyMeasurable B (.of_forall hF)
  have hcard : (A.card : ℝ) + U.card = N := by
    dsimp only [A, U, N]; exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun n => g n ∈ S)
  have hsumcount : ∑ d ∈ S, count d = A.card := by
    dsimp only [count, A]; exact_mod_cast sum_card_fiberwise_eq_card_filter I S g
  have hmass : ∑ d ∈ S, μ.real {e d} = μ.real T := by
    rw [← sum_image (f := fun x => μ.real {x}) hinj, sum_measureReal_singleton]
  have hcomp : N * μ.real (T : Set γ)ᶜ ≤ U.card + D := by
    rw [measureReal_compl hT, probReal_univ]
    have HD := abs_sum_le_sum_abs (fun d => count d - N * μ.real {e d}) S
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hsumcount] at HD
    change |_ - _| ≤ D at HD
    linarith only [le_abs_self ((A.card : ℝ) - N * μ.real T), HD, hcard]
  have hret : ∑ n ∈ A, F (e (g n)) = ∑ d ∈ S, (count d : ℂ) * F (e d) := by
    rw [← sum_fiberwise_eq_sum_filter' I S g (fun d => F (e d))]; simp [count]
  have hmodel : (∫ x in (T : Set γ), F x ∂μ) = ∑ d ∈ S, (μ.real {e d} : ℂ) * F (e d) := by
    rw [setIntegral_finset T hFi.integrableOn]
    simpa [Complex.real_smul, smul_eq_mul, T] using sum_image (f := fun x => (μ.real {x} : ℂ) * F x) hinj
  have hdiff : ‖(∑ n ∈ A, F (e (g n))) - (N : ℂ) * ∫ x in (T : Set γ), F x ∂μ‖ ≤ B * D := by
    rw [hret, hmodel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    rw [show B * D = ∑ d ∈ S, |count d - N * μ.real {e d}| * B by dsimp [D]; rw [← Finset.sum_mul, mul_comm]]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_assoc, ← sub_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)
  have htail : ‖∑ n ∈ U, F (e (g n))‖ ≤ B * U.card :=
    (norm_sum_le ..).trans (by simpa [mul_comm] using sum_le_sum (s := U) fun n _ => hF (e (g n)))
  have hmtail : ‖(N : ℂ) * ∫ x in (T : Set γ)ᶜ, F x ∂μ‖ ≤ B * (U.card + D) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have HB := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (T : Set γ)ᶜ) (fun x _ => hF x)
    calc _ ≤ N * (B * μ.real (T : Set γ)ᶜ) := mul_le_mul_of_nonneg_left HB (Nat.cast_nonneg _)
         _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hcomp hB
  have hsplit : (∑ n ∈ I, F (e (g n))) = (∑ n ∈ A, F (e (g n))) + ∑ n ∈ U, F (e (g n)) :=
    (sum_filter_add_sum_filter_not I (fun n => g n ∈ S) _).symm
  rw [hsplit, ← integral_add_compl hT hFi, mul_add]
  change ‖_ + _ - ((N : ℂ) * _ + (N : ℂ) * _)‖ ≤ 2 * B * (U.card + D)
  rw [show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
  exact (norm_add_le ..).trans ((add_le_add hdiff ((norm_sub_le ..).trans (add_le_add htail hmtail))).trans_eq (by ring))

theorem shiftedPairSieve_truncated_l1 (input : FundamentalSieveLemmaInput) :
    ∃ K > (0 : ℝ), ∀ {N z M h : ℕ} {b : ℤ} {v : ℝ}, 16 ≤ v → v ≤ log N / 8 →
      2 ≤ z → (z : ℝ) ≤ N ^ (1 / v ^ 2 : ℝ) → 1 ≤ M → (M : ℝ) ≤ N ^ (1 / 8 : ℝ) → 1 ≤ h →
      ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleShiftedPair z M h j ∧
        (j.1 : ℝ) ≤ N ^ (1 / v : ℝ) ∧ (j.2 : ℝ) ≤ N ^ (1 / v : ℝ)) →
      (∑ j ∈ S, |(shiftedPairDyadicCount N z M h b j : ℝ) - ((N : ℝ) / M) * shiftedPairModelMass z M h j|) ≤
        K * N * exp (-v) := by
  obtain ⟨c, hc, hsieve⟩ := shiftedPairSieve_dyadic input
  refine ⟨3 * c + 1, by positivity, ?_⟩
  intro N z M h b v hv hvN hz hzc hM hMN hh S hS
  have hv0 : 0 < v := by linarith
  have hl : 0 < log N := by linarith
  have hN : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hl
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN
  have hz1 : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hzlog : 0 < log z := Real.log_pos hz1
  let T := (N : ℝ) ^ (1 / v : ℝ)
  have hT0 : 0 ≤ T := rpow_nonneg hN0.le _
  have hTsq : T * T ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    dsimp [T]; rw [← rpow_add hN0]; apply rpow_le_rpow_of_exponent_le hN.le
    have : 1 / v ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hv; linarith
  have hScard : (S.card : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hs' : S ⊆ (Icc 1 ⌊T⌋₊) ×ˢ (Icc 1 ⌊T⌋₊) := by
      intro j hj
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hS j hj).1.1, Nat.le_floor (hS j hj).2.1⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hS j hj).1.2.1, Nat.le_floor (hS j hj).2.2⟩⟩
    have hn : S.card ≤ ⌊T⌋₊ * ⌊T⌋₊ := by simpa [Nat.card_Icc] using card_le_card hs'
    exact (show (S.card : ℝ) ≤ (⌊T⌋₊ : ℝ) * ⌊T⌋₊ by exact_mod_cast hn).trans
      ((mul_le_mul (Nat.floor_le hT0) (Nat.floor_le hT0) (Nat.cast_nonneg _) hT0).trans hTsq)
  have hMde (j : ℕ × ℕ) (hj : j ∈ S) : M * (j.1 * j.2) < N := by
    have h12 : ((j.1 * j.2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      push_cast; exact (mul_le_mul (hS j hj).2.1 (hS j hj).2.2 (Nat.cast_nonneg _) hT0).trans hTsq
    have hmul : ((M * (j.1 * j.2) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      push_cast
      calc (M : ℝ) * ((j.1 : ℝ) * j.2) ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul hMN (by push_cast at h12; exact h12) (by positivity) (by positivity)
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← rpow_add hN0]; norm_num
    have hlt : (N : ℝ) ^ (1 / 4 : ℝ) < N := by
      simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt hN (by norm_num : (1 / 4 : ℝ) < 1)
    exact_mod_cast hmul.trans_lt hlt
  let D := (N : ℝ) ^ (1 / 4 : ℝ)
  have hDlog : log D = log N / 4 := by dsimp [D]; rw [log_rpow hN0]; ring
  have hD1 : 1 ≤ D := one_le_rpow hN.le (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have h10 : 1 / v ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hv0) (by norm_num)]; nlinarith only [hv, sq_nonneg (v - 16)]
  have hD : (z : ℝ) < D := hzc.trans_lt (rpow_lt_rpow_of_exponent_lt hN h10)
  have hE : exp (-(log D / log z)) ≤ exp (-v) := by
    have ht := Real.log_le_log (zero_lt_one.trans hz1) hzc; rw [log_rpow hN0] at ht
    rw [exp_le_exp, neg_le_neg_iff, le_div_iff₀ hzlog, hDlog]
    calc v * log z ≤ v * ((1 / v ^ 2) * log N) := mul_le_mul_of_nonneg_left ht hv0.le
      _ = log N / v := by field_simp
      _ ≤ log N / 4 := div_le_div_of_nonneg_left hl.le (by norm_num) (by linarith)
  have hterm (j : ℕ × ℕ) (hj : j ∈ S) :
      |(shiftedPairDyadicCount N z M h b j : ℝ) - ((N : ℝ) / M) * shiftedPairModelMass z M h j| ≤
        c * ((((N : ℝ) / M) * shiftedPairModelMass z M h j + 1) * exp (-v) + D * log D) + 1 := by
    obtain ⟨d, e⟩ := j
    have hr := hsieve (b := b) hM hh hz (hS (d, e) hj).1 (hMde (d, e) hj) hD
    have hV1 := (shiftedPairProduct_bounds z M h d e).2
    have hP0 : 0 ≤ shiftedPairModelMass z M h (d, e) := measureReal_nonneg
    refine hr.trans ?_; gcongr
  have hsum := sum_le_sum hterm
  have hmass := shiftedPairModelMass_sum_le_one S fun j hj => (hS j hj).1
  have hfin : (∑ j ∈ S, (c * ((((N : ℝ) / M) * shiftedPairModelMass z M h j + 1) * exp (-v) + D * log D) + 1)) =
      c * ((((N : ℝ) / M) * (∑ j ∈ S, shiftedPairModelMass z M h j) + S.card) * exp (-v) +
        S.card * (D * log D)) + S.card := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]; ring
  rw [hfin] at hsum
  have hNM : (N : ℝ) / M ≤ N := div_le_self hN0.le (by exact_mod_cast hM)
  have hnm : ((N : ℝ) / M) * (∑ j ∈ S, shiftedPairModelMass z M h j) ≤ N :=
    (mul_le_of_le_one_right (by positivity) hmass).trans hNM
  have hScardN : (S.card : ℝ) ≤ N := hScard.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN.le (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have h58 : (N : ℝ) ^ (1 / 8 : ℝ) * (D * D) ≤ (N : ℝ) * exp (-v) := by
    have help : (N : ℝ) ^ (1 / 8 : ℝ) * (D * D) * exp v ≤ N := by
      have hprod : (N : ℝ) ^ (1 / 8 : ℝ) * (D * D) = (N : ℝ) ^ (5 / 8 : ℝ) := by
        dsimp [D]; rw [← rpow_add hN0, ← rpow_add hN0]; norm_num
      rw [hprod, ← exp_log (rpow_pos_of_pos hN0 _), ← exp_add, ← le_log_iff_exp_le hN0, log_rpow hN0]
      linarith
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos v)]; linarith
  have hpE : (S.card : ℝ) * (D * log D) ≤ (N : ℝ) * exp (-v) :=
    (mul_le_mul hScard (mul_le_mul_of_nonneg_left (log_le_self hDpos.le) hDpos.le)
      (mul_nonneg hDpos.le (log_nonneg hD1)) (by positivity)).trans h58
  have hcE : (S.card : ℝ) ≤ (N : ℝ) * exp (-v) :=
    hScard.trans ((le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hD1 hD1)).trans h58)
  have he1 : (((N : ℝ) / M) * (∑ j ∈ S, shiftedPairModelMass z M h j) + S.card) * exp (-v) ≤
      (2 * N) * exp (-v) :=
    mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  refine hsum.trans ?_; linarith [mul_le_mul_of_nonneg_left (add_le_add he1 hpE) hc.le, hcE]

/-- Uniform dyadic test transfer for shifted pairs `(n, n + h)` along `n ≡ b [ZMOD M]`. -/
theorem shiftedPair_dyadic_test_transfer (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N z M h : ℕ} {b : ℤ} {v : ℝ}, 1 < (N : ℝ) → 16 ≤ v →
      v ≤ log N / 8 → 2 ≤ z → (z : ℝ) ≤ N ^ (1 / v ^ 2 : ℝ) → 1 ≤ M → (M : ℝ) ≤ N ^ (1 / 8 : ℝ) →
      1 ≤ h → h ≤ N →
      ∀ (F : (shiftedPrimes z M h → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        let I := (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)])
        ‖(∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
          ((N : ℂ) / M) * ∫ x, F x ∂(independentJumpLaw .total (fun p : shiftedPrimes z M h => (p : ℕ)))‖ ≤
          B * K * N * exp (-c * v) := by
  obtain ⟨K₁, hK₁, hS⟩ := shiftedPairSieve_truncated_l1 hF
  obtain ⟨K₂, hK₂, c, hc, hD⟩ := hT.estimate
  refine ⟨2 * (6 * K₂ + K₁ + 2) + 1, by positivity, min c 1, lt_min hc zero_lt_one, ?_⟩
  intro N z M h b v hN hv hvN hz hzc hM hMN hh hhN F B hB htest I
  let P := shiftedPrimes z M h
  let T := (N : ℝ) ^ (1 / v : ℝ)
  let good := I.filter (fun n => (smoothPartOn P n : ℝ) ≤ T ∧ (smoothPartOn P (n + h) : ℝ) ≤ T)
  let S := good.image (shiftedSmoothPair z M h)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN
  have hnI (n : ℕ) (hi : n ∈ I) : 0 < n := lt_of_lt_of_le (by exact_mod_cast hN0) (mem_Ico.mp (mem_filter.mp hi).1).1
  have hs (d : ℕ × ℕ) (hd : d ∈ S) : admissibleShiftedPair z M h d ∧ (d.1 : ℝ) ≤ T ∧ (d.2 : ℝ) ≤ T := by
    obtain ⟨n, hn', rfl⟩ := mem_image.mp hd
    obtain ⟨hi, hg⟩ := mem_filter.mp hn'
    exact ⟨shiftedSmoothPair_admissible (hnI n hi), hg⟩
  let probs (p : P) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num)
        (by exact_mod_cast Nat.two_le_of_mem_primesLE (mem_filter.mp p.2).1))
  let μ := independentJumpLaw .total (fun p : P => (p : ℕ))
  have hμ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  have H := shifted_finite_test_transfer μ I S (shiftedSmoothPair z M h) (shiftedSmoothState z M h)
    (fun i hi j hj eq => admissibleShiftedPair_valuation_injective (hs i hi).1 (hs j hj).1 eq) F hB htest
  have hIcard : |(I.card : ℝ) - (N : ℝ) / M| ≤ 1 := by
    have hM0 : M ≠ 0 := by omega
    let _ : NeZero M := ⟨hM0⟩
    have hN1 : 1 ≤ N := Nat.le_of_lt (by exact_mod_cast hN)
    have hbij : I.card = ((Ioc (((N - 1 : ℕ) : ℤ)) (((2 * N - 1 : ℕ) : ℤ))).filter
        (fun n : ℤ => (n : ZMod M) = (b : ZMod M))).card := by
      apply Finset.card_nbij' (fun n : ℕ => (n : ℤ)) Int.toNat
      · intro n hn; obtain ⟨hi, hm⟩ := mem_filter.mp hn; obtain ⟨h1, h2⟩ := mem_Ico.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm⟩
      · intro n hn; obtain ⟨hi, hm⟩ := mem_filter.mp hn; obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]; exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hm
      · intro n _; simp
      · intro n hn; exact Int.toNat_of_nonneg (by have := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega)
    rw [hbij]
    have hres := sieve_interval_residue hM0 (((N - 1 : ℕ) : ℤ)) (((2 * N - 1 : ℕ) : ℤ)) (by omega) (b : ZMod M)
    have hsub : ((((2 * N - 1 : ℕ) : ℤ) : ℝ) - (((N - 1 : ℕ) : ℤ) : ℝ)) = (N : ℝ) := by
      simp only [Int.cast_natCast]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_sub hN1]; push_cast; ring
    simpa only [hsub] using hres
  have hcnt (d : ℕ × ℕ) : (I.filter (fun n => shiftedSmoothPair z M h n = d)).card =
      shiftedPairDyadicCount N z M h b d := by
    apply congrArg Finset.card; ext n; simp [I, shiftedSmoothPair, Prod.ext_iff, and_assoc]
  have htv1 : (∑ d ∈ S, |((I.filter (fun n => shiftedSmoothPair z M h n = d)).card : ℝ) -
      (I.card : ℝ) * μ.real {shiftedSmoothState z M h d}|) ≤ K₁ * N * exp (-v) + 1 := by
    have hle : ∀ d ∈ S, |((I.filter (fun n => shiftedSmoothPair z M h n = d)).card : ℝ) -
        (I.card : ℝ) * μ.real {shiftedSmoothState z M h d}| ≤
        |(shiftedPairDyadicCount N z M h b d : ℝ) - ((N : ℝ) / M) * shiftedPairModelMass z M h d| +
        shiftedPairModelMass z M h d := fun d _ => by
      rw [hcnt d]; change |_ - (I.card : ℝ) * shiftedPairModelMass z M h d| ≤ _
      refine (abs_sub_le _ (((N : ℝ) / M) * shiftedPairModelMass z M h d) _).trans (add_le_add le_rfl ?_)
      have hm0 : 0 ≤ shiftedPairModelMass z M h d := measureReal_nonneg
      rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hm0]
      exact mul_le_of_le_one_left hm0 hIcard
    refine (sum_le_sum hle).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hS hv hvN hz hzc hM hMN hh S hs) (shiftedPairModelMass_sum_le_one S fun d hd => (hs d hd).1)
  have hv0 : 0 < v := by linarith
  have hzT : (z : ℝ) ≤ T := hzc.trans (rpow_le_rpow_of_exponent_le hN.le (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hv0) hv0]; nlinarith only [hv, sq_nonneg (v - 1)]))
  have hT3N : T ≤ (3 * N : ℕ) := by
    calc T ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN.le ((div_le_one hv0).mpr (by linarith))
      _ = (N : ℝ) := rpow_one _
      _ ≤ (3 * N : ℕ) := by push_cast; linarith
  have hdel := hD (3 * N) z T hz hzT hT3N
  have hbad : ((I.filter (fun n => shiftedSmoothPair z M h n ∉ S)).card : ℝ) ≤
      6 * K₂ * N * exp (-c * log T / log z) := by
    let Big := (Icc 1 (3 * N)).filter (fun n => T < (smoothPart z n : ℝ))
    let B1 := (Ico N (2 * N)).filter (fun n => T < (smoothPart z n : ℝ))
    let B2 := (Ico N (2 * N)).filter (fun n => T < (smoothPart z (n + h) : ℝ))
    have hsub : I.filter (fun n => shiftedSmoothPair z M h n ∉ S) ⊆ B1 ∪ B2 := by
      intro n hn; obtain ⟨hi, hns⟩ := mem_filter.mp hn
      have hIco := (mem_filter.mp hi).1
      have hfail : ¬ ((smoothPartOn P n : ℝ) ≤ T ∧ (smoothPartOn P (n + h) : ℝ) ≤ T) := fun hg =>
        hns (mem_image_of_mem _ (mem_filter.mpr ⟨hi, hg⟩))
      rw [not_and_or, not_le, not_le] at hfail
      have hPsub : P ⊆ Nat.primesLE z := filter_subset _ _
      rcases hfail with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hIco, h1.trans_le (by exact_mod_cast smoothPartOn_le_smoothPart hPsub (hnI n hi))⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hIco, h2.trans_le (by exact_mod_cast smoothPartOn_le_smoothPart hPsub (by omega))⟩)
    have hN1 : 1 ≤ N := Nat.le_of_lt (by exact_mod_cast hN)
    have hB1 : B1.card ≤ Big.card := card_le_card fun n hn => by
      obtain ⟨hi, hgt⟩ := mem_filter.mp hn; obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩
    have hB2 : B2.card ≤ Big.card := by
      apply card_le_card_of_injOn (· + h)
      · intro n hn; obtain ⟨hi, hgt⟩ := mem_filter.mp hn; obtain ⟨h1, h2⟩ := mem_Ico.mp hi
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hgt⟩
      · exact fun _ _ _ _ he => Nat.add_right_cancel he
    have hc_le : ((I.filter (fun n => shiftedSmoothPair z M h n ∉ S)).card : ℝ) ≤ 2 * (Big.card : ℝ) := by
      have := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hB1 hB2))
      exact_mod_cast (by omega : (I.filter (fun n => shiftedSmoothPair z M h n ∉ S)).card ≤ 2 * Big.card)
    refine hc_le.trans ((mul_le_mul_of_nonneg_left hdel (by norm_num)).trans_eq ?_)
    push_cast; ring
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hl := log_le_log (by exact_mod_cast (show 0 < z by omega)) hzc
  rw [log_rpow hN0] at hl
  have hvlog : v ≤ log T / log z := by
    rw [le_div_iff₀ hlogz, show log T = (1 / v) * log N from log_rpow hN0 _]
    calc v * log z ≤ v * ((1 / v ^ 2) * log N) := mul_le_mul_of_nonneg_left hl hv0.le
      _ = _ := by field_simp
  have he1 : exp (-c * log T / log z) ≤ exp (-(min c 1) * v) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hvlog hc.le, mul_le_mul_of_nonneg_right (min_le_left c 1) hv0.le,
      show -c * log T / log z = -(c * (log T / log z)) by ring]
  have he2 : exp (-v) ≤ exp (-(min c 1) * v) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c 1) hv0.le])
  have h1le : 1 ≤ (N : ℝ) * exp (-(min c 1) * v) := by
    have hle : (min c 1) * v ≤ log N := by
      have : (min c 1) * v ≤ 1 * v := mul_le_mul_of_nonneg_right (min_le_right c 1) hv0.le
      linarith
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact (exp_le_exp.mpr hle).trans_eq (exp_log hN0)
  have hcard_diff : ‖((I.card : ℂ) - ((N : ℂ) / M)) * ∫ x, F x ∂μ‖ ≤ B * (N : ℝ) * exp (-(min c 1) * v) := by
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hint_le : ‖∫ x, F x ∂μ‖ ≤ B :=
      (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall htest)).trans (by simp)
    calc _ ≤ 1 * B := mul_le_mul hIcard hint_le (norm_nonneg _) zero_le_one
      _ = B * 1 := by ring
      _ ≤ B * ((N : ℝ) * exp (-(min c 1) * v)) := mul_le_mul_of_nonneg_left h1le hB
      _ = _ := by ring
  have htri : ‖(∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
      ((N : ℂ) / M) * ∫ x, F x ∂μ‖ ≤
      ‖(∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) - (I.card : ℂ) * ∫ x, F x ∂μ‖ +
      ‖((I.card : ℂ) - ((N : ℂ) / M)) * ∫ x, F x ∂μ‖ := by
    have heq : (∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) - ((N : ℂ) / M) * ∫ x, F x ∂μ =
        ((∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) - (I.card : ℂ) * ∫ x, F x ∂μ) +
        ((I.card : ℂ) - ((N : ℂ) / M)) * ∫ x, F x ∂μ := by ring
    rw [heq]; exact norm_add_le ..
  have hbad' : ((I.filter (fun n => shiftedSmoothPair z M h n ∉ S)).card : ℝ) ≤
      6 * K₂ * N * exp (-(min c 1) * v) :=
    hbad.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
  have htv' : (∑ d ∈ S, |((I.filter (fun n => shiftedSmoothPair z M h n = d)).card : ℝ) -
      (I.card : ℝ) * μ.real {shiftedSmoothState z M h d}|) ≤ (K₁ + 2) * N * exp (-(min c 1) * v) := by
    have h1 := mul_le_mul_of_nonneg_left he2 (show 0 ≤ K₁ * N by positivity)
    linarith [htv1, h1, h1le]
  have hH' : ‖(∑ n ∈ I, F (shiftedSmoothState z M h (shiftedSmoothPair z M h n))) -
      (I.card : ℂ) * ∫ x, F x ∂μ‖ ≤ 2 * B * ((6 * K₂ + K₁ + 2) * N * exp (-(min c 1) * v)) :=
    H.trans ((mul_le_mul_of_nonneg_left (add_le_add hbad' htv') (by positivity : 0 ≤ 2 * B)).trans_eq (by ring))
  exact (htri.trans (add_le_add hH' hcard_diff)).trans_eq (by ring)

end
end AllScalesEPSElliott
