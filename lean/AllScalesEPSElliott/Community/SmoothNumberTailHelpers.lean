import AllScalesEPSElliott.LowFrequency.TauOddPartConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.PrimePow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Elementary combinatorial, Euler-product, and Rankin-ratio helpers used to discharge
`SmoothNumberTailInput` unconditionally.
-/

namespace AllScalesEPSElliott

open Finset Real

noncomputable section

/-- Positive integers up to `K` all of whose prime factors lie in `S`. -/
def supportedOn (S : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ S)

private theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), r ^ k) ≤ (1 - r)⁻¹ := by
  have hid : ∀ n : ℕ, (1 - r) * (∑ k ∈ Finset.range (n + 1), r ^ k) = 1 - r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h1 : (1 - r) * (∑ k ∈ Finset.range (K + 1), r ^ k) ≤ 1 := by
    rw [hid K]; linarith [pow_nonneg hr0 (K + 1)]
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

/-- Finite Euler-product domination for completely multiplicative nonnegative weights on
integers supported on a finite set of primes `S`. -/
theorem sum_supportedOn_le_euler_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K : ℕ)
    (g : ℕ → ℝ) (hg1 : g 1 = 1) (hgmul : ∀ a b, g (a * b) = g a * g b)
    (hg0 : ∀ n, 0 ≤ g n) (hg_lt : ∀ p ∈ S, g p < 1) :
    (∑ d ∈ supportedOn S K, g d) ≤ ∏ p ∈ S, (1 - g p)⁻¹ := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : supportedOn ∅ K ⊆ {1} := by
      intro d hd
      rw [Finset.mem_singleton]
      obtain ⟨hdI, hdP⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hdP p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))
    calc (∑ d ∈ supportedOn ∅ K, g d)
        ≤ ∑ d ∈ ({1} : Finset ℕ), g d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hg0 d)
      _ = 1 := by simp [hg1]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hg_lt' : ∀ q ∈ S, g q < 1 := fun q hq => hg_lt q (Finset.mem_insert_of_mem hq)
    let f : ℕ × ℕ → ℕ := fun km => p ^ km.1 * km.2
    let dom := Finset.range (K + 1) ×ˢ supportedOn S K
    have hsub : supportedOn (insert p S) K ⊆ dom.image f := by
      intro d hd
      obtain ⟨hdI, hdP⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hdI
      have hdpos : 0 < d := by omega
      let k := d.factorization p
      let m := d / p ^ k
      have hdvd : p ^ k ∣ d := Nat.ordProj_dvd d p
      have hdm : p ^ k * m = d := Nat.mul_div_cancel' hdvd
      have hk_lt : k < K + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ d := Nat.le_of_dvd hdpos hdvd
        omega
      have hm_ne : m ≠ 0 := fun hm0 => hdpos.ne' (by simpa [hm0] using hdm.symm)
      have hm_le : m ≤ K := (Nat.div_le_self d (p ^ k)).trans hdK
      have hm_supp : m ∈ supportedOn S K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm_ne, hm_le⟩, ?_⟩
        intro q hq
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ d := hqm.trans ⟨p ^ k, by rw [mul_comm]; exact hdm.symm⟩
        have hqins := hdP q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, hdpos.ne'⟩)
        rcases Finset.mem_insert.mp hqins with rfl | hqS
        · exact absurd hqm (Nat.not_dvd_ordCompl hp hdpos.ne')
        · exact hqS
      exact Finset.mem_image.mpr ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, hm_supp⟩, hdm⟩
    have hinj : Set.InjOn f (dom : Set (ℕ × ℕ)) := by
      rintro ⟨k₁, m₁⟩ h₁ ⟨k₂, m₂⟩ h₂ heq
      have hm1 := (Finset.mem_product.mp h₁).2
      have hm2 := (Finset.mem_product.mp h₂).2
      have hm1_1 : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
      have hm2_1 : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
      have hm1_ne : m₁ ≠ 0 := by omega
      have hm2_ne : m₂ ≠ 0 := by omega
      have hnd1 : ¬p ∣ m₁ := fun hdvd =>
        hpS ((Finset.mem_filter.mp hm1).2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm1_ne⟩))
      have hnd2 : ¬p ∣ m₂ := fun hdvd =>
        hpS ((Finset.mem_filter.mp hm2).2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm2_ne⟩))
      have hfac := congrArg (fun n : ℕ => n.factorization p) heq
      dsimp only [f] at hfac heq
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm1_ne,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm2_ne,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
        hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same,
        add_zero, add_zero] at hfac
      subst hfac
      have hm_eq : m₁ = m₂ := Nat.mul_left_cancel (pow_pos hp.pos k₁) heq
      subst hm_eq
      rfl
    have hgpow : ∀ k : ℕ, g (p ^ k) = g p ^ k := by
      intro k
      induction k with
      | zero => simpa using hg1
      | succ k ihk => rw [pow_succ, pow_succ, hgmul, ihk]
    rw [Finset.prod_insert hpS]
    calc (∑ d ∈ supportedOn (insert p S) K, g d)
        ≤ ∑ d ∈ dom.image f, g d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hg0 d)
      _ = ∑ km ∈ dom, g (p ^ km.1 * km.2) := Finset.sum_image hinj
      _ = (∑ k ∈ Finset.range (K + 1), g p ^ k) * (∑ m ∈ supportedOn S K, g m) := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [hgmul, hgpow]
      _ ≤ (1 - g p)⁻¹ * ∏ q ∈ S, (1 - g q)⁻¹ := by
          apply mul_le_mul (geom_sum_le_inv (hg0 p) (hg_lt p (Finset.mem_insert_self p S)) K)
            (ih hS' hg_lt') (Finset.sum_nonneg fun m _ => hg0 m)
            (inv_nonneg.mpr (by linarith [hg_lt p (Finset.mem_insert_self p S)]))

/-- Exact count of multiples of `d` in `[1, Y]`. -/
theorem card_multiples_Icc (Y d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 Y).filter (fun m => d ∣ m)).card = Y / d := by
  have heq : (Finset.Icc 1 Y).filter (fun m => d ∣ m) =
      (Finset.Icc 1 (Y / d)).image (fun k => d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmY⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩
      by_contra hk0
      have : k = 0 := by omega
      simp [this] at hm1
    · rintro ⟨k, ⟨hk1, hkY⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hkY⟩,
        dvd_mul_right d k⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hd h), Nat.card_Icc]
  exact Nat.add_sub_cancel (Y / d) 1

private theorem prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd (by simpa using h) hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨q, hq, hqp⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, hqp⟩

/-- Every prime factor of `smoothPart z n` is at most `z`. -/
theorem smoothPart_primeFactors_le (z n : ℕ) {p : ℕ} (hp : p ∈ (smoothPart z n).primeFactors) :
    p ≤ z := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ q ∈ n.primeFactors.filter (· ≤ z), q ^ n.factorization q :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hprime hdvd
  obtain ⟨hqn, hqz⟩ := Finset.mem_filter.mp hq
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  have hpq' : p ∣ q := hprime.prime.dvd_of_dvd_pow hpq
  have hpeq : p = q := (hqprime.eq_one_or_self_of_dvd p hpq').resolve_left hprime.ne_one
  exact hpeq ▸ hqz

/-- Every prime factor of `roughPart z n` (for `n ≠ 0`) is strictly greater than `z`. -/
theorem roughPart_primeFactors_gt {z n : ℕ} (hn : n ≠ 0) {p : ℕ}
    (hp : p ∈ (roughPart z n).primeFactors) : z < p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpr : p ∣ roughPart z n := Nat.dvd_of_mem_primeFactors hp
  have hpn : p ∣ n := hpr.trans ⟨smoothPart z n, by rw [mul_comm]; exact (smooth_rough_product hn).symm⟩
  by_contra hle
  have hle' : p ≤ z := not_lt.mp hle
  have hps : p ∈ n.primeFactors.filter (· ≤ z) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn⟩, hle'⟩
  have hps_dvd : p ∣ smoothPart z n := by
    have h1 : p ^ n.factorization p ∣ smoothPart z n := Finset.dvd_prod_of_mem _ hps
    have hfac_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hprime hn hpn
    exact (dvd_pow_self p hfac_pos.ne').trans h1
  exact hprime.not_dvd_one ((smooth_rough_coprime hn).gcd_eq_one ▸ Nat.dvd_gcd hps_dvd hpr)

theorem smoothPart_pos {z n : ℕ} (hn : n ≠ 0) : 0 < smoothPart z n :=
  Nat.pos_of_ne_zero fun h0 => hn (by simpa [h0] using (smooth_rough_product (w := z) hn).symm)

theorem roughPart_pos {z n : ℕ} (hn : n ≠ 0) : 0 < roughPart z n :=
  Nat.pos_of_ne_zero fun h0 => hn (by simpa [h0] using (smooth_rough_product (w := z) hn).symm)

/-- Naive divisor-fiber bound: count of `n ∈ [1, N]` with `T < smoothPart z n`. -/
theorem card_smooth_gt_le_sum_div (N z : ℕ) (T : ℝ) :
    (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ)),
        (N : ℝ) / (d : ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))
  let D := (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ))
  have hmaps : ∀ n ∈ S, smoothPart z n ∈ D := by
    intro n hn
    obtain ⟨hnI, hT⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn0 : n ≠ 0 := by omega
    have hd_pos := smoothPart_pos (z := z) hn0
    have hd_le : smoothPart z n ≤ N :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨roughPart z n, (smooth_rough_product hn0).symm⟩).trans
        (Finset.mem_Icc.mp hnI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, ?_⟩, hT⟩
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨smoothPart_primeFactors_le z n hp, Nat.prime_of_mem_primeFactors hp⟩
  have hcard : S.card = ∑ d ∈ D, (S.filter (fun n => smoothPart z n = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hn => ⟨smoothPart z n, hmaps n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hcard, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
  have hsub : S.filter (fun n => smoothPart z n = d) ⊆ (Finset.Icc 1 N).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hnS, hnd⟩ := Finset.mem_filter.mp hn
    have hnI := (Finset.mem_filter.mp hnS).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn0 : n ≠ 0 := by omega
    exact Finset.mem_filter.mpr ⟨hnI, ⟨roughPart z n, by rw [← hnd]; exact (smooth_rough_product hn0).symm⟩⟩
  have h1 : ((S.filter (fun n => smoothPart z n = d)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_multiples_Icc N d hd_pos)
  exact h1.trans (Nat.cast_div_le)

/-- Sieved Piece-A fiber bound: split `T < smoothPart z n ≤ M₁` by `d = smoothPart z n`. -/
theorem card_smooth_between_le_sum_sieved (N z : ℕ) (T M₁ : ℝ) :
    (((Finset.Icc 1 N).filter (fun n =>
        T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ M₁)).card : ℝ) ≤
      ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ) ∧ (d : ℝ) ≤ M₁),
        (((Finset.Icc 1 (N / d)).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n =>
    T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ M₁)
  let D := (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ) ∧ (d : ℝ) ≤ M₁)
  have hmaps : ∀ n ∈ S, smoothPart z n ∈ D := by
    intro n hn
    obtain ⟨hnI, hT⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn0 : n ≠ 0 := by omega
    have hd_pos := smoothPart_pos (z := z) hn0
    have hd_le : smoothPart z n ≤ N :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨roughPart z n, (smooth_rough_product hn0).symm⟩).trans
        (Finset.mem_Icc.mp hnI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, ?_⟩, hT⟩
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨smoothPart_primeFactors_le z n hp, Nat.prime_of_mem_primeFactors hp⟩
  have hcard : S.card = ∑ d ∈ D, (S.filter (fun n => smoothPart z n = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hn => ⟨smoothPart z n, hmaps n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hcard, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
  have hle : (S.filter (fun n => smoothPart z n = d)).card ≤
      ((Finset.Icc 1 (N / d)).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card := by
    refine Finset.card_le_card_of_injOn (roughPart z) ?_ ?_
    · intro n hn
      obtain ⟨hnS, hnd⟩ := Finset.mem_filter.mp hn
      have hnI := (Finset.mem_filter.mp hnS).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hn0 : n ≠ 0 := by omega
      have hmul : d * roughPart z n = n := by rw [← hnd]; exact smooth_rough_product hn0
      have hm_le : roughPart z n ≤ N / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact (Finset.mem_Icc.mp hnI).2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨roughPart_pos hn0, hm_le⟩, ?_⟩
      intro p hp hpdvd
      obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp hp
      have hgt := roughPart_primeFactors_gt hn0
        (Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, (roughPart_pos hn0).ne'⟩)
      omega
    · intro n₁ h₁ n₂ h₂ hreq
      have h1_1 : 1 ≤ n₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).1
      have h2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).1
      have h10 : n₁ ≠ 0 := by omega
      have h20 : n₂ ≠ 0 := by omega
      have hs1 := (Finset.mem_filter.mp h₁).2
      have hs2 := (Finset.mem_filter.mp h₂).2
      calc n₁ = smoothPart z n₁ * roughPart z n₁ := (smooth_rough_product h10).symm
        _ = d * roughPart z n₂ := by rw [hs1, hreq]
        _ = smoothPart z n₂ * roughPart z n₂ := by rw [hs2]
        _ = n₂ := smooth_rough_product h20
  exact_mod_cast hle

/-- Piece-B fiber bound: split `(N : ℝ) / z^4 < smoothPart z n` by `m = roughPart z n ≤ z^4`. -/
theorem card_smooth_large_le_sum_psi (N z : ℕ) (hz : 2 ≤ z) :
    (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ) ≤
      ∑ m ∈ supportedOn ((Nat.primesLE (z ^ 4)).filter (z < ·)) (z ^ 4),
        (((Finset.Icc 1 (N / m)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z)).card : ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))
  let M := supportedOn ((Nat.primesLE (z ^ 4)).filter (z < ·)) (z ^ 4)
  have hzpos : (0 : ℝ) < (z : ℝ) ^ 4 := by positivity
  have hmaps : ∀ n ∈ S, roughPart z n ∈ M := by
    intro n hn
    obtain ⟨hnI, hbig⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn0 : n ≠ 0 := by omega
    have hm_pos := roughPart_pos (z := z) hn0
    have hm_le : roughPart z n ≤ z ^ 4 := by
      have hmul : (smoothPart z n : ℝ) * (roughPart z n : ℝ) = (n : ℝ) := by
        exact_mod_cast smooth_rough_product (w := z) hn0
      have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
      have hlt : (roughPart z n : ℝ) < (z : ℝ) ^ 4 := by
        have h1 : (N : ℝ) < (smoothPart z n : ℝ) * (z : ℝ) ^ 4 := (div_lt_iff₀ hzpos).mp hbig
        have h2 : (smoothPart z n : ℝ) * (roughPart z n : ℝ) < (smoothPart z n : ℝ) * (z : ℝ) ^ 4 := by
          linarith
        exact lt_of_mul_lt_mul_left h2 (Nat.cast_nonneg _)
      have hlt_nat : roughPart z n < z ^ 4 := by exact_mod_cast hlt
      exact hlt_nat.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
    intro p hp
    have hgt := roughPart_primeFactors_gt hn0 hp
    have hple : p ≤ z ^ 4 := (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)).trans hm_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple, Nat.prime_of_mem_primeFactors hp⟩, hgt⟩
  have hcard : S.card = ∑ m ∈ M, (S.filter (fun n => roughPart z n = m)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hn => ⟨roughPart z n, hmaps n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hcard, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hle : (S.filter (fun n => roughPart z n = m)).card ≤
      ((Finset.Icc 1 (N / m)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z)).card := by
    refine Finset.card_le_card_of_injOn (smoothPart z) ?_ ?_
    · intro n hn
      obtain ⟨hnS, hnm⟩ := Finset.mem_filter.mp hn
      have hnI := (Finset.mem_filter.mp hnS).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hn0 : n ≠ 0 := by omega
      have hmul : smoothPart z n * m = n := by rw [← hnm]; exact smooth_rough_product hn0
      have hd_le : smoothPart z n ≤ N / m :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [hmul]; exact (Finset.mem_Icc.mp hnI).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos hn0, hd_le⟩,
        fun p hp => smoothPart_primeFactors_le z n hp⟩
    · intro n₁ h₁ n₂ h₂ hseq
      have h1_1 : 1 ≤ n₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).1
      have h2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).1
      have h10 : n₁ ≠ 0 := by omega
      have h20 : n₂ ≠ 0 := by omega
      have hr1 := (Finset.mem_filter.mp h₁).2
      have hr2 := (Finset.mem_filter.mp h₂).2
      calc n₁ = smoothPart z n₁ * roughPart z n₁ := (smooth_rough_product h10).symm
        _ = smoothPart z n₂ * m := by rw [hseq, hr1]
        _ = smoothPart z n₂ * roughPart z n₂ := by rw [hr2]
        _ = n₂ := smooth_rough_product h20
  exact_mod_cast hle

/-- Elementary telescoping lower bound `1/z ≤ ∏_{p ≤ z} (1 - 1/p)`. -/
theorem prod_one_sub_inv_ge_inv {z : ℕ} (hz : 2 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := by
  have hteles : ∀ n : ℕ, 2 ≤ n → ∏ k ∈ Finset.Icc 2 n, (1 - (k : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hIcc, Finset.prod_insert hnot, ih]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn0, hn1]; ring
  have hsub : Nat.primesLE z ⊆ Finset.Icc 2 z := by
    intro p hp
    obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, hpz⟩
  have hfac (k : ℕ) (hk : k ∈ Finset.Icc 2 z) : 0 ≤ 1 - (k : ℝ)⁻¹ ∧ 1 - (k : ℝ)⁻¹ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact ⟨by linarith, by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ (k : ℝ))]⟩
  rw [← hteles z hz, ← Finset.prod_sdiff hsub]
  have hle1 : (∏ k ∈ Finset.Icc 2 z \ Nat.primesLE z, (1 - (k : ℝ)⁻¹)) ≤ 1 := by
    refine (Finset.prod_le_prod₀ (fun k hk => (hfac k (Finset.mem_sdiff.mp hk).1).1)
      (fun k hk => (hfac k (Finset.mem_sdiff.mp hk).1).2)).trans_eq (by simp)
  have hnonneg : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun p hp => (hfac p (hsub hp)).1)
  calc (∏ k ∈ Finset.Icc 2 z \ Nat.primesLE z, (1 - (k : ℝ)⁻¹)) *
        (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹))
      ≤ 1 * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_right hle1 hnonneg
    _ = ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := one_mul _

/-- Rankin Euler-product cancellation bound at `σ = (4 * log z)⁻¹`. -/
theorem rankin_euler_product_ratio_le {z : ℕ} (hz : 2 ≤ z) :
    let σ := (4 * log (z : ℝ))⁻¹
    (∀ p ∈ Nat.primesLE z, (p : ℝ) ^ (σ - 1) ≤ 2 / 3) ∧
    (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤
      exp (6 * σ * ∑ p ∈ Nat.primesLE z, log (p : ℝ) / (p : ℝ)) := by
  intro σ
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz : 0 < log (z : ℝ) := log_pos (by linarith)
  have hσ_pos : 0 < σ := by positivity
  have hpt : ∀ p ∈ Nat.primesLE z,
      (p : ℝ) ^ (σ - 1) ≤ 2 / 3 ∧
      (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤ exp (6 * σ * (log (p : ℝ) / (p : ℝ))) := by
    intro p hp
    obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp_pos : 0 < log (p : ℝ) := log_pos (by linarith)
    have hlogp_le : log (p : ℝ) ≤ log (z : ℝ) := log_le_log hp0 (by exact_mod_cast hpz)
    let x := σ * log (p : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg hσ_pos.le hlogp_pos.le
    have hx4 : x ≤ 1 / 4 := by
      dsimp only [x, σ]
      calc (4 * log (z : ℝ))⁻¹ * log (p : ℝ)
          ≤ (4 * log (z : ℝ))⁻¹ * log (z : ℝ) := by gcongr
        _ = 1 / 4 := by field_simp [hlogz.ne']
    have hexp_le : exp x ≤ (1 - x)⁻¹ := by
      have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
      have h2 := inv_anti₀ (by linarith : 0 < 1 - x) h1
      rwa [exp_neg, inv_inv] at h2
    have hexp_sub : exp x - 1 ≤ 2 * x := by
      have h1 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [(show 1 - x ≠ 0 by linarith)]; ring
      have h2 : x / (1 - x) ≤ 2 * x := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - x)]; nlinarith
      linarith
    have hexp_43 : exp x ≤ 4 / 3 := by
      have : (1 - x)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)]; linarith
      exact hexp_le.trans this
    have hrpow : (p : ℝ) ^ (σ - 1) = exp x / (p : ℝ) := by
      rw [rpow_def_of_pos hp0, show log (p : ℝ) * (σ - 1) = x - log (p : ℝ) by dsimp only [x]; ring,
        exp_sub, exp_log hp0]
    have h23 : (p : ℝ) ^ (σ - 1) ≤ 2 / 3 := by
      rw [hrpow, div_le_iff₀ hp0]; nlinarith
    refine ⟨h23, ?_⟩
    have hden : 1 / 3 ≤ 1 - (p : ℝ) ^ (σ - 1) := by linarith
    have hdiff : (p : ℝ) ^ (σ - 1) - (p : ℝ)⁻¹ = (exp x - 1) / (p : ℝ) := by
      rw [hrpow, ← one_div]; ring
    have hfrac : (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ) ^ (σ - 1))⁻¹ =
        1 + ((p : ℝ) ^ (σ - 1) - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (σ - 1)) := by
      have hne : 1 - (p : ℝ) ^ (σ - 1) ≠ 0 := by linarith
      field_simp [hne]; ring
    have hbound : ((p : ℝ) ^ (σ - 1) - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (σ - 1)) ≤
        6 * σ * (log (p : ℝ) / (p : ℝ)) := by
      rw [hdiff]
      have hnum : (exp x - 1) / (p : ℝ) ≤ (2 * x) / (p : ℝ) :=
        div_le_div_of_nonneg_right hexp_sub hp0.le
      calc ((exp x - 1) / (p : ℝ)) / (1 - (p : ℝ) ^ (σ - 1))
          ≤ ((2 * x) / (p : ℝ)) / (1 / 3) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 6 * σ * (log (p : ℝ) / (p : ℝ)) := by dsimp only [x]; ring
    rw [hfrac]
    exact (by linarith : 1 + ((p : ℝ) ^ (σ - 1) - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (σ - 1)) ≤
      1 + 6 * σ * (log (p : ℝ) / (p : ℝ))).trans
      (by linarith [add_one_le_exp (6 * σ * (log (p : ℝ) / (p : ℝ)))])
  refine ⟨fun p hp => (hpt p hp).1, ?_⟩
  rw [← Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => (hpt p hp).2)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have h1 : 0 ≤ 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
  have h2 : 0 ≤ (1 - (p : ℝ) ^ (σ - 1))⁻¹ := inv_nonneg.mpr (by linarith [(hpt p hp).1])
  exact mul_nonneg h1 h2

end
end AllScalesEPSElliott
