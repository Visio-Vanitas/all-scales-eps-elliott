import AllScalesEPSElliott.Community.SmoothNumberTailHelpers
import AllScalesEPSElliott.Community.MertensBridge
import AllScalesEPSElliott.Community.FundamentalSieveBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Sieve and Rankin-splitting estimates (Piece A and Subcase B1) for the unconditional
proof of `SmoothNumberTailInput`.
-/

namespace AllScalesEPSElliott

open Finset Real Filter

noncomputable section

theorem mertens_z4_euler_bound :
    ∃ z_M : ℕ, ∃ C_M > (0 : ℝ), ∀ z : ℕ, max 3 z_M ≤ z →
      (∏ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (1 - (p : ℝ)⁻¹)⁻¹) ≤ C_M := by
  obtain ⟨M₀, B_M, hBM, hMev⟩ := proved_mertens_input.estimate
  obtain ⟨x_M, hxM⟩ := eventually_atTop.mp hMev
  refine ⟨⌈x_M⌉₊, exp (2 * (log 4 + 2 * B_M)), by positivity, ?_⟩
  intro z hz
  have hz3 : 3 ≤ z := (le_max_left _ _).trans hz
  have hzM : x_M ≤ (z : ℝ) := (Nat.le_ceil x_M).trans (by exact_mod_cast (le_max_right _ _).trans hz)
  have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
  have hlogz1 : 1 ≤ log (z : ℝ) := by
    have : (1 : ℝ) ≤ log (3 : ℝ) := by
      rw [le_log_iff_exp_le (by norm_num)]; linarith [exp_one_lt_three]
    exact this.trans (log_le_log (by norm_num) hz3R)
  have hz_le_z4 : (z : ℝ) ≤ ((z ^ 4 : ℕ) : ℝ) := by
    have : z ≤ z ^ 4 := by
      calc z = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact_mod_cast this
  have h1 := hxM (z : ℝ) hzM
  have h4 := hxM ((z ^ 4 : ℕ) : ℝ) (hzM.trans hz_le_z4)
  have hsub : primesTo (z : ℝ) ⊆ primesTo ((z ^ 4 : ℕ) : ℝ) :=
    Nat.primesLE_mono (Nat.floor_mono hz_le_z4)
  have hsdiff : primesTo ((z ^ 4 : ℕ) : ℝ) \ primesTo (z : ℝ) =
      (Nat.primesLE (z ^ 4)).filter (z < ·) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, primesTo, Nat.floor_natCast, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨h1, hp⟩, h2⟩ => ⟨⟨h1, hp⟩, by by_contra hle; exact h2 ⟨by omega, hp⟩⟩,
      fun ⟨⟨h1, hp⟩, h2⟩ => ⟨⟨h1, hp⟩, fun ⟨h3, _⟩ => by omega⟩⟩
  have hsum_eq : ∑ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (p : ℝ)⁻¹ =
      primeMass (primesTo ((z ^ 4 : ℕ) : ℝ)) - primeMass (primesTo (z : ℝ)) := by
    rw [← hsdiff, primeMass, primeMass, Finset.sum_sdiff_eq_sub hsub]
  have hlogz4 : log (((z ^ 4 : ℕ) : ℝ)) = 4 * log (z : ℝ) := by
    push_cast; rw [log_pow]; ring
  have hloglogz4 : log (log (((z ^ 4 : ℕ) : ℝ))) - log (log (z : ℝ)) = log 4 := by
    rw [hlogz4, log_mul (by norm_num) (by linarith)]; ring
  have hsum_le : ∑ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (p : ℝ)⁻¹ ≤ log 4 + 2 * B_M := by
    rw [hsum_eq]
    have hu4 := (abs_le.mp h4).2
    have hl1 := (abs_le.mp h1).1
    have hB1 : B_M / log (z : ℝ) ≤ B_M := div_le_self hBM.le hlogz1
    have hB4 : B_M / log (((z ^ 4 : ℕ) : ℝ)) ≤ B_M :=
      div_le_self hBM.le (by rw [hlogz4]; linarith)
    linarith
  have hprod_le : (∏ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (1 - (p : ℝ)⁻¹)⁻¹) ≤
      exp (2 * ∑ p ∈ (Nat.primesLE (z ^ 4)).filter (z < ·), (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      have hpz : z < p := (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have h1 : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by
        field_simp [hp0.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      have h2 : ((p : ℝ) - 1)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
        rw [← one_div, mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ (by linarith) hp0]
        linarith
      rw [h1]
      exact (by linarith : 1 + ((p : ℝ) - 1)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹).trans
        (by linarith [add_one_le_exp (2 * (p : ℝ)⁻¹)])
  exact hprod_le.trans (exp_le_exp.mpr (by linarith))

theorem smooth_tail_naive_rankin {N z : ℕ} {T : ℝ} (hz : 2 ≤ z) (hT : 0 < T) :
    let σ := (4 * log (z : ℝ))⁻¹
    (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ) ≤
      (N : ℝ) * T ^ (-σ) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) := by
  intro σ
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz : 0 < log (z : ℝ) := log_pos (by linarith)
  have hσ_pos : 0 < σ := by positivity
  have h23 := (rankin_euler_product_ratio_le hz).1
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (σ - 1)
  have hg1 : g 1 = 1 := by simp [g]
  have hg0 : ∀ n, 0 ≤ g n := by intro n; dsimp only [g]; split_ifs <;> positivity
  have hgmul : ∀ a b, g (a * b) = g a * g b := by
    intro a b; dsimp only [g]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.cast_mul]
        exact mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have hg_lt : ∀ p ∈ Nat.primesLE z, g p < 1 := by
    intro p hp
    have hne : p ≠ 0 := (Nat.mem_primesLE.mp hp).2.ne_zero
    simp only [g, hne, ↓reduceIte]
    linarith [h23 p hp]
  have heuler := sum_supportedOn_le_euler_prod (Nat.primesLE z)
    (fun p hp => (Nat.mem_primesLE.mp hp).2) N g hg1 hgmul hg0 hg_lt
  have hprod_eq : (∏ p ∈ Nat.primesLE z, (1 - g p)⁻¹) =
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
    apply Finset.prod_congr rfl; intro p hp
    simp [g, (Nat.mem_primesLE.mp hp).2.ne_zero]
  rw [hprod_eq] at heuler
  calc (((Finset.Icc 1 N).filter (fun n => T < (smoothPart z n : ℝ))).card : ℝ)
      ≤ ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ)),
          (N : ℝ) / (d : ℝ) := card_smooth_gt_le_sum_div N z T
    _ ≤ ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter (fun d : ℕ => T < (d : ℝ)),
          (N : ℝ) * T ^ (-σ) * g d := by
        apply Finset.sum_le_sum
        intro d hd
        have hTd : T < (d : ℝ) := (Finset.mem_filter.mp hd).2
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        have hdne : d ≠ 0 := by omega
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        simp only [g, hdne, ↓reduceIte]
        have hpow : 1 ≤ T ^ (-σ) * (d : ℝ) ^ σ := by
          have hle : T ^ σ ≤ (d : ℝ) ^ σ := rpow_le_rpow hT.le hTd.le hσ_pos.le
          have h1 := mul_le_mul_of_nonneg_left hle (rpow_nonneg hT.le (-σ))
          rwa [← rpow_add hT, neg_add_cancel, rpow_zero] at h1
        have hrsub : (d : ℝ) ^ (σ - 1) = (d : ℝ) ^ σ / (d : ℝ) := by
          rw [rpow_sub hdpos, rpow_one]
        rw [hrsub]
        have h1 := mul_le_mul_of_nonneg_left hpow (div_nonneg (Nat.cast_nonneg N) hdpos.le)
        calc (N : ℝ) / (d : ℝ) = (N : ℝ) / (d : ℝ) * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) / (d : ℝ) * (T ^ (-σ) * (d : ℝ) ^ σ) := h1
          _ = (N : ℝ) * T ^ (-σ) * ((d : ℝ) ^ σ / (d : ℝ)) := by ring
    _ ≤ ∑ d ∈ supportedOn (Nat.primesLE z) N, (N : ℝ) * T ^ (-σ) * g d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (rpow_nonneg hT.le _)) (hg0 d))
    _ = (N : ℝ) * T ^ (-σ) * ∑ d ∈ supportedOn (Nat.primesLE z) N, g d := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * T ^ (-σ) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left heuler (mul_nonneg (Nat.cast_nonneg N) (rpow_nonneg hT.le _))

private theorem squarefree_dvd_iff_primeFactors {d m : ℕ} (hd : Squarefree d) :
    (∀ p ∈ d.primeFactors, p ∣ m) ↔ d ∣ m := by
  constructor
  · intro h
    have hprod : d = ∏ p ∈ d.primeFactors, p := by
      calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Nat.prod_primeFactors_pow_factorization hd.ne_zero
        _ = ∏ p ∈ d.primeFactors, p :=
            Finset.prod_congr rfl fun p hp => by
              rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
                (Nat.dvd_of_mem_primeFactors hp), pow_one]
    rw [hprod]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ m) → (∏ p ∈ s, p) ∣ m := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hpr hdvd
        rw [Finset.prod_insert ha]
        have hap : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hcop : a.Coprime (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hap (hpr p (Finset.mem_insert_of_mem hp))).mpr
              (fun heq => ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
    exact haux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) h
  · intro hdm p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans hdm

theorem sieved_rough_count_le :
    ∃ C_S > (0 : ℝ), ∀ z Y : ℕ, 100 ≤ z → z ^ 4 ≤ Y →
      (((Finset.Icc 1 Y).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ) ≤
        (1 + 2 * C_S) * (Y : ℝ) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) := by
  obtain ⟨C_S, hCS, hS⟩ := proved_fundamental_sieve_input.estimate
  refine ⟨C_S, hCS, ?_⟩
  intro z Y hz hY
  have hz100 : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := by linarith
  have hzD : (z : ℝ) < (z : ℝ) ^ 2 := by nlinarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by
    have h1 : (z : ℝ) ^ 4 ≤ (Y : ℝ) := by exact_mod_cast hY
    have h2 : (0 : ℝ) < (z : ℝ) ^ 4 := by positivity
    linarith
  let K : Finset ℤ := (Finset.Icc 1 Y).image (fun m : ℕ => (m : ℤ))
  let bad : ℕ → Finset ℕ := fun _ => {0}
  have hbad : ∀ p ∈ primesTo (z : ℝ), (bad p).card ≤ min 2 (p - 1) ∧ ∀ a ∈ bad p, a < p := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    refine ⟨?_, ?_⟩
    · simp only [bad, Finset.card_singleton]; have := hpr.two_le; omega
    · intro a ha; rw [Finset.mem_singleton.mp ha]; exact hpr.pos
  have hmod_iff : ∀ (m p : ℕ), (((m : ℤ) % (p : ℤ)).toNat ∈ bad p) ↔ p ∣ m := by
    intro m p
    simp only [bad, Finset.mem_singleton, ← Int.natCast_mod, Int.toNat_natCast,
      Nat.dvd_iff_mod_eq_zero]
  have hrem : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (z : ℝ)) →
      (d : ℝ) < (z : ℝ) ^ 2 →
      let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
      |((K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card : ℝ) -
        (Y : ℝ) * ν / (d : ℝ)| ≤ ν := by
    intro d hd _ _
    have hν : (∏ p ∈ d.primeFactors, ((bad p).card : ℝ)) = 1 := by simp [bad]
    dsimp only; rw [hν, mul_one]
    have hcard_eq : (K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p)).card =
        Y / d := by
      have hfil : K.filter (fun n => ∀ p ∈ d.primeFactors, (n % (p : ℤ)).toNat ∈ bad p) =
          ((Finset.Icc 1 Y).filter (fun m => d ∣ m)).image (fun m : ℕ => (m : ℤ)) := by
        ext n; simp only [K, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨m, hmI, rfl⟩, hall⟩
          exact ⟨m, ⟨hmI, (squarefree_dvd_iff_primeFactors hd).mp (fun p hp => (hmod_iff m p).mp (hall p hp))⟩, rfl⟩
        · rintro ⟨m, ⟨hmI, hdm⟩, rfl⟩
          exact ⟨⟨m, hmI, rfl⟩, fun p hp => (hmod_iff m p).mpr ((squarefree_dvd_iff_primeFactors hd).mpr hdm p hp)⟩
      rw [hfil, Finset.card_image_of_injective _ Nat.cast_injective,
        card_multiples_Icc Y d (Nat.pos_of_ne_zero hd.ne_zero)]
    rw [hcard_eq]
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
    have hle1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hlt2 : (Y : ℝ) / (d : ℝ) - 1 < ((Y / d : ℕ) : ℝ) := by
      have hnat : Y < (Y / d) * d + d := by
        have := Nat.div_add_mod Y d
        have := Nat.mod_lt Y (Nat.pos_of_ne_zero hd.ne_zero)
        linarith
      have hreal : (Y : ℝ) < ((Y / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hnat
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsieve := hS (z : ℝ) ((z : ℝ) ^ 2) (Y : ℝ) K bad hz2 hzD hYpos hbad hrem
  dsimp only at hsieve
  have hPeq : primesTo (z : ℝ) = Nat.primesLE z := by simp [primesTo]
  have hVeq : (∏ p ∈ primesTo (z : ℝ), (1 - ((bad p).card : ℝ) / (p : ℝ))) =
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := by
    rw [hPeq]; apply Finset.prod_congr rfl; intro p _; simp [bad, one_div]
  have hcard_sieve : (K.filter (fun n => ∀ p ∈ primesTo (z : ℝ), (n % (p : ℤ)).toNat ∉ bad p)).card =
      ((Finset.Icc 1 Y).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card := by
    have hfil : K.filter (fun n => ∀ p ∈ primesTo (z : ℝ), (n % (p : ℤ)).toNat ∉ bad p) =
        ((Finset.Icc 1 Y).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).image (fun m : ℕ => (m : ℤ)) := by
      ext n; simp only [K, Finset.mem_filter, Finset.mem_image, hPeq]
      constructor
      · rintro ⟨⟨m, hmI, rfl⟩, hall⟩
        exact ⟨m, ⟨hmI, fun p hp hpd => hall p hp ((hmod_iff m p).mpr hpd)⟩, rfl⟩
      · rintro ⟨m, ⟨hmI, hall⟩, rfl⟩
        exact ⟨⟨m, hmI, rfl⟩, fun p hp hmem => hall p hp ((hmod_iff m p).mp hmem)⟩
    rw [hfil, Finset.card_image_of_injective _ Nat.cast_injective]
  rw [hcard_sieve, hVeq] at hsieve
  set V := ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)
  have hVge : (z : ℝ)⁻¹ ≤ V := prod_one_sub_inv_ge_inv (by omega)
  have hYV : (z : ℝ) ^ 3 ≤ (Y : ℝ) * V := by
    have hY4 : (z : ℝ) ^ 4 ≤ (Y : ℝ) := by exact_mod_cast hY
    calc (z : ℝ) ^ 3 = (z : ℝ) ^ 4 * (z : ℝ)⁻¹ := by field_simp [(show (z : ℝ) ≠ 0 by linarith)]
      _ ≤ (Y : ℝ) * V := mul_le_mul hY4 hVge (by positivity) (by positivity)
  have hDlog : (z : ℝ) ^ 2 * log ((z : ℝ) ^ 2) ≤ (Y : ℝ) * V := by
    have hsq10 : 10 ≤ √(z : ℝ) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hsqsq : √(z : ℝ) * √(z : ℝ) = (z : ℝ) := mul_self_sqrt (by linarith)
    have hlogz : log (z : ℝ) ≤ 2 * √(z : ℝ) := by
      have h1 : log (z : ℝ) = 2 * log (√(z : ℝ)) := by rw [log_sqrt (by linarith)]; ring
      rw [h1]; linarith [log_le_self (by linarith : (0 : ℝ) ≤ √(z : ℝ))]
    have hlog2 : log ((z : ℝ) ^ 2) ≤ (z : ℝ) := by rw [log_pow]; norm_num; nlinarith
    exact (show (z : ℝ) ^ 2 * log ((z : ℝ) ^ 2) ≤ (z : ℝ) ^ 3 by nlinarith).trans hYV
  have hexp1 : exp (-(log ((z : ℝ) ^ 2) / log (z : ℝ))) ≤ 1 := by
    apply exp_le_one_iff.mpr
    have : 0 ≤ log ((z : ℝ) ^ 2) / log (z : ℝ) :=
      div_nonneg (log_nonneg (by nlinarith)) (log_nonneg (by linarith))
    linarith
  have hupper := (abs_le.mp hsieve).2
  have hYV_nonneg : 0 ≤ (Y : ℝ) * V := by nlinarith
  have h1 : (Y : ℝ) * V * exp (-(log ((z : ℝ) ^ 2) / log (z : ℝ))) ≤ (Y : ℝ) * V :=
    mul_le_of_le_one_right hYV_nonneg hexp1
  nlinarith

theorem smooth_tail_pieceA {C_S C₁ : ℝ} (hCS : 0 < C_S)
    (hSieve : ∀ z Y : ℕ, 100 ≤ z → z ^ 4 ≤ Y →
      (((Finset.Icc 1 Y).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ) ≤
        (1 + 2 * C_S) * (Y : ℝ) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)))
    {N z : ℕ} {T : ℝ} (hz100 : 100 ≤ z) (hTpos : 0 < T) (hNpos : (0 : ℝ) < (N : ℝ))
    (hratio : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ ((4 * log (z : ℝ))⁻¹ - 1))⁻¹) ≤ exp (2 * (1 + C₁))) :
    (((Finset.Icc 1 N).filter (fun n =>
        T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4)).card : ℝ) ≤
      (1 + 2 * C_S) * exp (2 * (1 + C₁)) * (N : ℝ) * exp (-(log T / log (z : ℝ) / 4)) := by
  have hz : 2 ≤ z := by omega
  have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < log (z : ℝ) := log_pos (by linarith)
  let σ : ℝ := (4 * log (z : ℝ))⁻¹
  let u : ℝ := log T / log (z : ℝ)
  have hTσ : T ^ (-σ) = exp (-(u / 4)) := by
    rw [rpow_def_of_pos hTpos]; congr 1; dsimp only [σ, u]; field_simp [hlogz_pos.ne']
  set V := ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)
  have hVnonneg : 0 ≤ V := le_trans (by positivity) (prod_one_sub_inv_ge_inv hz)
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (σ - 1)
  have h23 := (rankin_euler_product_ratio_le hz).1
  have heuler : ∑ d ∈ supportedOn (Nat.primesLE z) N, g d ≤
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
    have h1 := sum_supportedOn_le_euler_prod (Nat.primesLE z)
      (fun p hp => (Nat.mem_primesLE.mp hp).2) N g (by simp [g])
      (fun a b => by
        dsimp only [g]; by_cases ha : a = 0; · simp [ha]
        by_cases hb : b = 0; · simp [hb]
        simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.cast_mul]
        exact mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b))
      (fun n => by dsimp only [g]; split_ifs <;> positivity)
      (fun p hp => by simp only [g, (Nat.mem_primesLE.mp hp).2.ne_zero, ↓reduceIte]; linarith [h23 p hp])
    refine h1.trans_eq (Finset.prod_congr rfl fun p hp => ?_)
    simp [g, (Nat.mem_primesLE.mp hp).2.ne_zero]
  have hsumA := card_smooth_between_le_sum_sieved N z T ((N : ℝ) / (z : ℝ) ^ 4)
  have hstepA : ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter
        (fun d : ℕ => T < (d : ℝ) ∧ (d : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4),
      (((Finset.Icc 1 (N / d)).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ) ≤
      (1 + 2 * C_S) * V * (N : ℝ) * exp (-(u / 4)) * ∑ d ∈ supportedOn (Nat.primesLE z) N, g d := by
    calc ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter
            (fun d : ℕ => T < (d : ℝ) ∧ (d : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4),
          (((Finset.Icc 1 (N / d)).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ)
        ≤ ∑ d ∈ (supportedOn (Nat.primesLE z) N).filter
            (fun d : ℕ => T < (d : ℝ) ∧ (d : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4),
            (1 + 2 * C_S) * V * (N : ℝ) * T ^ (-σ) * g d := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hdS, hTd, hdN4⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1).1
          have hdpos : 0 < d := by omega
          have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
          have hz4_le : z ^ 4 ≤ N / d := by
            refine (Nat.le_div_iff_mul_le hdpos).mpr ?_
            have h1 : (d : ℝ) * (z : ℝ) ^ 4 ≤ (N : ℝ) :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < (z : ℝ) ^ 4)).mp hdN4
            have h2 : ((z ^ 4 * d : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
            exact_mod_cast h2
          have hs := hSieve z (N / d) hz100 hz4_le
          have hNd : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hpow : 1 ≤ T ^ (-σ) * (d : ℝ) ^ σ := by
            have hle : T ^ σ ≤ (d : ℝ) ^ σ := rpow_le_rpow hTpos.le hTd.le (by positivity)
            have h1 := mul_le_mul_of_nonneg_left hle (rpow_nonneg hTpos.le (-σ))
            rwa [← rpow_add hTpos, neg_add_cancel, rpow_zero] at h1
          have hgd : g d = (d : ℝ) ^ σ / (d : ℝ) := by
            simp only [g, hdpos.ne', ↓reduceIte, rpow_sub hdR, rpow_one]
          have hdiv_le : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) * T ^ (-σ) * g d := by
            rw [hgd]
            have h1 := mul_le_mul_of_nonneg_left hpow (div_nonneg hNpos.le hdR.le)
            calc (N : ℝ) / (d : ℝ) = (N : ℝ) / (d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (N : ℝ) / (d : ℝ) * (T ^ (-σ) * (d : ℝ) ^ σ) := h1
              _ = (N : ℝ) * T ^ (-σ) * ((d : ℝ) ^ σ / (d : ℝ)) := by ring
          calc (((Finset.Icc 1 (N / d)).filter (fun m => ∀ p ∈ Nat.primesLE z, ¬p ∣ m)).card : ℝ)
              ≤ (1 + 2 * C_S) * ((N / d : ℕ) : ℝ) * V := hs
            _ = (1 + 2 * C_S) * V * ((N / d : ℕ) : ℝ) := by ring
            _ ≤ (1 + 2 * C_S) * V * ((N : ℝ) / (d : ℝ)) := by gcongr
            _ ≤ (1 + 2 * C_S) * V * ((N : ℝ) * T ^ (-σ) * g d) := by gcongr
            _ = (1 + 2 * C_S) * V * (N : ℝ) * T ^ (-σ) * g d := by ring
      _ ≤ ∑ d ∈ supportedOn (Nat.primesLE z) N, (1 + 2 * C_S) * V * (N : ℝ) * T ^ (-σ) * g d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun d _ _ => by
              have hg0 : 0 ≤ g d := by dsimp only [g]; split_ifs <;> positivity
              exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hVnonneg) hNpos.le)
                (rpow_nonneg hTpos.le _)) hg0)
      _ = (1 + 2 * C_S) * V * (N : ℝ) * exp (-(u / 4)) * ∑ d ∈ supportedOn (Nat.primesLE z) N, g d := by
          rw [← Finset.mul_sum, hTσ]
  calc (((Finset.Icc 1 N).filter (fun n =>
        T < (smoothPart z n : ℝ) ∧ (smoothPart z n : ℝ) ≤ (N : ℝ) / (z : ℝ) ^ 4)).card : ℝ)
      ≤ (1 + 2 * C_S) * V * (N : ℝ) * exp (-(u / 4)) * ∑ d ∈ supportedOn (Nat.primesLE z) N, g d :=
        hsumA.trans hstepA
    _ ≤ (1 + 2 * C_S) * V * (N : ℝ) * exp (-(u / 4)) * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) := by
        gcongr
    _ = (1 + 2 * C_S) * (V * ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) * (N : ℝ) * exp (-(u / 4)) := by
        ring
    _ ≤ (1 + 2 * C_S) * exp (2 * (1 + C₁)) * (N : ℝ) * exp (-(u / 4)) := by gcongr

theorem smooth_tail_pieceB1 {C₁ : ℝ} {N z : ℕ} {T : ℝ}
    (hz100 : 100 ≤ z) (hTpos : 0 < T) (hTN : T ≤ (N : ℝ))
    (hlogN_ge : 40000 ≤ log (N : ℝ)) (hB1 : (z : ℝ) < (log (N : ℝ)) ^ (5 / 4 : ℝ))
    (hratio : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ ((4 * log (z : ℝ))⁻¹ - 1))⁻¹) ≤ exp (2 * (1 + C₁))) :
    (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ) ≤
      exp 1 * exp (2 * (1 + C₁)) * (N : ℝ) * exp (-(log T / log (z : ℝ) / 8)) := by
  have hz : 2 ≤ z := by omega
  have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < log (z : ℝ) := log_pos (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hTpos hTN
  let σ : ℝ := (4 * log (z : ℝ))⁻¹
  have hnr := smooth_tail_naive_rankin (N := N) (z := z) (T := (N : ℝ) / (z : ℝ) ^ 4)
    hz (div_pos hNpos (by positivity))
  dsimp only at hnr
  have hT'pow : ((N : ℝ) / (z : ℝ) ^ 4) ^ (-σ) = exp 1 * exp (-(log (N : ℝ) / (4 * log (z : ℝ)))) := by
    rw [rpow_def_of_pos (div_pos hNpos (by positivity)), log_div hNpos.ne' (by positivity),
      log_pow, ← exp_add]
    congr 1; dsimp only [σ]; field_simp [hlogz_pos.ne']; ring
  have heuler_z : (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ (z : ℝ) * exp (2 * (1 + C₁)) := by
    have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹ :=
      Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [(rankin_euler_product_ratio_le hz).1 p hp])
    have h1 : (z : ℝ)⁻¹ * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ exp (2 * (1 + C₁)) :=
      (mul_le_mul_of_nonneg_right (prod_one_sub_inv_ge_inv hz) hP0).trans hratio
    calc (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹)
        = (z : ℝ) * ((z : ℝ)⁻¹ * (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (σ - 1))⁻¹)) := by
          field_simp [(show (z : ℝ) ≠ 0 by linarith)]
      _ ≤ (z : ℝ) * exp (2 * (1 + C₁)) := by gcongr
  have h8logz2 : 8 * (log (z : ℝ)) ^ 2 ≤ log (N : ℝ) := by
    set L := log (N : ℝ)
    have hLpos : 0 < L := by linarith
    have hlogz_lt : log (z : ℝ) ≤ (5 / 4) * log L := by
      have h1 := log_le_log (by linarith) hB1.le
      rwa [log_rpow hLpos] at h1
    have hlogL_le : log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
      have h1 : log L = 4 * log (L ^ (1 / 4 : ℝ)) := by rw [log_rpow hLpos]; ring
      rw [h1]; linarith [log_le_self (rpow_nonneg hLpos.le (1 / 4 : ℝ))]
    have hsqL : 200 ≤ √L := (Real.le_sqrt (by norm_num) hLpos.le).mpr (by linarith)
    have hL4sq : (L ^ (1 / 4 : ℝ)) ^ 2 = √L := by
      rw [← rpow_natCast, ← rpow_mul hLpos.le, sqrt_eq_rpow]; norm_num
    have hsqsq : √L * √L = L := mul_self_sqrt hLpos.le
    have hlogz5 : log (z : ℝ) ≤ 5 * L ^ (1 / 4 : ℝ) := by linarith
    have hsq : (log (z : ℝ)) ^ 2 ≤ 25 * √L := by
      calc (log (z : ℝ)) ^ 2 ≤ (5 * L ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlogz_pos.le hlogz5 2
        _ = 25 * (L ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ = 25 * √L := by rw [hL4sq]
    nlinarith
  have habsorb : (z : ℝ) * exp (-(log (N : ℝ) / (4 * log (z : ℝ)))) ≤ exp (-(log T / log (z : ℝ) / 8)) := by
    have hzexp : (z : ℝ) * exp (-(log (N : ℝ) / (4 * log (z : ℝ)))) =
        exp (log (z : ℝ) + -(log (N : ℝ) / (4 * log (z : ℝ)))) := by
      rw [exp_add, exp_log (by linarith)]
    rw [hzexp, exp_le_exp]
    have h1 : log (z : ℝ) ≤ log (N : ℝ) / (8 * log (z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : log (z : ℝ) * (8 * log (z : ℝ)) = 8 * (log (z : ℝ)) ^ 2 := by ring
      linarith
    have h2 : log T / log (z : ℝ) / 8 ≤ log (N : ℝ) / (8 * log (z : ℝ)) := by
      rw [div_div, mul_comm (log (z : ℝ)) 8]
      exact div_le_div_of_nonneg_right (log_le_log hTpos hTN) (by positivity)
    have h3 : log (N : ℝ) / (4 * log (z : ℝ)) = 2 * (log (N : ℝ) / (8 * log (z : ℝ))) := by ring
    linarith
  rw [hT'pow] at hnr
  calc (((Finset.Icc 1 N).filter (fun n => (N : ℝ) / (z : ℝ) ^ 4 < (smoothPart z n : ℝ))).card : ℝ)
      ≤ (N : ℝ) * (exp 1 * exp (-(log (N : ℝ) / (4 * log (z : ℝ))))) *
          ((z : ℝ) * exp (2 * (1 + C₁))) :=
        hnr.trans (mul_le_mul_of_nonneg_left heuler_z (by positivity))
    _ = exp 1 * exp (2 * (1 + C₁)) * (N : ℝ) *
          ((z : ℝ) * exp (-(log (N : ℝ) / (4 * log (z : ℝ))))) := by ring
    _ ≤ exp 1 * exp (2 * (1 + C₁)) * (N : ℝ) * exp (-(log T / log (z : ℝ) / 8)) := by gcongr

end
end AllScalesEPSElliott
