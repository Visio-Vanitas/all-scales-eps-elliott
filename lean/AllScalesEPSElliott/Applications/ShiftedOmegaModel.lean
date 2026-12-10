import AllScalesEPSElliott.Applications.ShiftedOmegaHelpers
import AllScalesEPSElliott.Assembly.GaussianPrefix
import AllScalesEPSElliott.Community.DischargedInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Model-side ingredients for the all-scales moving-shift & arithmetic-progression
local limit theorem for `ω(n + h) - ω(n)`:
1. `omega_shifted_split`: exact cancellation of primes `p ∣ h, p ∤ l`, deterministic
   shift `omegaAPShift l h b` from `p ∣ l`, and large-prime remainder `≤ log (3N) / log z`.
2. `shifted_omega_model_llt`: uniform independent-model LLT on `shiftedPrimes z l h`
   for moving `1 ≤ h ≤ exp (c_h * √(log log N))` with error `O_l(1 / U)`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- Count of `n ∈ [1, X]` with `n ≡ b [ZMOD l]` and `ω(n + h) - ω(n) = m`. -/
def countDiffOmegaAPShift (X : ℝ) (h l : ℕ) (b : ℤ) (m : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ (omega (n + h) : ℤ) - omega n = m).card

/-- Deterministic AP shift contribution of primes `p ∣ l` to `ω(n + h) - ω(n)`. -/
def omegaAPShift (l h : ℕ) (b : ℤ) : ℤ :=
  ((l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b + h).card : ℤ) -
    (l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b).card

/-- Pointwise decomposition of `ω(n + h) - ω(n)` into the deterministic `p ∣ l` shift,
the exact `shiftedPrimes z l h` sign sum, and the large-prime error `≤ log (3N) / log z`. -/
theorem omega_shifted_split {N z l h n : ℕ} {b : ℤ} (_hN : 1 ≤ N) (hz : 2 ≤ z)
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hhN : h ≤ N) (hnlo : N ≤ n) (hnhi : n < 2 * N)
    (hnb : (n : ℤ) ≡ b [ZMOD (l : ℤ)]) :
    let P := shiftedPrimes z l h
    let S := ∑ p : P, intSign (pairValuation (smoothPartOn P n) (smoothPartOn P (n + h)) p)
    |(((omega (n + h) : ℤ) - omega n - omegaAPShift l h b : ℤ) : ℝ) - (S : ℝ)| ≤
      log (3 * N) / log z := by
  intro P S
  have hn0 : 0 < n := by omega
  have hnh0 : 0 < n + h := by omega
  have hpart (m : ℕ) :
      m.primeFactors.card =
        (m.primeFactors ∩ P).card + (m.primeFactors.filter (· ∣ l)).card +
        (m.primeFactors.filter fun p => ¬ p ∣ l ∧ p ∣ h).card +
        (m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card := by
    have hu : m.primeFactors =
        ((m.primeFactors ∩ P) ∪ (m.primeFactors.filter (· ∣ l))) ∪
        ((m.primeFactors.filter fun p => ¬ p ∣ l ∧ p ∣ h) ∪
         (m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h)) := by
      ext p; simp only [mem_union, mem_inter, mem_filter, P, shiftedPrimes, Nat.mem_primesLE]
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        by_cases h1 : p ∣ l
        · left; right; exact ⟨hp, h1⟩
        · by_cases h2 : p ∣ h
          · right; left; exact ⟨hp, h1, h2⟩
          · have hnd : ¬ p ∣ l * h := fun hd => (hpr.dvd_mul.mp hd).elim h1 h2
            by_cases h3 : p ≤ z
            · left; left; exact ⟨hp, ⟨h3, hpr⟩, hnd⟩
            · right; right; exact ⟨hp, by omega, hnd⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    have hd1 : Disjoint (m.primeFactors ∩ P) (m.primeFactors.filter (· ∣ l)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp (mem_inter.mp h1).2).2 (dvd_mul_of_dvd_left (mem_filter.mp h2).2 h)
    have hd2 : Disjoint (m.primeFactors.filter fun p => ¬ p ∣ l ∧ p ∣ h)
        (m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp h2).2.2 (dvd_mul_of_dvd_right (mem_filter.mp h1).2.2 l)
    have hd3 : Disjoint ((m.primeFactors ∩ P) ∪ (m.primeFactors.filter (· ∣ l)))
        ((m.primeFactors.filter fun p => ¬ p ∣ l ∧ p ∣ h) ∪
         (m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h)) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact Finset.disjoint_left.mpr fun p h1 h2 =>
          (mem_filter.mp (mem_inter.mp h1).2).2 (dvd_mul_of_dvd_right (mem_filter.mp h2).2.2 l)
      · exact Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Nat.mem_primesLE.mp (mem_filter.mp (mem_inter.mp h1).2).1).1
          have := (mem_filter.mp h2).2.1; omega
      · exact Finset.disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
      · exact Finset.disjoint_left.mpr fun p h1 h2 =>
          (mem_filter.mp h2).2.2 (dvd_mul_of_dvd_left (mem_filter.mp h1).2 h)
    conv_lhs => rw [hu]
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd1, card_union_of_disjoint hd2]; omega
  have hS_eq : S = (((n + h).primeFactors ∩ P).card : ℤ) - ((n.primeFactors ∩ P).card : ℤ) := by
    dsimp [S]
    rw [Finset.sum_attach P (fun p => intSign (pairValuation (smoothPartOn P n) (smoothPartOn P (n + h)) p))]
    rw [Finset.sum_congr rfl fun p hp => intSign_pairValuation_eq_omega hn0 hp, Finset.sum_sub_distrib]
    have hcnt (m : ℕ) (hm : m ≠ 0) : (∑ p ∈ P, if p ∣ m then (1 : ℤ) else 0) = ((m.primeFactors ∩ P).card : ℤ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 1; apply congrArg Finset.card
      ext p; simp only [mem_filter, mem_inter, Nat.mem_primeFactors]; constructor
      · rintro ⟨hp, hd⟩; exact ⟨⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, hd, hm⟩, hp⟩
      · rintro ⟨⟨_, hd, _⟩, hp⟩; exact ⟨hp, hd⟩
    rw [hcnt (n + h) hnh0.ne', hcnt n hn0.ne']
  have hB1 : n.primeFactors.filter (· ∣ l) = l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b := by
    ext p; simp only [mem_filter, Nat.mem_primeFactors]; constructor
    · rintro ⟨⟨hpr, hpn, _⟩, hpl⟩
      refine ⟨⟨hpr, hpl, by omega⟩, ?_⟩
      have hmod : (n : ℤ) ≡ b [ZMOD (p : ℤ)] := hnb.of_dvd (Int.natCast_dvd_natCast.mpr hpl)
      exact (Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hpn))))
    · rintro ⟨⟨hpr, hpl, _⟩, hpb⟩
      refine ⟨⟨hpr, ?_, hn0.ne'⟩, hpl⟩
      have hmod : (n : ℤ) ≡ b [ZMOD (p : ℤ)] := hnb.of_dvd (Int.natCast_dvd_natCast.mpr hpl)
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hpb)))
  have hB2 : (n + h).primeFactors.filter (· ∣ l) = l.primeFactors.filter fun p : ℕ => (p : ℤ) ∣ b + h := by
    ext p; simp only [mem_filter, Nat.mem_primeFactors]; constructor
    · rintro ⟨⟨hpr, hpnh, _⟩, hpl⟩
      refine ⟨⟨hpr, hpl, by omega⟩, ?_⟩
      have hmod : ((n + h : ℕ) : ℤ) ≡ b + h [ZMOD (p : ℤ)] := by
        push_cast; exact (hnb.of_dvd (Int.natCast_dvd_natCast.mpr hpl)).add_right (h : ℤ)
      exact Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hpnh)))
    · rintro ⟨⟨hpr, hpl, _⟩, hpbh⟩
      refine ⟨⟨hpr, ?_, hnh0.ne'⟩, hpl⟩
      have hmod : ((n + h : ℕ) : ℤ) ≡ b + h [ZMOD (p : ℤ)] := by
        push_cast; exact (hnb.of_dvd (Int.natCast_dvd_natCast.mpr hpl)).add_right (h : ℤ)
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hpbh)))
  have hC : (n + h).primeFactors.filter (fun p => ¬ p ∣ l ∧ p ∣ h) =
      n.primeFactors.filter (fun p => ¬ p ∣ l ∧ p ∣ h) := by
    ext p; simp only [mem_filter, Nat.mem_primeFactors]; constructor
    · rintro ⟨⟨hpr, hpnh, _⟩, h1, h2⟩; exact ⟨⟨hpr, (Nat.dvd_add_left h2).mp hpnh, hn0.ne'⟩, h1, h2⟩
    · rintro ⟨⟨hpr, hpn, _⟩, h1, h2⟩; exact ⟨⟨hpr, dvd_add hpn h2, hnh0.ne'⟩, h1, h2⟩
  have hD_le (m : ℕ) (hm : 0 < m) (hm3 : m ≤ 3 * N) :
      ((m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card : ℝ) ≤ log (3 * N) / log z := by
    let Dm := m.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h
    have hpow : z ^ Dm.card ≤ m := by
      calc z ^ Dm.card = ∏ _p ∈ Dm, z := by simp
        _ ≤ ∏ p ∈ Dm, p := Finset.prod_le_prod fun p hp => (mem_filter.mp hp).2.1.le
        _ ≤ ∏ p ∈ m.primeFactors, p := Nat.le_of_dvd
            (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
            (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
    have hcast : ((z : ℝ) ^ Dm.card) ≤ (3 * N : ℝ) := by exact_mod_cast (hpow.trans hm3)
    have hlg := log_le_log (by positivity) hcast
    rw [log_pow] at hlg; exact (le_div_iff₀ hlogz).mpr hlg
  have h1 := hpart n; have h2 := hpart (n + h)
  have hdiff : ((omega (n + h) : ℤ) - omega n - omegaAPShift l h b) - S =
      (((n + h).primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card : ℤ) -
        ((n.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card : ℤ) := by
    unfold omega omegaAPShift; rw [hS_eq, h1, h2, hB1, hB2, hC]; push_cast; ring
  have hreal : (((omega (n + h) : ℤ) - omega n - omegaAPShift l h b : ℤ) : ℝ) - (S : ℝ) =
      (((n + h).primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card : ℝ) -
        ((n.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card : ℝ) := by
    exact_mod_cast hdiff
  rw [hreal, abs_le]
  have hd1 := hD_le n hn0 (by omega); have hd2 := hD_le (n + h) hnh0 (by omega)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((n + h).primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card,
    Nat.cast_nonneg (α := ℝ) (n.primeFactors.filter fun p => z < p ∧ ¬ p ∣ l * h).card]

/-- The low-prime cutoff `z(N) = ⌊N ^ (1 / (log log N)^{1/8})⌋₊` tends to `+∞`. -/
theorem lowPrimeZ_tendsto_atTop :
    Tendsto (fun N : ℕ => ((⌊(N : ℝ) ^ (1 / (log (log N) ^ (1 / 16 : ℝ)) ^ 2 : ℝ)⌋₊ : ℕ) : ℝ)) atTop atTop := by
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  refine tendsto_atTop_mono' atTop ?_ (tendsto_log_atTop.comp hnat)
  filter_upwards [eventually_ge_atTop (16 : ℕ), hut.eventually_ge_atTop 16,
    ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).comp hut).eventually_ge_atTop 4]
    with N hN hU hexp
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  change (log (N : ℝ)) ≤ (⌊(N : ℝ) ^ (1 / (log (log N) ^ (1 / 16 : ℝ)) ^ 2 : ℝ)⌋₊ : ℝ)
  let U := log (log N); let v := U ^ (1 / 16 : ℝ)
  have hUpos : 0 < U := by change 16 ≤ U at hU; linarith
  have hvsq : v ^ 2 = U ^ (1 / 8 : ℝ) := by dsimp [v]; rw [← rpow_mul_natCast hUpos.le]; norm_num
  have h1 : log (log (N : ℝ)) + 1 ≤ (1 / v ^ 2) * log N := by
    have hlogN : log (N : ℝ) = exp U := (exp_log (log_pos hN1)).symm
    change 4 ≤ exp (1 / 2 * U) / U ^ (1 : ℝ) at hexp
    rw [rpow_one, le_div_iff₀ hUpos] at hexp
    rw [hlogN, log_exp, hvsq, one_div_mul_eq_div, le_div_iff₀ (rpow_pos_of_pos hUpos _)]
    have hU16 : 16 ≤ U := hU
    have hpow : U ^ (1 / 8 : ℝ) ≤ U := rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hsq1 : (U + 1) * U ^ (1 / 8 : ℝ) ≤ 4 * U * U := by nlinarith [hpow, hU16]
    have hsq2 : 4 * U * U ≤ exp U := by
      have h4 : (4 * U) * (4 * U) ≤ exp (1 / 2 * U) * exp (1 / 2 * U) :=
        mul_le_mul hexp hexp (by positivity) (exp_pos _).le
      rw [← exp_add, show 1 / 2 * U + 1 / 2 * U = U by ring] at h4; linarith [sq_nonneg U]
    linarith
  have hfl : (log N : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) - 1 := by
    have hpos : 0 < log N := log_pos hN1
    have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog1 : 1 ≤ log N := le_of_lt ((lt_log_iff_exp_lt (zero_lt_one.trans hN1)).mpr (by linarith [exp_one_lt_three]))
    have h2 : log (log N + 1) ≤ log N * (1 / v ^ 2) := by
      have hadd : log (log N + 1) ≤ log (2 * log N) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) hpos.ne'] at hadd
      linarith [log_two_lt_d9]
    have hexp2 := exp_le_exp.mpr h2
    rw [exp_log (by linarith), ← rpow_def_of_pos (zero_lt_one.trans hN1)] at hexp2; linarith
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))]

/-- Uniform model local limit theorem on `shiftedPrimes z l h` for moving `h ≤ exp(ch √U)`. -/
theorem shifted_omega_model_llt (hM : MertensInput) (l : ℕ) (hl : 1 ≤ l) {ch : ℝ} (hch : 0 < ch) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let v := U ^ (1 / 16 : ℝ); let z := ⌊(N : ℝ) ^ (1 / v ^ 2 : ℝ)⌋₊
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ exp (ch * sqrt U) → ∀ m : ℤ,
        let P := shiftedPrimes z l h
        |(primeModelSum .distinct (fun p : P => (p : ℕ))).real {m} - latticeGaussianMass U m| ≤ B / U := by
  obtain ⟨Kllt, hKllt, hllt⟩ := prime_model_llt_all_primes
  obtain ⟨M₀, Bm, hBm, hmert⟩ := hM.estimate
  let Cgap : ℝ := |M₀| + Bm + 20 + log (l : ℝ) + ch
  have hCgap_nn : 0 ≤ Cgap := by
    have : 0 ≤ log (l : ℝ) := log_nonneg (by exact_mod_cast hl)
    dsimp [Cgap]; linarith [abs_nonneg M₀, hBm]
  refine ⟨4 * Kllt + 24 * (Cgap + 4) + 1, by positivity, ?_⟩
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hlogU_div : Tendsto (fun u : ℝ => u / (log u + Cgap + 4)) atTop atTop := by
    have ht : Tendsto (fun u : ℝ => u / log u) atTop atTop := by
      refine ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) 1 one_pos).comp tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      simp [exp_log (zero_lt_one.trans hu)]
    refine tendsto_atTop_mono' atTop ?_ (ht.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop (max 1 (Cgap + 4)), eventually_gt_atTop (1 : ℝ)] with u hu h1
    have hl1 : 1 ≤ log u := (le_max_left ..).trans hu
    have hl2 : Cgap + 4 ≤ log u := (le_max_right ..).trans hu
    rw [div_div]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hsqrt_div : Tendsto (fun u : ℝ => (log u + Cgap + 4) / sqrt u) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => log u / sqrt u) atTop (nhds 0) := by
      have ht := tendsto_inv_atTop_zero.comp ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).comp tendsto_log_atTop)
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      dsimp [Function.comp_def]
      rw [rpow_one, inv_div, sqrt_eq_rpow, rpow_def_of_pos hu0, mul_comm (log u)]
    have h2 : Tendsto (fun u : ℝ => (Cgap + 4) / sqrt u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun u => by ring
  filter_upwards [lowPrimeZ_tendsto_atTop.eventually hmert,
    lowPrimeZ_tendsto_atTop.eventually_ge_atTop 2,
    hut.eventually_ge_atTop (max 16 (4 * (Cgap + 4))),
    (hlogU_div.comp hut).eventually_ge_atTop 4,
    (hsqrt_div.comp hut).eventually (Metric.ball_mem_nhds 0 one_pos),
    eventually_ge_atTop (16 : ℕ)] with N hmz hz2_r hU hUdiv hrt hN
  intro U v z h hh hhB m P
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hU16 : 16 ≤ U := (le_max_left ..).trans hU
  have hUpos : 0 < U := by linarith
  have hz2 : 2 ≤ z := by exact_mod_cast hz2_r
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz1 : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hlogz_pos : 0 < log z := log_pos hz1
  have hZpos : 0 < (N : ℝ) ^ (1 / v ^ 2 : ℝ) := rpow_pos_of_pos hN0 _
  have hz_hi : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := Nat.floor_le hZpos.le
  have hz_lo : (N : ℝ) ^ (1 / v ^ 2 : ℝ) / 2 ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))
    have hz2r : (2 : ℝ) ≤ z := by exact_mod_cast hz2
    linarith
  have hlogz_hi : log z ≤ log N / v ^ 2 := by
    have := log_le_log hzpos hz_hi; rw [log_rpow hN0] at this; linarith [show 1 / v ^ 2 * log N = log N / v ^ 2 by ring]
  have hlogz_lo : log N / v ^ 2 - log 2 ≤ log z := by
    have := log_le_log (by positivity) hz_lo
    rw [log_div hZpos.ne' (by norm_num), log_rpow hN0] at this
    linarith [show 1 / v ^ 2 * log N = log N / v ^ 2 by ring]
  have hvsq : v ^ 2 = U ^ (1 / 8 : ℝ) := by dsimp [v]; rw [← rpow_mul_natCast hUpos.le]; norm_num
  have hlogN : log N = exp U := (exp_log (log_pos hN1)).symm
  have hllz : |log (log z) - U| ≤ log U + 2 := by
    have hhi : log (log z) ≤ U := by
      have : log z ≤ log N := hlogz_hi.trans (div_le_self (log_pos hN1).le (by
        rw [hvsq]; exact one_le_rpow (by linarith) (by norm_num)))
      exact log_le_log hlogz_pos this
    have hhalf : log N / (2 * v ^ 2) ≤ log z := by
      have he : 4 ≤ log N / v ^ 2 := by
        rw [hlogN, hvsq, le_div_iff₀ (rpow_pos_of_pos hUpos _)]
        have h1 : U ^ (1 / 8 : ℝ) ≤ U := rpow_le_self_of_one_le (by linarith) (by norm_num)
        have hp4 : (U / 4) ^ 4 ≤ exp U := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ U / 4) (by linarith [add_one_le_exp (U / 4)] : U / 4 ≤ exp (U / 4)) 4
          rwa [← exp_nat_mul, show (4 : ℕ) * (U / 4) = U by push_cast; ring] at this
        nlinarith [sq_nonneg (U - 16)]
      have h2x : log N / (2 * v ^ 2) = (log N / v ^ 2) / 2 := by ring
      linarith [log_two_lt_d9, hlogz_lo, he, h2x]
    have hlo : U - log U - 2 ≤ log (log z) := by
      have h1 := log_le_log (div_pos (log_pos hN1) (by positivity)) hhalf
      rw [log_div (log_pos hN1).ne' (by positivity), log_mul (by norm_num) (by positivity), hvsq,
        log_rpow hUpos] at h1
      have hlu : 0 ≤ log U := log_nonneg (by linarith)
      linarith [log_two_lt_d9]
    rw [abs_le]; constructor <;> linarith
  have hPsub : goodModelPrimes P ⊆ Nat.primesLE z := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hV_diff : |primeMass (Nat.primesLE z) - ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹| ≤
      4 + (log (log (l * h : ℕ) + 2) + 3) := by
    have hsplit : primeMass (Nat.primesLE z) - ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹ =
        ∑ p ∈ Nat.primesLE z \ goodModelPrimes P, (p : ℝ)⁻¹ := by
      unfold primeMass; rw [← sum_sdiff hPsub]; ring
    rw [hsplit, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
    have hsub : Nat.primesLE z \ goodModelPrimes P ⊆
        (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∪ (l * h).primeFactors := by
      intro p hp; obtain ⟨hpz, hnp⟩ := mem_sdiff.mp hp
      rw [mem_union]
      by_cases h3 : 3 < p
      · right; have hdiv : p ∣ l * h := by
          by_contra hnd; exact hnp (mem_filter.mpr ⟨mem_filter.mpr ⟨hpz, hnd⟩, h3⟩)
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpz, hdiv, by positivity⟩
      · left; exact mem_filter.mpr ⟨hpz, h3⟩
    have hsm1 : (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p), (p : ℝ)⁻¹) ≤ 4 := by
      have hs : (Nat.primesLE z).filter (fun p => ¬ 3 < p) ⊆ Finset.range 4 := fun p hp => by
        rw [mem_range]; have := (mem_filter.mp hp).2; omega
      exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans (by norm_num [Finset.sum_range_succ])
    have hun : (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∪ (l * h).primeFactors, (p : ℝ)⁻¹) ≤
        (∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p), (p : ℝ)⁻¹) +
          ∑ p ∈ (l * h).primeFactors, (p : ℝ)⁻¹ := by
      have := Finset.sum_union_inter (s₁ := (Nat.primesLE z).filter (fun p => ¬ 3 < p))
        (s₂ := (l * h).primeFactors) (f := fun p : ℕ => (p : ℝ)⁻¹)
      have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE z).filter (fun p => ¬ 3 < p) ∩ (l * h).primeFactors, (p : ℝ)⁻¹ :=
        sum_nonneg fun _ _ => by positivity
      linarith
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (hun.trans (add_le_add hsm1 (reciprocal_primeFactors_sum_le (by nlinarith [hl, hh]))))
  have hloglh : log (log (l * h : ℕ) + 2) ≤ log U + log (l : ℝ) + ch + 2 := by
    have h1 : log ((l * h : ℕ) : ℝ) ≤ log (l : ℝ) + ch * sqrt U := by
      push_cast; rw [log_mul (by positivity) (by positivity)]
      have h2 := log_le_log (by positivity) hhB; rw [log_exp] at h2; linarith
    have hle : log ((l * h : ℕ) : ℝ) + 2 ≤ (l : ℝ) * (exp ch * U) * 4 := by
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hll : log (l : ℝ) ≤ (l : ℝ) := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hrt : sqrt U ≤ U := sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have hch1 : ch ≤ exp ch := (add_one_le_exp ch).trans' (by linarith)
      have hchU : ch * sqrt U ≤ exp ch * U := mul_le_mul hch1 hrt (sqrt_nonneg U) (exp_pos ch).le
      have he1 : 1 ≤ exp ch := one_le_exp hch.le
      have heU1 : 1 ≤ exp ch * U := one_le_mul_of_one_le_of_one_le he1 (by linarith only [hU16])
      have hA : (l : ℝ) ≤ (l : ℝ) * (exp ch * U) := le_mul_of_one_le_right (by positivity) heU1
      have hB : exp ch * U ≤ (l : ℝ) * (exp ch * U) := le_mul_of_one_le_left (by positivity) hl1
      have hC : 1 ≤ (l : ℝ) * (exp ch * U) := hl1.trans hA
      linarith only [h1, hll, hchU, hA, hB, hC]
    have h2 := log_le_log (by positivity : 0 < log ((l * h : ℕ) : ℝ) + 2) hle
    rw [log_mul (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
      log_mul (exp_pos ch).ne' hUpos.ne', log_exp] at h2
    have h4 : log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]; linarith only [log_two_lt_d9]
    linarith only [h2, h4]
  let V := ∑ p ∈ goodModelPrimes P, (p : ℝ)⁻¹
  have hVU : |V - U| ≤ 2 * log U + Cgap + 4 := by
    have hzlog1 : 1 ≤ log z := by
      have hlu : log U ≤ U / 2 := by
        have hlt := Real.log_le_sub_one_of_pos (show 0 < U / 2 by linarith only [hU16])
        rw [log_div hUpos.ne' (by norm_num)] at hlt; linarith only [hlt, log_two_lt_d9]
      have h1 : 1 ≤ log (log z) := by linarith only [hU16, hlu, (abs_le.mp hllz).1]
      have h2 := exp_le_exp.mpr h1; rw [exp_log hlogz_pos] at h2
      linarith only [h2, add_one_le_exp (1 : ℝ)]
    have hm1 : |primeMass (Nat.primesLE z) - (log (log z) + M₀)| ≤ Bm := by
      have hm' : |primeMass (Nat.primesLE z) - log (log z) - M₀| ≤ Bm / log z := by
        rw [show Nat.primesLE z = primesTo (z : ℝ) by unfold primesTo; rw [Nat.floor_natCast]]
        exact hmz
      rw [sub_sub] at hm'
      exact hm'.trans (div_le_self hBm.le hzlog1)
    have ht1 : |primeMass (Nat.primesLE z) - U| ≤ |M₀| + Bm + log U + 2 := by
      have hadd : |log (log z) + M₀ - U| ≤ |log (log z) - U| + |M₀| := by
        rw [show log (log z) + M₀ - U = (log (log z) - U) + M₀ by ring]; exact abs_add_le ..
      linarith only [abs_sub_le (primeMass (Nat.primesLE z)) (log (log z) + M₀) U, hm1, hadd, hllz]
    have htri := abs_sub_le V (primeMass (Nat.primesLE z)) U
    rw [abs_sub_comm V (primeMass (Nat.primesLE z))] at htri
    dsimp [Cgap]
    linarith only [htri, ht1, hV_diff, hloglh]
  have hVhalf : U / 2 ≤ V := by
    have hlu0 : 0 ≤ log U := log_nonneg (by linarith only [hU16])
    have hpos : 0 < log U + Cgap + 4 := by linarith only [hlu0, hCgap_nn]
    change 4 ≤ U / (log U + Cgap + 4) at hUdiv
    have h4 := (le_div_iff₀ hpos).mp hUdiv
    linarith only [h4, (abs_le.mp hVU).1, hlu0, hCgap_nn]
  have hVpos : 0 < V := by linarith only [hU16, hVhalf]
  have hsV : 0 < sqrt V := sqrt_pos.mpr hVpos
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hmod := hllt .distinct P hPprime hsV (sq_sqrt hVpos.le).symm m
  have hgV : 1 / (sqrt V * (2 * sqrt π)) * exp (-((m : ℝ) / sqrt V) ^ 2 / 4) = latticeGaussianMass V m := by
    rw [latticeGaussianMass, sqrt_mul pi_nonneg, div_pow, sq_sqrt hVpos.le]
    have he : -((m : ℝ) ^ 2 / V) / 4 = -((m : ℝ) ^ 2) / (4 * V) := by ring
    rw [he]; ring
  rw [hgV] at hmod
  have hvar := gaussian_variance_error hUpos hVhalf m
  have hV3 : (sqrt U) ^ 3 / 4 ≤ (sqrt V) ^ 3 := by
    have h2 : (sqrt (U / 2)) ^ 3 ≤ (sqrt V) ^ 3 := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hVhalf) 3
    have hsq2_eq : (sqrt (U / 2)) ^ 3 = (sqrt U) ^ 3 / (2 * sqrt 2) := by
      rw [sqrt_div hUpos.le, div_pow, show (sqrt 2) ^ 3 = 2 * sqrt 2 by rw [pow_succ, pow_two, mul_self_sqrt (by norm_num)]]
    have hsq2 : sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2le : 2 * sqrt 2 ≤ 4 := by linarith only [hsq2]
    rw [hsq2_eq] at h2
    exact (div_le_div_of_nonneg_left (pow_nonneg (sqrt_nonneg U) 3) (by positivity) h2le).trans h2
  have h1 : Kllt / (sqrt V) ^ 3 ≤ 4 * Kllt / U := by
    have hUle3 : U ≤ (sqrt U) ^ 3 := by
      rw [show (sqrt U) ^ 3 = U * sqrt U by rw [pow_succ, pow_two, mul_self_sqrt hUpos.le]]
      exact le_mul_of_one_le_right hUpos.le (Real.one_le_sqrt.mpr (by linarith only [hU16]))
    calc Kllt / (sqrt V) ^ 3 ≤ Kllt / ((sqrt U) ^ 3 / 4) := div_le_div_of_nonneg_left hKllt (by positivity) hV3
      _ = 4 * Kllt / (sqrt U) ^ 3 := by ring
      _ ≤ 4 * Kllt / U := div_le_div_of_nonneg_left (by positivity) hUpos hUle3
  have h2 : 12 * |V - U| / (sqrt U) ^ 3 ≤ 24 * (Cgap + 4) / U := by
    change dist ((log U + Cgap + 4) / sqrt U) 0 < 1 at hrt
    have hball : |(log U + Cgap + 4) / sqrt U| < 1 := by rwa [Real.dist_eq, sub_zero] at hrt
    have hlu0 : 0 ≤ log U := log_nonneg (by linarith only [hU16])
    have hpos : 0 ≤ log U + Cgap + 4 := by linarith only [hlu0, hCgap_nn]
    have hle_rt : log U + Cgap + 4 ≤ sqrt U := (div_le_one (sqrt_pos.mpr hUpos)).mp
      ((abs_of_nonneg (div_nonneg hpos (sqrt_nonneg U))).symm ▸ hball.le)
    have hVU2 : |V - U| ≤ 2 * (log U + Cgap + 4) := by linarith only [hVU, hpos, hlu0, hCgap_nn]
    rw [show (sqrt U) ^ 3 = U * sqrt U by rw [pow_succ, pow_two, mul_self_sqrt hUpos.le]]
    calc 12 * |V - U| / (U * sqrt U)
        ≤ 12 * (2 * sqrt U) / (U * sqrt U) := by gcongr; linarith only [hVU2, hle_rt]
      _ = 24 / U := by field_simp [(sqrt_pos.mpr hUpos).ne']; norm_num
      _ ≤ 24 * (Cgap + 4) / U := by gcongr; linarith only [hCgap_nn]
  have htot := (abs_sub_le _ (latticeGaussianMass V m) _).trans (add_le_add hmod hvar)
  dsimp only [gaussianDensity] at htot
  have hadd : 4 * Kllt / U + 24 * (Cgap + 4) / U ≤ (4 * Kllt + 24 * (Cgap + 4) + 1) / U := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only []) hUpos.le
  linarith only [htot, h1, h2, hadd]

end
end AllScalesEPSElliott
