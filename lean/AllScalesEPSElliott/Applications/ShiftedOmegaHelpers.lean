import AllScalesEPSElliott.Assembly.DyadicToPrefix
import AllScalesEPSElliott.LowFrequency.PrimeModelLocalLimit
import AllScalesEPSElliott.LowFrequency.SmoothedModel
import AllScalesEPSElliott.Applications.ShiftedSmoothPairTransfer
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Reusable analytic and probabilistic helpers for all-scales two-point local limit theorems:
1. `pred_prefix_of_dyadic_generic`: generic dyadic-to-prefix transfer for any predicate family
   with outer/inner parameter admissibility and arbitrary `U^{-α}` error rate (used for
   moving-shift/AP `ω`, `Ω`, shifted/AP `d_k`, and 2D joint Erdős–Kac LLT).
2. `reciprocal_primeFactors_sum_le`: elementary bound `∑_{p ∣ k} 1/p ≤ log (log k + 2) + 3`.
3. `latticeGaussianMass_shift_lipschitz`: `|G_U(m - Δ) - G_U(m)| ≤ |Δ| / U`.
4. `independentJumpLaw_map_sign_sum`: pushing `independentJumpLaw .total` forward by the
   coordinatewise sign sum yields `primeModelSum .distinct`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- Strict prefix count of integers in `[1, x)` satisfying `P`. -/
private def strictPredPrefix (P : ℕ → Prop) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n : ℕ => (n : ℝ) < x ∧ P n

/-- Real dyadic count of integers in `[x, 2x)` satisfying `P`. -/
private def realDyadicPredCount (P : ℕ → Prop) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊2 * x⌋₊).filter fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ P n).card

private theorem pred_count_of_dyadic {X D E : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E) (P : ℕ → Prop)
    (h : ∀ x ∈ Set.Icc (sqrt X / 2) (X / 2), |(realDyadicPredCount P x : ℝ) - x * D| ≤ x * E) :
    |(((Icc 1 ⌊X⌋₊).filter P).card : ℝ) - X * D| ≤ 1 + (X * E + sqrt X * (1 + |D|)) := by
  let F (x : ℝ) : ℝ := ((strictPredPrefix P x).card : ℝ)
  have hFb (y : ℝ) (hy : 0 ≤ y) : |F y| ≤ y := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hc : (strictPredPrefix P y).card ≤ ⌊y⌋₊ := (card_le_card (filter_subset ..)).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hy)
  have hFdiff (x : ℝ) (hx : 0 ≤ x) : F (2 * x) - F x = (realDyadicPredCount P x : ℝ) := by
    have hsub : strictPredPrefix P x ⊆ strictPredPrefix P (2 * x) := by
      intro n hn; obtain ⟨hI, hlt, hp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, Nat.le_floor (by linarith)⟩, by linarith, hp⟩
    have heq : strictPredPrefix P (2 * x) \ strictPredPrefix P x =
        (Icc 1 ⌊2 * x⌋₊).filter fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ P n := by
      ext n
      rw [Finset.mem_sdiff, strictPredPrefix, strictPredPrefix, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hlt, hp⟩, hnot⟩
        exact ⟨⟨h1, h2⟩, le_of_not_gt fun hh => hnot ⟨⟨h1, Nat.le_floor hh.le⟩, hh, hp⟩, hlt, hp⟩
      · rintro ⟨hI, hx', hlt, hp⟩
        exact ⟨⟨hI, hlt, hp⟩, fun h => (not_lt_of_ge hx') h.2.1⟩
    dsimp [F]; rw [realDyadicPredCount, ← heq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hend : |(((Icc 1 ⌊X⌋₊).filter P).card : ℝ) - F X| ≤ 1 := by
    let S := (Icc 1 ⌊X⌋₊).filter P
    have hs : strictPredPrefix P X ⊆ S := fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
    have hsub : S \ strictPredPrefix P X ⊆ {⌊X⌋₊} := by
      intro n hn; obtain ⟨hS, hnot⟩ := mem_sdiff.mp hn; obtain ⟨hI, hp⟩ := mem_filter.mp hS
      have hXle : X ≤ (n : ℝ) := le_of_not_gt fun hh => hnot (mem_filter.mpr ⟨hI, hh, hp⟩)
      exact mem_singleton.mpr (le_antisymm (mem_Icc.mp hI).2 (Nat.floor_le_of_le hXle))
    have hc := card_le_card hsub; rw [card_sdiff_of_subset hs, card_singleton] at hc
    change |(S.card : ℝ) - (strictPredPrefix P X).card| ≤ 1
    rw [← Nat.cast_sub (card_le_card hs), abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hc
  have hdy := dyadic_to_prefix hX hE F hFb (M := D) fun x hx => by
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    rw [hFdiff x hx0]; exact h x hx
  exact (abs_sub_le _ (F X) _).trans (add_le_add hend hdy)

private theorem pred_dyadic_rounding {x : ℝ} (hx : 1 ≤ x) (P : ℕ → Prop) :
    |(realDyadicPredCount P x : ℝ) - (((Ico ⌈x⌉₊ (2 * ⌈x⌉₊)).filter P).card : ℝ)| ≤ 1 := by
  let N := ⌈x⌉₊
  let A := (Icc 1 ⌊2 * x⌋₊).filter fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ P n
  let B := (Ico N (2 * N)).filter P
  have hxN : x ≤ (N : ℝ) := Nat.le_ceil x
  have hN : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsub : A ⊆ B := by
    intro n hn; obtain ⟨_, hx', h2, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hx', by exact_mod_cast (show (n : ℝ) < 2 * N by linarith)⟩, hp⟩
  have hmissing : B \ A ⊆ {2 * N - 1} := by
    intro n hn; obtain ⟨hB, hA⟩ := mem_sdiff.mp hn; obtain ⟨hi, hp⟩ := mem_filter.mp hB
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
    have hxn := hxN.trans (Nat.cast_le.mpr hlo)
    have hge : 2 * x ≤ (n : ℝ) := le_of_not_gt fun hh => hA (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by exact_mod_cast hx.trans hxn, Nat.le_floor hh.le⟩, hxn, hh, hp⟩)
    have htail : 2 * N < n + 2 := by exact_mod_cast (show 2 * (N : ℝ) < n + 2 by linarith)
    exact mem_singleton.mpr (by omega)
  have hh := card_le_card hmissing; rw [card_sdiff_of_subset hsub, card_singleton] at hh
  change |(A.card : ℝ) - B.card| ≤ 1
  rw [abs_sub_comm, ← Nat.cast_sub (card_le_card hsub), abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh

/-- Generic dyadic-to-prefix transfer for any predicate family with outer/inner admissibility
and arbitrary rate `U^{-α}` (`α > 0`). -/
theorem pred_prefix_of_dyadic_generic {ι : Type*} (P : ι → ℕ → Prop) (D : ι → ℝ → ℝ)
    (AllowOuter : ℝ → ι → Prop) (AllowInner : ℕ → ι → Prop) {α L C : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (hC : 0 < C)
    (hallow : ∀ᶠ X : ℝ in atTop, ∀ i, AllowOuter X i → ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → AllowInner N i)
    (hDbdd : ∀ᶠ U : ℝ in atTop, ∀ i, |D i U| ≤ 1)
    (hDvar : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → ∀ i,
      |D i (log (log N)) - D i (log (log X))| ≤ L / (log (log X)) ^ α)
    (hdyad : ∀ᶠ N : ℕ in atTop, ∀ i, AllowInner N i →
      |(((Ico N (2 * N)).filter (P i)).card : ℝ) / N - D i (log (log N))| ≤ C / (log (log N)) ^ α) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ i, AllowOuter X i →
      |(((Icc 1 ⌊X⌋₊).filter (P i)).card : ℝ) / X - D i (log (log X))| ≤ K / (log (log X)) ^ α := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdyad
  let M : ℝ := 8 + 2 * (2 ^ α * C + L)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M + 6, by positivity, ?_⟩
  have hut := tendsto_log_atTop.comp tendsto_log_atTop
  have hpow_sqrt : ∀ᶠ X : ℝ in atTop, (log (log X)) ^ α ≤ 2 * sqrt X := by
    have h1 : Tendsto (fun u : ℝ => exp (u / 2) / u ^ α) atTop atTop := by
      have ht := tendsto_exp_mul_div_rpow_atTop α (1 / 2) (by norm_num)
      refine ht.congr fun u => ?_; rw [show (1 / 2 : ℝ) * u = u / 2 by ring]
    filter_upwards [(h1.comp tendsto_log_atTop).eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ), hut.eventually_ge_atTop (1 : ℝ)] with X hbig hX hu
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < log X := log_pos (by linarith)
    change 1 ≤ exp (log X / 2) / (log X) ^ α at hbig
    have hsq : exp (log X / 2) = sqrt X := by rw [sqrt_eq_rpow, rpow_def_of_pos hX0]; ring_nf
    rw [hsq, le_div_iff₀ (rpow_pos_of_pos hlogX _), one_mul] at hbig
    have hll : log (log X) ≤ log X := (log_le_sub_one_of_pos hlogX).trans (by linarith)
    change 1 ≤ log (log X) at hu
    calc (log (log X)) ^ α ≤ (log X) ^ α := rpow_le_rpow (by linarith) hll hα.le
      _ ≤ sqrt X := hbig
      _ ≤ 2 * sqrt X := by linarith [sqrt_nonneg X]
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    hut.eventually_ge_atTop (max 2 (2 * log 4)),
    (tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop (N₀ : ℝ),
    hut.eventually hDbdd, hallow, hDvar, hpow_sqrt]
    with X hX hU₀ hcut hDb hall hDv hpX i hi
  let U := log (log X); let Q := U ^ α
  change max 2 (2 * log 4) ≤ U at hU₀
  have hU : 2 ≤ U := (le_max_left ..).trans hU₀
  have hU' : 2 * log 4 ≤ U := (le_max_right ..).trans hU₀
  have hQ : 0 < Q := rpow_pos_of_pos (by linarith) α
  have hXpos : 0 < X := by linarith
  have hG : |D i U| ≤ 1 := hDb i
  have hblock (x : ℝ) (hx : x ∈ Set.Icc (sqrt X / 2) (X / 2)) :
      |(realDyadicPredCount (P i) x : ℝ) - x * D i U| ≤ x * (M / Q) := by
    let N := ⌈x⌉₊; let V := log (log N)
    have hx1 : 1 ≤ x := by nlinarith only [hx.1, sq_sqrt hXpos.le, hX, sqrt_nonneg X]
    have hxn : x ≤ (N : ℝ) := Nat.le_ceil x
    have hn : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hn0 : 0 < (N : ℝ) := by linarith
    have hnX : (N : ℝ) ≤ X := by linarith [hx.2]
    have hNd : N₀ ≤ N := by exact_mod_cast (hcut.trans (hx.1.trans hxn))
    have hs := hN₀ N hNd i (hall i hi N (hx.1.trans hxn) hnX)
    have hUlow : U - log 4 ≤ V := (dyadic_loglog_variation hX hx).1.trans
      (log_le_log (log_pos (by nlinarith only [hX, hx.1, sq_sqrt hXpos.le, sqrt_nonneg X] : 1 < x))
        (log_le_log (by linarith) hxn))
    have hV : U / 2 ≤ V := by linarith
    have hVpos : 0 < V := by linarith
    have hVpow : Q ≤ 2 ^ α * V ^ α := by
      dsimp [Q]; rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hVpos.le]
      exact rpow_le_rpow (by linarith) (by linarith) hα.le
    have hS : |(((Ico N (2 * N)).filter (P i)).card : ℝ) / N - D i U| ≤ (2 ^ α * C + L) / Q := by
      refine (abs_sub_le _ (D i V) _).trans ((add_le_add hs (hDv N (hx.1.trans hxn) hnX i)).trans ?_)
      rw [add_div]; apply add_le_add _ le_rfl
      rw [div_le_div_iff₀ (rpow_pos_of_pos hVpos α) hQ]
      nlinarith only [mul_le_mul_of_nonneg_left hVpow hC.le]
    have hround := pred_dyadic_rounding hx1 (P i)
    have hS' : |(((Ico N (2 * N)).filter (P i)).card : ℝ) - (N : ℝ) * D i U| ≤ (N : ℝ) * ((2 ^ α * C + L) / Q) := by
      have hm := mul_le_mul_of_nonneg_left hS hn0.le
      rw [← abs_of_nonneg hn0.le, ← abs_mul] at hm
      simpa only [abs_of_nonneg hn0.le, mul_sub, mul_div_cancel₀ _ hn0.ne'] using hm
    have hG' : |(N : ℝ) * D i U - x * D i U| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxn)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hxn) hG).trans (by linarith)
    have htot := (abs_sub_le (realDyadicPredCount (P i) x : ℝ) (((Ico N (2 * N)).filter (P i)).card : ℝ) (x * D i U)).trans
      (add_le_add hround ((abs_sub_le _ ((N : ℝ) * D i U) _).trans (add_le_add hS' hG')))
    apply htot.trans
    have h2Q : 2 ≤ 8 * x / Q := by
      rw [le_div_iff₀ hQ]; linarith [hx.1, hpX]
    have hN2x : (N : ℝ) ≤ 2 * x := by linarith
    have hterm : (N : ℝ) * ((2 ^ α * C + L) / Q) ≤ 2 * x * ((2 ^ α * C + L) / Q) :=
      mul_le_mul_of_nonneg_right hN2x (by positivity)
    dsimp [M]; linarith [show x * ((8 + 2 * (2 ^ α * C + L)) / Q) =
      8 * x / Q + 2 * x * ((2 ^ α * C + L) / Q) by ring]
  have h := pred_count_of_dyadic (by linarith) (div_nonneg hM hQ.le) (P i) hblock
  rw [← mul_div_cancel_right₀ (D i U) hXpos.ne', ← sub_div, abs_div, abs_of_pos hXpos,
    mul_comm (D i U) X, div_le_iff₀ hXpos]
  apply h.trans
  have hroot := sqrt_nonneg X
  have hroot1 : 1 ≤ sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have h1Q : 1 ≤ 2 * X / Q := by
    rw [le_div_iff₀ hQ]; nlinarith [hpX, hroot1, sq_sqrt hXpos.le]
  have hrtQ : sqrt X * (1 + |D i U|) ≤ 4 * X / Q := by
    rw [le_div_iff₀ hQ]
    have h1 : 1 + |D i U| ≤ 2 := by linarith
    calc sqrt X * (1 + |D i U|) * Q ≤ sqrt X * 2 * (2 * sqrt X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hroot) hpX hQ.le (by positivity)
      _ = 4 * (sqrt X * sqrt X) := by ring
      _ = 4 * X := by rw [mul_self_sqrt hXpos.le]
  have heq : (M + 6) / Q * X = X * (M / Q) + 2 * X / Q + 4 * X / Q := by ring
  linarith

/-- Elementary harmonic upper bound `∑_{n=1}^B 1/n ≤ log B + 1`. -/
private theorem harmonic_le_log_add_one (B : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Icc 1 B, (n : ℝ)⁻¹) ≤ log B + 1 := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ log (k + 1 : ℕ) - log k := by
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        rw [← log_div hk1pos.ne' hkpos.ne']
        have hx : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1pos hkpos
        have h := Real.one_sub_inv_le_log_of_pos hx
        have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

/-- Elementary reciprocal prime-divisor sum bound: for every `k ≥ 1`,
`∑_{p ∣ k} 1/p ≤ log (log k + 2) + 3`. -/
theorem reciprocal_primeFactors_sum_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ k.primeFactors, (p : ℝ)⁻¹) ≤ log (log k + 2) + 3 := by
  let B : ℕ := ⌊log k⌋₊ + 2
  have hB2 : 2 ≤ B := by omega
  have hlog0 : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
  have hBle : (B : ℝ) ≤ log k + 2 := by dsimp [B]; push_cast; linarith [Nat.floor_le hlog0]
  have hBgt : log k + 1 < (B : ℝ) := by dsimp [B]; push_cast; linarith [Nat.lt_floor_add_one (log k)]
  rw [← sum_filter_add_sum_filter_not k.primeFactors (· ≤ B)]
  have hsmall : (∑ p ∈ k.primeFactors.filter (· ≤ B), (p : ℝ)⁻¹) ≤ log (log k + 2) + 1 := by
    have hsub : k.primeFactors.filter (· ≤ B) ⊆ Icc 1 B := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    exact (harmonic_le_log_add_one B (by omega)).trans (add_le_add (log_le_log (by positivity) hBle) le_rfl)
  have hbig : (∑ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ B), (p : ℝ)⁻¹) ≤ 2 := by
    have h2pow : (2 : ℕ) ^ k.primeFactors.card ≤ k := by
      calc 2 ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ k.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
    have hcard : (k.primeFactors.card : ℝ) * log 2 ≤ log k := by
      have hcast : ((2 : ℝ) ^ k.primeFactors.card) ≤ (k : ℝ) := by exact_mod_cast h2pow
      have hlg := log_le_log (by positivity) hcast
      rwa [log_pow] at hlg
    have hlog2 : (1 / 2 : ℝ) < log 2 := by
      rw [lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
      have hsq : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_one_lt_three, exp_pos (1 / 2 : ℝ)]
    have hcard_le : (k.primeFactors.card : ℝ) ≤ 2 * log k := by nlinarith
    have hterm : ∀ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ B), (p : ℝ)⁻¹ ≤ (log k + 1)⁻¹ := fun p hp => by
      have hgt : B < p := Nat.lt_of_not_ge (mem_filter.mp hp).2
      exact inv_anti₀ (by linarith) (hBgt.le.trans (by exact_mod_cast hgt.le))
    have hcard_sub : ((k.primeFactors.filter (fun p => ¬ p ≤ B)).card : ℝ) ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset ..)
    calc (∑ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ B), (p : ℝ)⁻¹)
        ≤ ∑ _p ∈ k.primeFactors.filter (fun p => ¬ p ≤ B), (log k + 1)⁻¹ := sum_le_sum hterm
      _ = ((k.primeFactors.filter (fun p => ¬ p ≤ B)).card : ℝ) * (log k + 1)⁻¹ := by simp
      _ ≤ (k.primeFactors.card : ℝ) * (log k + 1)⁻¹ := mul_le_mul_of_nonneg_right hcard_sub (by positivity)
      _ ≤ (2 * log k) * (log k + 1)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 2 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
  linarith

/-- Uniform Lipschitz continuity of `latticeGaussianMass U m` under integer shifts. -/
theorem latticeGaussianMass_shift_lipschitz {U : ℝ} (hU : 0 < U) (m Δ : ℤ) :
    |latticeGaussianMass U (m - Δ) - latticeGaussianMass U m| ≤ |(Δ : ℝ)| / U := by
  let f (z : ℝ) := exp (-z ^ 2 / 4)
  have hf (z : ℝ) : HasDerivAt f (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    have hh : HasDerivAt (fun u : ℝ => -u ^ 2 / 4) (-(z / 2)) z := by
      convert ((hasDerivAt_pow 2 z).neg.div_const 4) using 1; simp; ring
    simpa only [f, mul_comm] using hh.exp
  have hB (z : ℝ) : ‖deriv f z‖ ≤ 1 := by
    rw [(hf z).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _),
      show -z ^ 2 / 4 = -(z ^ 2 / 4) by ring, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have H := Real.add_one_le_exp (z ^ 2 / 4)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|z| / 2 - 1), sq_abs z]
  let s := sqrt U
  have hs : 0 < s := sqrt_pos.mpr hU
  have hs2 : s ^ 2 = U := sq_sqrt hU.le
  have H := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hf z).differentiableAt) (fun z _ => hB z)
    (Set.mem_univ ((m : ℝ) / s)) (Set.mem_univ (((m - Δ : ℤ) : ℝ) / s))
  simp only [one_mul, Real.norm_eq_abs, ← sub_div, Int.cast_sub, sub_sub_cancel_left, abs_div,
    abs_neg, abs_of_pos hs] at H
  have he (z : ℝ) : latticeGaussianMass U z = f (z / s) / (2 * sqrt π * s) := by
    rw [latticeGaussianMass, sqrt_mul pi_nonneg]
    change exp (-z ^ 2 / (4 * U)) / (2 * (sqrt π * s)) = f _ / _
    unfold f; rw [← hs2, show -z ^ 2 / (4 * s ^ 2) = -(z / s) ^ 2 / 4 by ring]; ring
  rw [he, he, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * sqrt π * s)]
  apply (div_le_div_of_nonneg_right H (by positivity)).trans
  have hπ : 1 ≤ 2 * sqrt π := by nlinarith [Real.sq_sqrt pi_nonneg, Real.sqrt_nonneg π, pi_gt_three]
  rw [div_div, div_le_div_iff₀ (by positivity) hU, ← hs2]
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (Δ : ℝ)) (sq_nonneg s)) (sub_nonneg.mpr hπ)]

/-- Sign projection from `.total` jumps (`ℤ`) to `.distinct` jumps (`{-1, 0, 1}`). -/
def intSign (x : ℤ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem jumpLaw_total_map_intSign {p : ℕ} (hp : p.Prime) :
    (jumpLaw .total (p : ℝ)⁻¹).map intSign = jumpLaw .distinct (p : ℝ)⁻¹ := by
  have hr : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hr2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  let μ := jumpLaw .total (p : ℝ)⁻¹
  let _ : IsProbabilityMeasure μ := jumpLaw_isProbability .total hr hr2
  let _ : IsProbabilityMeasure (jumpLaw .distinct (p : ℝ)⁻¹) := jumpLaw_isProbability .distinct hr hr2
  have hm : Measurable intSign := measurable_of_countable _
  let _ : IsProbabilityMeasure (μ.map intSign) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hneg_mp : MeasurePreserving (Neg.neg : ℤ → ℤ) μ μ := by
    refine ⟨measurable_of_countable _, ?_⟩
    let _ : IsProbabilityMeasure (μ.map (Neg.neg : ℤ → ℤ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
    apply Measure.ext_of_measureReal_singleton; intro m
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m),
      show (Neg.neg : ℤ → ℤ) ⁻¹' {m} = {-m} by ext x; simp,
      ← measureReal_def, jumpLaw_singleton .total hr hr2, jumpLaw_singleton .total hr hr2, jumpMass_neg]
  have hsym : μ.real {x : ℤ | x < 0} = μ.real {x : ℤ | 0 < x} := by
    have hpre : (Neg.neg : ℤ → ℤ) ⁻¹' {x : ℤ | 0 < x} = {x : ℤ | x < 0} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega
    rw [← hpre, measureReal_def, hneg_mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      ← measureReal_def]
  have hpart : μ.real {0} + μ.real {x : ℤ | 0 < x} + μ.real {x : ℤ | x < 0} = 1 := by
    have hm0 : MeasurableSet ({0} : Set ℤ) := measurableSet_singleton 0
    have hmp : MeasurableSet {x : ℤ | 0 < x} := (Set.to_countable _).measurableSet
    have hmn : MeasurableSet {x : ℤ | x < 0} := (Set.to_countable _).measurableSet
    have hd1 : Disjoint ({0} : Set ℤ) {x : ℤ | 0 < x} := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at h1 h2; omega
    have hd2 : Disjoint ({0} ∪ {x : ℤ | 0 < x}) {x : ℤ | x < 0} := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at h1 h2; rcases h1 with h1 | h1 <;> omega
    have huniv : ({0} ∪ {x : ℤ | 0 < x}) ∪ {x : ℤ | x < 0} = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    rw [← measureReal_union hd1 hmp, ← measureReal_union hd2 hmn, huniv, probReal_univ]
  have h0_val : μ.real {0} = 1 - 2 / (p : ℝ) := by
    simpa using prime_jump_cardinality_law .total p hp 0
  have hpos_val : μ.real {x : ℤ | 0 < x} = (p : ℝ)⁻¹ := by
    rw [div_eq_mul_inv] at h0_val; linarith [hpart, hsym, h0_val]
  have hneg_val : μ.real {x : ℤ | x < 0} = (p : ℝ)⁻¹ := hsym.trans hpos_val
  apply Measure.ext_of_measureReal_singleton
  intro m
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton m), ← measureReal_def,
    prime_jump_cardinality_law .distinct p hp]
  by_cases h0 : m = 0
  · subst h0
    have hpre : intSign ⁻¹' {0} = {0} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hx1 : 0 < x <;> by_cases hx2 : x < 0 <;> simp [intSign, hx1, hx2] <;> omega
    rw [hpre, h0_val]; simp
  · by_cases h1 : m = 1
    · subst h1
      have hpre : intSign ⁻¹' {1} = {x : ℤ | 0 < x} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        by_cases hx1 : 0 < x <;> by_cases hx2 : x < 0 <;> simp [intSign, hx1, hx2]
      rw [hpre, hpos_val]; simp
    · by_cases hm1 : m = -1
      · subst hm1
        have hpre : intSign ⁻¹' {-1} = {x : ℤ | x < 0} := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          by_cases hx1 : 0 < x <;> by_cases hx2 : x < 0 <;> simp [intSign, hx1, hx2]; omega
        rw [hpre, hneg_val]; simp
      · have hpre : intSign ⁻¹' {m} = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, intSign]
          split_ifs <;> omega
        rw [hpre, measureReal_empty]
        have hna : m.natAbs ≠ 1 := by omega
        simp [h0, hna]

/-- Pushing `independentJumpLaw .total` forward by the coordinatewise sign sum yields `primeModelSum .distinct`. -/
theorem independentJumpLaw_map_sign_sum {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    (independentJumpLaw .total p).map (fun x : ι → ℤ => ∑ i, intSign (x i)) = primeModelSum .distinct p := by
  let probsT (i : ι) : IsProbabilityMeasure (jumpLaw .total (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp i).two_le))
  let probsD (i : ι) : IsProbabilityMeasure (jumpLaw .distinct (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp i).two_le))
  have hmp : MeasurePreserving (fun (x : ι → ℤ) (i : ι) => intSign (x i))
      (independentJumpLaw .total p) (independentJumpLaw .distinct p) := by
    unfold independentJumpLaw
    exact measurePreserving_pi (fun i => jumpLaw .total (p i : ℝ)⁻¹) (fun i => jumpLaw .distinct (p i : ℝ)⁻¹)
      fun i => ⟨measurable_of_countable _, jumpLaw_total_map_intSign (hp i)⟩
  rw [primeModelSum, ← hmp.map_eq, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Exact sign-sum identity for `ω` on `shiftedPrimes z M h`. -/
theorem intSign_pairValuation_eq_omega {z M h n : ℕ} (hn : 0 < n) {p : ℕ}
    (hp : p ∈ shiftedPrimes z M h) :
    intSign (pairValuation (smoothPartOn (shiftedPrimes z M h) n)
      (smoothPartOn (shiftedPrimes z M h) (n + h)) p) =
      (if p ∣ n + h then 1 else 0) - (if p ∣ n then 1 else 0) := by
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hnd := (mem_filter.mp hp).2
  have hn0 : n ≠ 0 := hn.ne'
  have hnh0 : n + h ≠ 0 := by omega
  rw [pairValuation, smoothPartOn_factorization hn0, smoothPartOn_factorization hnh0, ite_eq_left hp, ite_eq_left hp]
  by_cases h1 : p ∣ n
  · have h2 : ¬ p ∣ n + h := fun h2 => hnd (dvd_mul_of_dvd_right ((Nat.dvd_add_right h1).mp h2) M)
    have hpos := hpr.factorization_pos_of_dvd hn0 h1
    rw [Nat.factorization_eq_zero_of_not_dvd h2]; simp only [h1, h2, ↓reduceIte, intSign]; split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_dvd h1]
    by_cases h2 : p ∣ n + h
    · have hpos := hpr.factorization_pos_of_dvd hnh0 h2
      simp only [h1, h2, ↓reduceIte, intSign]; split_ifs <;> omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h2]; simp [h1, h2, intSign]

end
end AllScalesEPSElliott
