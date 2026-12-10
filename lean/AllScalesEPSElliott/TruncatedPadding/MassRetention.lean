import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Topology

noncomputable section

/-- Finite supply of eligible padding primes. -/
def paddingPrimes (L : ℝ) (C l : ℕ) : Finset ℕ :=
  (primesTo (exp L)).filter (fun p => L ^ C < p ∧ p % 5 ≠ 1 ∧ ¬p ∣ l)

/-- The label t records its distinct primes. Its weight is 4^|t| divided by their product. -/
def paddingWeight (t : Finset ℕ) : ℝ := ∏ p ∈ t, (4 / (p : ℝ))

def paddingMass (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 + 4 / (p : ℝ))

theorem paddingWeight_eq (t : Finset ℕ) :
    paddingWeight t = (4 : ℝ) ^ t.card / ((∏ p ∈ t, p : ℕ) : ℝ) := by
  simp [paddingWeight, Finset.prod_div_distrib]

theorem paddingMass_eq_sum (Q : Finset ℕ) :
    paddingMass Q = ∑ t ∈ Q.powerset, paddingWeight t := Finset.prod_one_add Q

private theorem weight_nonneg (t : Finset ℕ) : 0 ≤ paddingWeight t :=
  Finset.prod_nonneg fun p _ => by positivity

private theorem paddingMass_pos (t : Finset ℕ) : 0 < paddingMass t :=
  Finset.prod_pos fun p _ => by positivity

/-- The full additive-statistic moment of the tilted Bernoulli product law. -/
theorem paddingMoment (Q : Finset ℕ) (F : ℕ → ℝ) :
    (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, F p) =
      paddingMass Q * ∑ p ∈ Q, (4 / (p : ℝ)) / (1 + 4 / (p : ℝ)) * F p := by
  induction Q using Finset.induction_on with
  | empty => simp [paddingWeight]
  | @insert a Q ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have e (t : Finset ℕ) (ht : t ∈ Q.powerset) :
        paddingWeight (insert a t) * ∑ p ∈ insert a t, F p =
          (4 / (a : ℝ)) * F a * paddingWeight t +
            (4 / (a : ℝ)) * (paddingWeight t * ∑ p ∈ t, F p) := by
      have hh := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
      simp only [paddingWeight, prod_insert hh, sum_insert hh]
      ring
    have hpos : 0 < 1 + 4 / (a : ℝ) := by positivity
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← paddingMass_eq_sum, ih, Finset.sum_insert ha]
    have hm : paddingMass (insert a Q) = (1 + 4 / (a : ℝ)) * paddingMass Q :=
      Finset.prod_insert ha
    rw [hm]
    field_simp
    ring

private theorem log_radical_le (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log p ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have h := Real.log_le_log (by exact_mod_cast hpos)
    (show ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n by exact_mod_cast hle)
  push_cast at h
  rwa [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at h

private theorem weighted_log_bound (Q : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hQ : Q ⊆ Nat.primesLE N) : ∑ p ∈ Q, log p / p ≤ 2 * log N := by
  let A (p i : ℕ) := if p ∣ i + 1 then log (p : ℝ) else 0
  have hcol (p : ℕ) : (∑ i ∈ range N, A p i) = ((N / p : ℕ) : ℝ) * log p := by
    simp only [A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
  have hrow (i : ℕ) (hi : i ∈ range N) : ∑ p ∈ Q, A p i ≤ log N := by
    simp only [A, ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (i+1).primeFactors) ?_
      (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
    · intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      exact (Nat.prime_of_mem_primesLE (hQ hp)).mem_primeFactors hd (Nat.succ_ne_zero _)
    · refine (log_radical_le _ (Nat.succ_pos i)).trans ?_
      exact Real.log_le_log (by positivity) (by exact_mod_cast Finset.mem_range.mp hi)
  have hs : ∑ p ∈ Q, ((N / p : ℕ) : ℝ) * log p ≤ N * log N := by
    simp_rw [← hcol]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hrow
  have hterm (p : ℕ) (hp : p ∈ Q) :
      (N : ℝ) * (log p / p) ≤ 2 * (((N / p : ℕ) : ℝ) * log p) := by
    obtain ⟨hpN, hp'⟩ := Nat.mem_primesLE.mp (hQ hp)
    have qpos : 1 ≤ N / p := Nat.div_pos hpN hp'.pos
    have hrem := Nat.mod_lt N hp'.pos
    have hdecomp := Nat.div_add_mod N p
    have hnat : N ≤ 2 * (N / p) * p := by
      have := Nat.mul_le_mul_left p qpos
      nlinarith only [hdecomp, hrem, this]
    have hreal : (N : ℝ) / p ≤ 2 * (N / p : ℕ) := by
      rw [div_le_iff₀ (by exact_mod_cast hp'.pos)]
      exact_mod_cast hnat
    calc
      _ = ((N : ℝ) / p) * log p := by ring
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hreal (Real.log_natCast_nonneg p)
  have h := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (by linarith only [h, hs] :
    (N : ℝ) * (∑ p ∈ Q, log p / p) ≤ N * (2 * log N)) (by exact_mod_cast hN)

private theorem reciprocal_bound (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, primeMass (primesTo (exp L)) ≤ 2 * log L := by
  obtain ⟨M, B, hB, hb⟩ := h.estimate
  filter_upwards [Real.tendsto_exp_atTop.eventually hb,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (M + B)),
    eventually_ge_atTop (1 : ℝ)] with L hest hbig hL
  simp only [Real.log_exp] at hest
  have hdiv : B / L ≤ B := div_le_self hB.le hL
  linarith only [(abs_le.mp hest).2, hdiv, hbig]

private theorem moment_le (Q : Finset ℕ) (F : ℕ → ℝ) (hf : ∀ p ∈ Q, 0 ≤ F p) :
    (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, F p) ≤
      paddingMass Q * (4 * ∑ p ∈ Q, F p / p) := by
  rw [paddingMoment]
  apply mul_le_mul_of_nonneg_left _ (paddingMass_pos _).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h := div_le_self (by positivity : 0 ≤ 4 / (p : ℝ))
    (by linarith only [show 0 ≤ 4 / (p : ℝ) by positivity] : 1 ≤ 1 + 4 / (p : ℝ))
  calc
    _ ≤ 4 / (p : ℝ) * F p := mul_le_mul_of_nonneg_right h (hf _ hp)
    _ = _ := by ring

/-- Weighted Markov inequality for simultaneous logarithmic size and degree cutoffs. -/
private theorem retained_ge_half (Q : Finset ℕ) {L : ℝ} (hL : 0 < L) (hlog : 0 < log L)
    (h1 : (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, log p) ≤ paddingMass Q * (8 * L))
    (h2 : (∑ t ∈ Q.powerset, paddingWeight t * (t.card : ℝ)) ≤ paddingMass Q * (8 * log L)) :
    paddingMass Q / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
      (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), paddingWeight t := by
  let good (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  have h (t : Finset ℕ) : paddingWeight t ≤
      (if good t then paddingWeight t else 0) +
      paddingWeight t * (∑ p ∈ t, log p) / (98 * L) +
      paddingWeight t * t.card / (100 * log L) := by
    have hw := weight_nonneg t
    have hsum : 0 ≤ ∑ p ∈ t, log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hc : 0 ≤ paddingWeight t * t.card / (100 * log L) := by positivity
    have hs : 0 ≤ paddingWeight t * (∑ p ∈ t, log p) / (98 * L) := by positivity
    by_cases hg : good t
    · simp only [hg, ↓reduceIte]; linarith only [hs, hc]
    · simp only [hg, ↓reduceIte, zero_add]
      rcases not_and_or.mp hg with hb | hb
      · have ht : 98 * L ≤ ∑ p ∈ t, log p := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 98 * L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hc]
      · have ht : 100 * log L ≤ t.card := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 100 * log L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hs]
  have hh := Finset.sum_le_sum (s := Q.powerset) (fun t _ => h t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div,
    ← paddingMass_eq_sum] at hh
  have h1' := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 98 * L)
  have h2' := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 100 * log L)
  have e1 : paddingMass Q * (8 * L) / (98 * L) = (8 / 98 : ℝ) * paddingMass Q := by
    field_simp
  have e2 : paddingMass Q * (8 * log L) / (100 * log L) = (8 / 100 : ℝ) * paddingMass Q := by
    field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  change _ ≤ ∑ t ∈ Q.powerset.filter good, paddingWeight t
  linarith only [hh, h1', h2', (paddingMass_pos Q).le]

theorem paddingMass_retained (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, ∀ C l : ℕ, let Q := paddingPrimes L C l
      paddingMass Q / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
        (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), paddingWeight t := by
  filter_upwards [reciprocal_bound h, eventually_gt_atTop (1 : ℝ)] with L hrec hL
  intro C l
  let Q := paddingPrimes L C l
  have hQ : Q ⊆ Nat.primesLE ⌊exp L⌋₊ := Finset.filter_subset _ _
  have hN : 0 < ⌊exp L⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by linarith))
  apply retained_ge_half Q (by linarith) (Real.log_pos hL)
  · refine (moment_le Q (fun p => log p) (fun p _ => Real.log_natCast_nonneg p)).trans ?_
    have hlog := Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (Real.exp_pos L).le)
    rw [Real.log_exp] at hlog
    exact mul_le_mul_of_nonneg_left (by linarith only [weighted_log_bound Q _ hN hQ, hlog])
      (paddingMass_pos Q).le
  · have hh := moment_le Q (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_div] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (paddingMass_pos Q).le)
    have hs : ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ primeMass (primesTo (exp L)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p _ _ => by positivity)
    linarith only [hs, hrec]

/-- The bin is the unique half-open interval containing the logarithm of the product. -/
def paddingBin (η : ℝ) (d : ℕ) (t : Finset ℕ) : ℕ :=
  ⌊(log d + ∑ p ∈ t, log p) / η⌋₊

theorem paddingBin_spec {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : d ≠ 0)
    (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    paddingBin η d t * η ≤ log ((d * ∏ p ∈ t, p : ℕ) : ℝ) ∧
    log ((d * ∏ p ∈ t, p : ℕ) : ℝ) < (paddingBin η d t + 1) * η := by
  have hpos : (∏ p ∈ t, (p : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ht p hp).ne_zero)
  push_cast
  rw [Real.log_mul (by exact_mod_cast hd) hpos,
    Real.log_prod (fun p hp => by exact_mod_cast (ht p hp).ne_zero)]
  let x := log d + ∑ p ∈ t, log p
  have hx : 0 ≤ x := add_nonneg (Real.log_natCast_nonneg d)
    (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)
  exact ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hx hη.le)),
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (x / η))⟩

/-- Harmonic mass of all retained (d,t) pairs, separated by the short logarithmic bins. -/
def paddingBinMass (L η : ℝ) (D Q : Finset ℕ) : ℝ :=
  ∑ d ∈ D, (1 / (d : ℝ)) * ∑ j ∈ Finset.range (⌊100 * L / η⌋₊ + 1),
    ∑ t ∈ Q.powerset, if (t.card : ℝ) ≤ 100 * log L ∧ paddingBin η d t = j then
      paddingWeight t else 0

theorem paddingBinMass_bounds (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (C l : ℕ) (η : ℝ), 0 < η → ∀ D : Finset ℕ,
      (∀ d ∈ D, log d ≤ 2 * L) → let Q := paddingPrimes L C l
      paddingMass Q * (∑ d ∈ D, 1 / (d : ℝ)) / 2 ≤ paddingBinMass L η D Q ∧
      paddingBinMass L η D Q ≤ paddingMass Q * ∑ d ∈ D, 1 / (d : ℝ) := by
  filter_upwards [paddingMass_retained h] with L hret
  intro C l η hη D hD
  let Q := paddingPrimes L C l
  let G (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  let cut := ⌊100 * L / η⌋₊ + 1
  let W (d : ℕ) := ∑ j ∈ range cut, ∑ t ∈ Q.powerset,
    if (t.card : ℝ) ≤ 100 * log L ∧ paddingBin η d t = j then paddingWeight t else 0
  have hW (d : ℕ) : W d = ∑ t ∈ Q.powerset, if (t.card : ℝ) ≤ 100 * log L ∧
      paddingBin η d t < cut then paddingWeight t else 0 := by
    unfold W
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (t.card : ℝ) ≤ 100 * log L <;> simp [ht, eq_comm]
  have bound (d : ℕ) (hd : d ∈ D) : paddingMass Q / 2 ≤ W d ∧ W d ≤ paddingMass Q := by
    rw [hW]
    constructor
    · refine (hret C l).trans ?_
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro t _
      by_cases hgood : G t
      · have hj : paddingBin η d t < cut := Nat.lt_succ_of_le
          (Nat.floor_mono (div_le_div_of_nonneg_right
            (by linarith only [hD d hd, hgood.1] : log d + ∑ p ∈ t, log p ≤ 100 * L) hη.le))
        simp [hgood.1, hgood.2, hj]
      · simp only [show ¬((∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L) from hgood,
          ↓reduceIte]
        split <;> simp [weight_nonneg]
    · rw [paddingMass_eq_sum]
      exact Finset.sum_le_sum fun t _ => by split <;> simp [weight_nonneg]
  change _ ≤ ∑ d ∈ D, (1 / (d : ℝ)) * W d ∧ _
  constructor
  · calc
      _ = ∑ d ∈ D, (1 / (d : ℝ)) * (paddingMass Q / 2) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (bound d hd).1 (by positivity)
  · calc
      _ ≤ ∑ d ∈ D, (1 / (d : ℝ)) * paddingMass Q :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (bound d hd).2 (by positivity)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]

end

end AllScalesEPSElliott
