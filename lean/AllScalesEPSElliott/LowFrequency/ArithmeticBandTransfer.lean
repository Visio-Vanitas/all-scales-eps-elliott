import AllScalesEPSElliott.LowFrequency.JumpModeMap
import AllScalesEPSElliott.LowFrequency.SmoothPairTestTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Real

def modeMultiplicity (mode : PrimeCountMode) (a : ℕ) : ℕ :=
  match mode with
  | .total => a
  | .distinct => if a=0 then 0 else 1

def modeCount (mode : PrimeCountMode) (n : ℕ) : ℕ :=
  match mode with
  | .total => bigOmega n
  | .distinct => omega n

def primeBandCount (mode : PrimeCountMode) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ S, modeMultiplicity mode (n.factorization p)

def primeBandDifference (mode : PrimeCountMode) (S : Finset ℕ) (n : ℕ) : ℤ :=
  (primeBandCount mode S (n+1) : ℤ) - primeBandCount mode S n

private theorem smooth_valuation {p z : ℕ} (hp : p ≤ z) (n : ℕ) :
    (smoothPart z n).factorization p = n.factorization p := by
  have heq : smoothPart z n = (n.factorization.filter (·≤z)).prod (· ^ ·) := by
    rw [Finsupp.prod_filter_index]; rfl
  have H (q) (h : q ∈ (n.factorization.filter (·≤z)).support) :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  rw [heq, Nat.factorization_prod_pow_eq_self H]; simp [hp]

private theorem local_mode (mode : PrimeCountMode) {n p : ℕ} (hp : p.Prime) :
    modeJump mode (( (n+1).factorization p : ℤ) - n.factorization p) =
      (modeMultiplicity mode ((n+1).factorization p) : ℤ) - modeMultiplicity mode (n.factorization p) := by
  cases mode
  · rfl
  · change Int.sign _ = (↑(if _ = 0 then 0 else 1 : ℕ)) - ↑(if _ = 0 then 0 else 1 : ℕ)
    have hcop : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have h0 : n.factorization p = 0 ∨ (n+1).factorization p = 0 := by
      by_cases hpn : p ∣ n
      · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd
          (fun h ↦ Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn h hcop))
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpn)
    rcases h0 with h | h
    · rw [h]; by_cases hh : (n+1).factorization p = 0 <;> simp [hh,Int.sign_natCast_of_ne_zero]
    · rw [h]; by_cases hh : n.factorization p = 0 <;> simp [hh,Int.sign_natCast_of_ne_zero]

/-- The sum of signed projected valuations is the actual arithmetic
difference of the band counts, for both choices of multiplicity. -/
theorem arithmetic_band_state {z n : ℕ} {S : Finset ℕ} (hS : S ⊆ Nat.primesLE z)
    (mode : PrimeCountMode) :
    (∑ p : S, modeJump mode (smoothState z (dyadicSmoothPair z n) ⟨p,hS p.property⟩)) =
      primeBandDifference mode S n := by
  rw [primeBandDifference,primeBandCount,primeBandCount, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_coe_sort S (fun p ↦ ((modeMultiplicity mode ((n+1).factorization p) : ℤ)
      - modeMultiplicity mode (n.factorization p)))]
  apply sum_congr rfl
  intro p _
  change modeJump mode (((smoothPart z (n+1)).factorization p : ℤ)-(smoothPart z n).factorization p) = _
  rw [smooth_valuation (Nat.mem_primesLE.mp (hS p.property)).1, smooth_valuation (Nat.mem_primesLE.mp (hS p.property)).1]
  exact local_mode mode (Nat.prime_of_mem_primesLE (hS p.property))

theorem primeBand_arithmetic_test (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {N z : ℕ} {v : ℝ}, 1 < (N:ℝ) → 8 ≤ v → v ≤ log N/4 →
    2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → ∀ {S : Finset ℕ}, S ⊆ Nat.primesLE z →
    ∀ (mode : PrimeCountMode) (G : ℤ → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
      ‖(∑ n ∈ Ico N (2*N), G (primeBandDifference mode S n)) -
        (N:ℂ) * ∫ x, G x ∂primeModelSum mode (fun p : S ↦ (p:ℕ))‖ ≤ B*K*N*exp (-c*v) := by
  obtain ⟨K,hK,c,hc,H⟩ := smoothPair_dyadic_test_transfer hF hT
  refine ⟨K,hK,c,hc,?_⟩
  intro N z v hN hv hvN hz hzN S hS mode G B hB htest
  let L (x : Nat.primesLE z → ℤ) (p : S) := modeJump mode (x ⟨p,hS p.property⟩)
  let F (x : Nat.primesLE z → ℤ) := G (∑ i, L x i)
  have h := H hN hv hvN hz hzN F hB (fun _ ↦ htest _)
  have hstate (n : ℕ) : F (smoothState z (dyadicSmoothPair z n)) = G (primeBandDifference mode S n) :=
    congrArg G (arithmetic_band_state hS mode)
  simp only [hstate] at h
  have hm := jump_product_band_map mode hS (fun _ ↦ Nat.prime_of_mem_primesLE)
  have hpush : ∫ x, F x ∂independentJumpLaw .total (fun p : Nat.primesLE z ↦ (p:ℕ)) =
      ∫ x, G x ∂primeModelSum mode (fun p : S ↦ (p:ℕ)) := by
    rw [primeModelSum, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← hm,
      integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rwa [hpush] at h

private theorem multiplicity_zero (mode : PrimeCountMode) : modeMultiplicity mode 0 = 0 := by
  cases mode <;> rfl

private theorem count_factor_sum (mode : PrimeCountMode) (n : ℕ) :
    modeCount mode n = ∑ p ∈ n.primeFactors, modeMultiplicity mode (n.factorization p) := by
  cases mode
  · exact ArithmeticFunction.cardFactors_eq_sum_factorization
  · change n.primeFactors.card = ∑ p ∈ n.primeFactors, if n.factorization p=0 then 0 else 1
    calc _ = ∑ _p ∈ n.primeFactors, 1 := by simp
         _ = _ := sum_congr rfl (fun p hp ↦ by rw [ite_eq_right (Finsupp.mem_support_iff.mp hp)])

theorem bigOmegaAbove_factor_sum (z n : ℕ) :
    bigOmegaAbove z n = ∑ p ∈ n.primeFactors.filter (z < ·), n.factorization p := by
  rw [bigOmegaAbove, bigOmega, ArithmeticFunction.cardFactors_eq_sum_factorization, roughPart,
    Nat.factorization_div (smoothPart_dvd z n)]
  have HF : (smoothPart z n).factorization = n.factorization.filter (· ≤ z) := by
    have H (p) (hp : p ∈ (n.factorization.filter (· ≤ z)).support) :=
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    rw [← Nat.factorization_prod_pow_eq_self H, Finsupp.prod_filter_index]; rfl
  rw [HF]
  have he : n.factorization - n.factorization.filter (·≤z) = n.factorization.filter (z<·) := by
    ext p; by_cases h : p ≤ z
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  rw [he,Finsupp.sum_filter_index]; rfl

/-- Deterministic omitted-factor bound, also for the distinct-prime count.
It remains valid at n=1. -/
theorem modeCount_truncation {z n : ℕ} (hn : 0 < n) (hz : 1 < z) (mode : PrimeCountMode) :
    let M := modeCount mode n
    let B := primeBandCount mode (Nat.primesLE z) n
    B ≤ M ∧ (M : ℝ) - B ≤ log n/log z := by
  have hset : n.primeFactors.filter (· ≤ z) ⊆ Nat.primesLE z := by
    intro p hp; exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hb : primeBandCount mode (Nat.primesLE z) n =
      ∑ p ∈ n.primeFactors.filter (·≤z), modeMultiplicity mode (n.factorization p) := by
    apply (sum_subset hset (fun p h1 h2 ↦ ?_)).symm
    have hpn : p ∉ n.primeFactors := fun h ↦ h2 (mem_filter.mpr ⟨h,(Nat.mem_primesLE.mp h1).1⟩)
    rw [Finsupp.notMem_support_iff.mp hpn, multiplicity_zero]
  have hsum := sum_filter_add_sum_filter_not n.primeFactors (·≤z) (fun p ↦ modeMultiplicity mode (n.factorization p))
  simp only [not_le] at hsum
  rw [← hb, ← count_factor_sum] at hsum
  have htail : ∑ p ∈ n.primeFactors.filter (z<·), modeMultiplicity mode (n.factorization p) ≤ bigOmegaAbove z n := by
    rw [bigOmegaAbove_factor_sum z n]
    apply sum_le_sum
    intro p _
    cases mode <;> simp only [modeMultiplicity]
    · exact le_rfl
    · split <;> omega
  dsimp only
  constructor
  · omega
  · apply le_trans _ (bigOmegaAbove_log_bound hz hn.ne')
    rw [sub_le_iff_le_add]
    exact_mod_cast (show modeCount mode n ≤ bigOmegaAbove z n + primeBandCount mode z.primesLE n by omega)

end AllScalesEPSElliott
