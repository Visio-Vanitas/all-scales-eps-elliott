import AllScalesEPSElliott.LowFrequency.SmoothPairSieve
import AllScalesEPSElliott.LowFrequency.PrimeJumps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset MeasureTheory

noncomputable section

/-- The signed geometric valuation at one prime uniquely determines the two exponents
of a coprime pair. -/
def pairValuation (d e p : ℕ) : ℤ := (e.factorization p : ℤ) - d.factorization p

private theorem pairValuation_info {d e p : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e)
    (hp : p.Prime) :
    (pairValuation d e p = 0 ↔ ¬p ∣ d*e) ∧
      (pairValuation d e p).natAbs = (d*e).factorization p := by
  simp only [pairValuation, Nat.factorization_mul hd he, Finsupp.add_apply, hp.dvd_mul]
  by_cases hpd : p ∣ d
  · have hn : ¬p ∣ e := fun hpe => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpe hde
    have hpos := hp.factorization_pos_of_dvd hd hpd
    simp [Nat.factorization_eq_zero_of_not_dvd hn, hpd, Nat.ne_of_gt hpos]
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero, Int.natAbs_natCast,
      zero_add, Nat.cast_eq_zero, hpd, false_or, and_true]
    exact (Nat.factorization_eq_zero_iff _ _).trans (by simp [hp,he])

private theorem one_factor {d e p : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e)
    (hp : p.Prime) :
    (jumpLaw .total (p:ℝ)⁻¹).real {pairValuation d e p} =
      (if p ∣ d*e then 1-1/(p:ℝ) else 1-2/(p:ℝ)) / (p:ℝ)^((d*e).factorization p) := by
  have h := pairValuation_info hd he hde hp
  rw [prime_jump_cardinality_law .total p hp]
  by_cases hpd : p ∣ d*e
  · have hm : pairValuation d e p ≠ 0 := fun hh => h.1.mp hh hpd
    simp [hpd, hm, h.2, div_eq_mul_inv]
  · simp [hpd,h.1.mpr hpd,Nat.factorization_eq_zero_of_not_dvd hpd]

/-- The sieve main term divided by interval length is the exact mass of a singleton
in the existing independent geometric jump law. -/
theorem smoothPair_sieve_density_eq_model {d e z : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d.Coprime e) (hsd : ∀ p ∈ d.primeFactors, p ≤ z)
    (hse : ∀ p ∈ e.primeFactors, p ≤ z) :
    (independentJumpLaw .total (fun p : Nat.primesLE z => (p:ℕ))).real
        {fun p : Nat.primesLE z => pairValuation d e p} =
      smoothPairProduct z d e / ((d:ℝ)*e) := by
  let probs (p : Nat.primesLE z) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have hp : (d*e).primeFactors ⊆ Nat.primesLE z := by
    intro p h
    have hpr := Nat.prime_of_mem_primeFactors h
    rw [Nat.primeFactors_mul hd he,Finset.mem_union] at h
    exact Nat.mem_primesLE.mpr ⟨h.elim (hsd p) (hse p),hpr⟩
  have hprod : (∏ p ∈ Nat.primesLE z, (p:ℝ)^((d*e).factorization p)) = (d:ℝ)*e := by
    rw [← Finset.prod_subset hp (fun p _ hp' => by
      have hz : (d*e).factorization p = 0 := Finsupp.notMem_support_iff.mp hp'
      simp [hz])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (mul_ne_zero hd he)).symm
  rw [independentJumpLaw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ p : Nat.primesLE z, (jumpLaw .total ((p:ℕ):ℝ)⁻¹).real {pairValuation d e p}) = _
  rw [Finset.prod_coe_sort (Nat.primesLE z) (fun p => (jumpLaw .total (p:ℝ)⁻¹).real {pairValuation d e p})]
  calc
    _ = ∏ p ∈ Nat.primesLE z, (if p ∣ d*e then 1-1/(p:ℝ) else 1-2/(p:ℝ)) /
        (p:ℝ)^((d*e).factorization p) :=
      Finset.prod_congr rfl (fun p hp => one_factor hd he hde (Nat.prime_of_mem_primesLE hp))
    _ = _ := by rw [Finset.prod_div_distrib,hprod]; rfl

def smoothPairDyadicCount (N z : ℕ) (j : ℕ × ℕ) : ℕ :=
  ((Ico N (2*N)).filter (fun n => smoothPart z n = j.1 ∧ smoothPart z (n+1) = j.2)).card

def smoothPairModelMass (z : ℕ) (j : ℕ × ℕ) : ℝ :=
  (independentJumpLaw .total (fun p : Nat.primesLE z => (p:ℕ))).real
    {fun p : Nat.primesLE z => pairValuation j.1 j.2 p}

/-- Direct model comparison on the original half-open dyadic interval, with its full
unabsorbed sieve error. -/
theorem smoothPairSieve_dyadic (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ {d e z N : ℕ}, d ≠ 0 → e ≠ 0 → d.Coprime e →
      (∀ p ∈ d.primeFactors, p ≤ z) → (∀ p ∈ e.primeFactors, p ≤ z) → 2 ≤ z →
      d*e < N → ∀ {D : ℝ}, (z:ℝ) < D →
      let P := smoothPairModelMass z (d,e)
      let V := smoothPairProduct z d e
      |(smoothPairDyadicCount N z (d,e):ℝ)-N*P| ≤
        c*((N*P+V)*Real.exp (-(Real.log D/Real.log z))+D*Real.log D)+1 := by
  obtain ⟨c,hc,hs⟩ := smoothPairSieve_count input
  refine ⟨c,hc,?_⟩
  intro d e z N hd he hde hsd hse hz hN D hD
  have hN0 : 0 < N := (Nat.zero_le (d*e)).trans_lt hN
  have h2N : 1 ≤ 2*N := by omega
  have hi : Ico N (2*N) = Ioc (N-1) (2*N-1) := by
    ext n; simp only [Finset.mem_Ico,Finset.mem_Ioc]; omega
  have h := hs hd he hde hsd hse hz hD (A:=N-1) (B:=2*N-1) (by omega) (by omega)
  dsimp only at h ⊢
  rw [smoothPairDyadicCount,hi,smoothPairModelMass,smoothPair_sieve_density_eq_model hd he hde hsd hse]
  change |((smoothPairStarts (N-1) (2*N-1) z d e).card:ℝ)-_| ≤ _
  rw [Nat.cast_sub hN0,Nat.cast_sub h2N,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  convert h using 1 <;> congr 1 <;> ring

end
end AllScalesEPSElliott
