import AllScalesEPSElliott.LowFrequency.SmoothPairSieveModel
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory

noncomputable section

/-- Both prescribed parts are positive, smooth and coprime. -/
def admissibleSmoothPair (z : ℕ) (j : ℕ × ℕ) : Prop :=
  j.1 ≠ 0 ∧ j.2 ≠ 0 ∧ j.1.Coprime j.2 ∧
    (∀ p ∈ j.1.primeFactors, p ≤ z) ∧ (∀ p ∈ j.2.primeFactors, p ≤ z)

theorem admissible_pairValuation_injective {z : ℕ} {i j : ℕ × ℕ} (hi : admissibleSmoothPair z i)
    (hj : admissibleSmoothPair z j) (h : (fun p : Nat.primesLE z => pairValuation i.1 i.2 p) =
      (fun p : Nat.primesLE z => pairValuation j.1 j.2 p)) : i = j := by
  have hv (p : ℕ) :
      i.1.factorization p = j.1.factorization p ∧ i.2.factorization p = j.2.factorization p := by
    by_cases hp : p ∈ Nat.primesLE z
    · have heq := congrFun h ⟨p,hp⟩
      change (i.2.factorization p:ℤ)-i.1.factorization p =
        (j.2.factorization p:ℤ)-j.1.factorization p at heq
      have zero (k : ℕ × ℕ) (hk : admissibleSmoothPair z k) :
          k.1.factorization p = 0 ∨ k.2.factorization p = 0 := by
        by_cases hd : p ∣ k.1
        · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd fun hd' =>
            Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primesLE hp).one_lt hd hd' hk.2.2.1)
        · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
      rcases zero i hi with h1|h1 <;> rcases zero j hj with h2|h2 <;> omega
    · have hz {a : ℕ} (hs : ∀ p ∈ a.primeFactors, p ≤ z) : a.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro he
        exact hp (Nat.mem_primesLE.mpr ⟨hs p he,Nat.prime_of_mem_primeFactors he⟩)
      rw [hz hi.2.2.2.1,hz hj.2.2.2.1,hz hi.2.2.2.2,hz hj.2.2.2.2]
      exact ⟨rfl,rfl⟩
  exact Prod.ext (Nat.eq_of_factorization_eq hi.1 hj.1 (fun p => (hv p).1))
    (Nat.eq_of_factorization_eq hi.2.1 hj.2.1 (fun p => (hv p).2))

/-- Distinct smooth pairs are disjoint atoms, so their total main-term mass is at most one. -/
theorem smoothPairModelMass_sum_le_one {z : ℕ} (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, admissibleSmoothPair z j) :
    ∑ j ∈ S, smoothPairModelMass z j ≤ 1 := by
  classical
  let T (j : ℕ × ℕ) := (fun p : Nat.primesLE z => pairValuation j.1 j.2 p)
  let μ := independentJumpLaw .total (fun p : Nat.primesLE z => (p:ℕ))
  let probs (p : Nat.primesLE z) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  let _ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  change (∑ j ∈ S, μ.real {T j}) ≤ 1
  rw [← Finset.sum_image (g := T) (f := fun x => μ.real {x})
    (fun i hi j hj heq => admissible_pairValuation_injective (hS i hi) (hS j hj) heq), sum_measureReal_singleton]
  exact measureReal_le_one

/-- Total absolute sieve discrepancy on any retained subfamily. Its size multiplies only
the endpoint and sieve-level remainders. -/
theorem smoothPairSieve_l1 (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ {N z : ℕ} (S : Finset (ℕ × ℕ)),
      (∀ j ∈ S, admissibleSmoothPair z j ∧ j.1*j.2 < N) →
      2 ≤ z → ∀ {D : ℝ}, (z:ℝ) < D →
      (∑ j ∈ S, |(smoothPairDyadicCount N z j : ℝ)-N*smoothPairModelMass z j|) ≤
        c*((N+S.card:ℝ)*exp (-(log D/log z)) + S.card*(D*log D)) + S.card := by
  obtain ⟨c,hc,hs⟩ := smoothPairSieve_dyadic input
  refine ⟨c,hc,?_⟩
  intro N z S hS hz D hD
  let E := exp (-(log D/log z))
  have hem (j : ℕ × ℕ) (hj : j ∈ S) :
      |(smoothPairDyadicCount N z j : ℝ)-N*smoothPairModelMass z j| ≤
        c*((N*smoothPairModelMass z j+1)*E+D*log D)+1 := by
    obtain ⟨⟨hd,he,hde,hsd,hse⟩,hN⟩ := hS j hj
    refine (hs hd he hde hsd hse hz hN hD).trans ?_
    have hV : smoothPairProduct z j.1 j.2 ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro p hp
        have hpr : 2 ≤ (p:ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        split_ifs <;> rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (p:ℝ)),one_mul] <;> linarith
      · intro p _; split_ifs <;> exact sub_le_self _ (by positivity)
    gcongr
  have hsum := Finset.sum_le_sum hem
  have hmass := smoothPairModelMass_sum_le_one S (fun j hj => (hS j hj).1)
  have hfin : (∑ j ∈ S, (c*((N*smoothPairModelMass z j+1)*E+D*log D)+1)) =
      c*((N*(∑ j ∈ S,smoothPairModelMass z j)+S.card)*E + S.card*(D*log D))+S.card := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    ring
  refine hsum.trans ?_
  rw [hfin]
  have hnm : (N:ℝ)*(∑ j ∈ S,smoothPairModelMass z j) ≤ N := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)
  change _ ≤ c*((N+S.card:ℝ)*E+S.card*(D*log D))+S.card
  gcongr

private theorem truncated_card {N : ℕ} {v : ℝ} (hv : 8 ≤ v) (hN : 1 < (N:ℝ))
    (S : Finset (ℕ × ℕ)) (hs : ∀ j ∈ S,
      0 < j.1 ∧ 0 < j.2 ∧ (j.1:ℝ) ≤ N^(1/v:ℝ) ∧ (j.2:ℝ) ≤ N^(1/v:ℝ)) :
    (S.card : ℝ) ≤ (N:ℝ)^(1/4:ℝ) ∧ ∀ j ∈ S, j.1*j.2 < N := by
  let T := (N:ℝ)^(1/v:ℝ)
  have hs' : S ⊆ (Icc 1 ⌊T⌋₊) ×ˢ (Icc 1 ⌊T⌋₊) := by
    intro j hj
    obtain ⟨h1,h2,h3,h4⟩ := hs j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1,Nat.le_floor h3⟩,
      Finset.mem_Icc.mpr ⟨h2,Nat.le_floor h4⟩⟩
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hq : T*T ≤ (N:ℝ)^(1/4:ℝ) := by
    dsimp [T]
    rw [← Real.rpow_add (zero_lt_one.trans hN)]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    have : 1/v ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hv
    linarith only [this]
  constructor
  · have hn : S.card ≤ ⌊T⌋₊ * ⌊T⌋₊ := by simpa [Nat.card_Icc] using Finset.card_le_card hs'
    refine (show (S.card:ℝ) ≤ (⌊T⌋₊:ℝ)*(⌊T⌋₊:ℝ) by exact_mod_cast hn).trans ?_
    exact (mul_le_mul (Nat.floor_le hT) (Nat.floor_le hT) (Nat.cast_nonneg _) hT).trans hq
  · intro j hj
    obtain ⟨_,_,h1,h2⟩ := hs j hj
    have hh := (mul_le_mul h1 h2 (Nat.cast_nonneg _) hT).trans hq
    have hk : (N:ℝ)^(1/4:ℝ) < N := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num : (1/4:ℝ)<1)
    exact_mod_cast hh.trans_lt hk

/-- Stage-scale total variation on the retained pairs. Here v = R^(1/4),
z ≤ N^(1/v²), and both prescribed parts are at most N^(1/v). -/
theorem smoothPairSieve_truncated_l1 (input : FundamentalSieveLemmaInput) :
    ∃ K > (0:ℝ), ∀ {N z : ℕ} {v : ℝ}, 8 ≤ v → v ≤ log N / 4 →
      2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) →
      ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleSmoothPair z j ∧
        (j.1:ℝ) ≤ N^(1/v:ℝ) ∧ (j.2:ℝ) ≤ N^(1/v:ℝ)) →
      (∑ j ∈ S, |(smoothPairDyadicCount N z j : ℝ)-N*smoothPairModelMass z j|) ≤
        K * N * exp (-v) := by
  obtain ⟨c,hc,he⟩ := smoothPairSieve_l1 input
  refine ⟨3*c+1,by positivity,?_⟩
  intro N z v hv hvN hz hzc S hS
  have hv0 : 0 < v := by linarith only [hv]
  have hl : 0 < log N := by linarith only [hv,hvN]
  have hN : 1 < (N:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hl
  have hN0 := zero_lt_one.trans hN
  have hz1 : 1 < (z:ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hzlog := Real.log_pos hz1
  let D := (N:ℝ)^(1/4:ℝ)
  have hDlog : log D = log N / 4 := by dsimp [D]; rw [Real.log_rpow hN0]; ring
  have hd1 : 1 ≤ D := Real.one_le_rpow hN.le (by norm_num)
  have hDpos := zero_lt_one.trans_le hd1
  have h10 : 1/v^2 < 1/4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hv0) (by norm_num)]
    nlinarith only [hv,sq_nonneg (v-8)]
  have hD : (z:ℝ) < D := hzc.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN h10)
  obtain ⟨hcard,hp⟩ := truncated_card hv hN S
    (fun j hj => ⟨Nat.pos_of_ne_zero (hS j hj).1.1, Nat.pos_of_ne_zero (hS j hj).1.2.1,
      (hS j hj).2⟩)
  have hraw := he S (fun j hj => ⟨(hS j hj).1,hp j hj⟩) hz hD
  have ht := Real.log_le_log (zero_lt_one.trans hz1) hzc
  rw [Real.log_rpow hN0] at ht
  have hE : exp (-(log D/log z)) ≤ exp (-v) := by
    rw [Real.exp_le_exp,neg_le_neg_iff, le_div_iff₀ hzlog, hDlog]
    calc
      _ ≤ v*((1/v^2)*log N) := mul_le_mul_of_nonneg_left ht hv0.le
      _ = log N/v := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hl.le (by norm_num) (by linarith only [hv])
  have hcard' : (S.card:ℝ) ≤ N := hcard.trans (by
    simpa [D] using Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (1/4:ℝ) ≤ 1))
  have hlogD := Real.log_le_self hDpos.le
  have hDcube : D * (D*D) ≤ (N:ℝ) * exp (-v) := by
    have help : D*D*D*exp v ≤ (N:ℝ) := by
      rw [← Real.exp_log hDpos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.le_log_iff_exp_le hN0, hDlog]
      linarith only [hvN]
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos v)]
    linarith only [help]
  have hpE : (S.card:ℝ)*(D*log D) ≤ (N:ℝ)*exp (-v) := by
    refine (mul_le_mul hcard (mul_le_mul_of_nonneg_left hlogD hDpos.le)
      (mul_nonneg hDpos.le (Real.log_nonneg hd1)) hDpos.le).trans hDcube
  have hcE : (S.card:ℝ) ≤ (N:ℝ)*exp (-v) := by
    have h1 : 1 ≤ D*D := one_le_mul_of_one_le_of_one_le hd1 hd1
    exact hcard.trans ((le_mul_of_one_le_right hDpos.le h1).trans hDcube)
  have he1 := mul_le_mul (add_le_add_left hcard' (N:ℝ)) hE (Real.exp_pos _).le
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine hraw.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he1 hpE) hc.le,hcE]

end
end AllScalesEPSElliott
