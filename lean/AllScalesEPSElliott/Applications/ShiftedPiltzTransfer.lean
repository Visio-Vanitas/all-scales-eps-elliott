import AllScalesEPSElliott.Applications.ShiftedPiltzPositivity
import AllScalesEPSElliott.Applications.ShiftedBigOmegaModel
import AllScalesEPSElliott.LowFrequency.TauArithmeticModelTail
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Good-prime retained classes, shift bounds, and model-mass comparison for the shifted
`k`-fold Piltz divisor equation `d_k(n) = d_k(n + h)` on `n ≡ b [ZMOD l]` (`k ≥ 2, h ≥ 1, l ≥ 1`).
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical

noncomputable section

/-- Good-prime admissible pair `(d, e)`: positive, coprime, and supported on `shiftedPrimes w l h`. -/
def goodAdmissible (w l h : ℕ) (j : ℕ × ℕ) : Prop :=
  j.1 ≠ 0 ∧ j.2 ≠ 0 ∧ j.1.Coprime j.2 ∧
  (∀ p ∈ j.1.primeFactors, p ∈ shiftedPrimes w l h) ∧
  (∀ p ∈ j.2.primeFactors, p ∈ shiftedPrimes w l h)

/-- Retained good-prime pairs `(d, e)` with `1 ≤ d, e ≤ T` and `τ(d), τ(e) ≤ H`. -/
def goodRetainedPairs (w l h : ℕ) (T H : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊T⌋₊) ×ˢ (Finset.Icc 1 ⌊T⌋₊)).filter fun j =>
    goodAdmissible w l h j ∧ (tau j.1 : ℝ) ≤ H ∧ (tau j.2 : ℝ) ≤ H

/-- Conditional `k`-core agreement for `Q`-profile `ac` and good-prime pair `j`. -/
def piltzGoodCoreMatch (k l h : ℕ) (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (j : ℕ × ℕ) : Prop :=
  kCore k (badPiltzProd k l h ac.1 * piltzDivisor k j.1) =
  kCore k (badPiltzProd k l h ac.2 * piltzDivisor k j.2)

/-- Required rough difference `Ω_{>w}(n+h) - Ω_{>w}(n)` for `Q`-profile `ac` and good-prime pair `j`. -/
def piltzGoodShift (k l h : ℕ) (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (j : ℕ × ℕ) : ℤ :=
  (kVal k (badPiltzProd k l h ac.1 * piltzDivisor k j.1) : ℤ) -
  kVal k (badPiltzProd k l h ac.2 * piltzDivisor k j.2)

/-- Good-prime retained pairs satisfying the conditional `k`-core match for profile `ac`. -/
def piltzGoodRetained (k l h w : ℕ) (T H : ℝ) (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) :
    Finset (ℕ × ℕ) :=
  (goodRetainedPairs w l h T H).filter (piltzGoodCoreMatch k l h ac)

/-- Good-prime model atom mass for pair `j` under `independentJumpLaw .total` on `shiftedPrimes w l h`. -/
def goodPairModelMass (w l h : ℕ) (j : ℕ × ℕ) : ℝ :=
  (independentJumpLaw .total (fun p : shiftedPrimes w l h => (p : ℕ))).real {shiftedSmoothState w l h j}

/-- Shifted rough `Ω`-difference `Ω_{>w}(n + h) - Ω_{>w}(n)`. -/
def tauRoughDiffShift (w h n : ℕ) : ℤ :=
  (bigOmegaAbove w (n + h) : ℤ) - bigOmegaAbove w n

/-- Class-indexed test function on good-prime smooth pairs `shiftedSmoothPair w l h n`. -/
def goodClassTest (w l h : ℕ) (S : Finset (ℕ × ℕ)) (G : ℕ × ℕ → ℤ → ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  if shiftedSmoothPair w l h n ∈ S then G (shiftedSmoothPair w l h n) m else 0

theorem goodAdmissible_injective {w l h : ℕ} {i j : ℕ × ℕ}
    (hi : goodAdmissible w l h i) (hj : goodAdmissible w l h j)
    (heq : shiftedSmoothState w l h i = shiftedSmoothState w l h j) : i = j := by
  have hval (q : ℕ × ℕ) (hq : goodAdmissible w l h q) (p : shiftedPrimes w l h) :
      (-(pairValuation q.1 q.2 p)).toNat = q.1.factorization p ∧
      (pairValuation q.1 q.2 p).toNat = q.2.factorization p := by
    by_cases hpd : (p : ℕ) ∣ q.1
    · have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬(p : ℕ) ∣ q.2 from fun he =>
        Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1).one_lt hpd he hq.2.2.1)
      simp [pairValuation, hz]
    · simp [pairValuation, Nat.factorization_eq_zero_of_not_dvd hpd]
  have hfac1 : i.1.factorization = j.1.factorization := by
    ext p
    by_cases hp : p ∈ shiftedPrimes w l h
    · have h1 := (hval i hi ⟨p, hp⟩).1; have h2 := (hval j hj ⟨p, hp⟩).1
      have hst : pairValuation i.1 i.2 p = pairValuation j.1 j.2 p := congrFun heq ⟨p, hp⟩
      rw [← h1, ← h2, hst]
    · have h0i : i.1.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h => hp (hi.2.2.2.1 p h)
      have h0j : j.1.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h => hp (hj.2.2.2.1 p h)
      rw [h0i, h0j]
  have hfac2 : i.2.factorization = j.2.factorization := by
    ext p
    by_cases hp : p ∈ shiftedPrimes w l h
    · have h1 := (hval i hi ⟨p, hp⟩).2; have h2 := (hval j hj ⟨p, hp⟩).2
      have hst : pairValuation i.1 i.2 p = pairValuation j.1 j.2 p := congrFun heq ⟨p, hp⟩
      rw [← h1, ← h2, hst]
    · have h0i : i.2.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h => hp (hi.2.2.2.2 p h)
      have h0j : j.2.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h => hp (hj.2.2.2.2 p h)
      rw [h0i, h0j]
  exact Prod.ext (Nat.eq_of_factorization_eq hi.1 hj.1 (fun p => congrFun (congrArg DFunLike.coe hfac1) p))
    (Nat.eq_of_factorization_eq hi.2.1 hj.2.1 (fun p => congrFun (congrArg DFunLike.coe hfac2) p))

theorem shiftedSmoothPair_goodAdmissible {w l h n : ℕ} (hn : 0 < n) :
    goodAdmissible w l h (shiftedSmoothPair w l h n) := by
  refine ⟨(smoothPartOn_pos' _ _).ne', (smoothPartOn_pos' _ _).ne', ?_, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hpr, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
    change p ∣ smoothPartOn (shiftedPrimes w l h) n at hp1
    change p ∣ smoothPartOn (shiftedPrimes w l h) (n + h) at hp2
    have hpS : p ∈ shiftedPrimes w l h := by
      have hpos : 0 < (smoothPartOn (shiftedPrimes w l h) n).factorization p :=
        (hpr.pow_dvd_iff_le_factorization (smoothPartOn_pos' _ _).ne').mp (by simpa using hp1)
      rw [smoothPartOn_factorization hn.ne'] at hpos; by_contra hnot; simp [hnot] at hpos
    have hdn : p ∣ n := hp1.trans (smoothPartOn_dvd _ n)
    have hdnh : p ∣ n + h := hp2.trans (smoothPartOn_dvd _ (n + h))
    have hdh : p ∣ h := (Nat.dvd_add_right hdn).mp hdnh
    exact (mem_filter.mp hpS).2 (dvd_mul_of_dvd_right hdh l)
  · intro p hp
    have hne : (smoothPartOn (shiftedPrimes w l h) n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [smoothPartOn_factorization hn.ne'] at hne; by_contra hnot; simp [hnot] at hne
  · intro p hp
    have hne : (smoothPartOn (shiftedPrimes w l h) (n + h)).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [smoothPartOn_factorization (by omega)] at hne; by_contra hnot; simp [hnot] at hne

theorem piltzGoodShift_bound {k l h w T_Q : ℕ} {T H : ℝ} (hk : 2 ≤ k) (_hH : 1 ≤ H) (hTQ : 2 ≤ T_Q)
    {ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)} (hac : ac ∈ badProfiles l h T_Q)
    {j : ℕ × ℕ} (hj : j ∈ goodRetainedPairs w l h T H) :
    |(piltzGoodShift k l h ac j : ℝ)| ≤
      2 * ((k - 1 : ℕ) : ℝ) * (((badPrimes l h).card : ℝ) * log (2 * (T_Q : ℝ)) + log H) := by
  obtain ⟨_, ha, h1, h2⟩ := mem_filter.mp hj
  have hk1 : 1 ≤ k := by omega
  have hbad_le (a : badPrimes l h → ℕ) (ha_mem : a ∈ badExps l h T_Q) :
      (badPiltzProd k l h a : ℝ) ≤ (2 * (T_Q : ℝ)) ^ ((k - 1) * (badPrimes l h).card) := by
    have hpt (p : badPrimes l h) : Nat.choose (a p + k - 1) (k - 1) ≤ (2 * T_Q) ^ (k - 1) := by
      have hpr := Nat.prime_of_mem_primeFactors p.2
      have hlog : a p ≤ Nat.log (p : ℕ) T_Q := Finset.mem_Iic.mp (Fintype.mem_piFinset.mp ha_mem p)
      have hpow : (p : ℕ) ^ (a p) ≤ T_Q :=
        (Nat.pow_le_pow_right hpr.pos hlog).trans (Nat.pow_log_le_self (p : ℕ) (by omega))
      have ha_le : a p + 1 ≤ 2 * T_Q := by
        have h2a : a p < 2 ^ (a p) := Nat.lt_two_pow_self
        have h2p : 2 ^ (a p) ≤ (p : ℕ) ^ (a p) := Nat.pow_le_pow_left hpr.two_le _
        omega
      calc Nat.choose (a p + k - 1) (k - 1)
          = Nat.choose (a p + (k - 1)) (k - 1) := by congr 1; omega
        _ ≤ (a p + 1) ^ (k - 1) := choose_add_le_pow (a p) (k - 1)
        _ ≤ (2 * T_Q) ^ (k - 1) := Nat.pow_le_pow_left ha_le _
    have hprod : badPiltzProd k l h a ≤ ((2 * T_Q) ^ (k - 1)) ^ (badPrimes l h).card := by
      unfold badPiltzProd
      calc ∏ p : badPrimes l h, Nat.choose (a p + k - 1) (k - 1)
          ≤ ∏ _p : badPrimes l h, (2 * T_Q) ^ (k - 1) := Finset.prod_le_prod fun p _ => hpt p
        _ = ((2 * T_Q) ^ (k - 1)) ^ (badPrimes l h).card := by simp
    rw [← pow_mul] at hprod; exact_mod_cast hprod
  have hside (a : badPrimes l h → ℕ) (ha_mem : a ∈ badExps l h T_Q) (d : ℕ) (hd : d ≠ 0) (htau : (tau d : ℝ) ≤ H) :
      (kVal k (badPiltzProd k l h a * piltzDivisor k d) : ℝ) ≤
        2 * ((k - 1 : ℕ) : ℝ) * (((badPrimes l h).card : ℝ) * log (2 * (T_Q : ℝ)) + log H) := by
    set m := badPiltzProd k l h a * piltzDivisor k d
    have hm_pos : 0 < m := Nat.mul_pos (badPiltzProd_pos hk1 a) (piltzDivisor_pos hk1 hd)
    obtain ⟨hspec, _⟩ := kVal_spec hk hm_pos.ne'
    have hcore_pos : 1 ≤ kCore k m := by
      by_contra h0; have : kCore k m = 0 := by omega
      rw [this, mul_zero] at hspec; exact hm_pos.ne' hspec.symm
    have hpow_le : k ^ kVal k m ≤ m := by
      calc k ^ kVal k m = k ^ kVal k m * 1 := (mul_one _).symm
        _ ≤ k ^ kVal k m * kCore k m := Nat.mul_le_mul_left _ hcore_pos
        _ = m := hspec
    have hdm : (piltzDivisor k d : ℝ) ≤ H ^ (k - 1) :=
      (by exact_mod_cast piltzDivisor_le_tau_pow k d hk1 : (piltzDivisor k d : ℝ) ≤ (tau d : ℝ) ^ (k - 1)).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) htau _)
    have hm_le : ((k : ℝ) ^ kVal k m) ≤ (2 * (T_Q : ℝ)) ^ ((k - 1) * (badPrimes l h).card) * H ^ (k - 1) := by
      calc ((k : ℝ) ^ kVal k m) ≤ (m : ℝ) := by exact_mod_cast hpow_le
        _ = (badPiltzProd k l h a : ℝ) * (piltzDivisor k d : ℝ) := by push_cast [m]; rfl
        _ ≤ _ := mul_le_mul (hbad_le a ha_mem) hdm (Nat.cast_nonneg _) (by positivity)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hl := Real.log_le_log (pow_pos (by linarith) _) hm_le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
      (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans (Real.log_le_log (by norm_num) hk2)
    have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (kVal k m))
    push_cast at hl; linarith only [hl, hh]
  obtain ⟨ha1, ha2⟩ := mem_product.mp hac
  unfold piltzGoodShift; push_cast; rw [abs_le]
  constructor <;> linarith only [hside ac.1 ha1 j.1 ha.1 h1, hside ac.2 ha2 j.2 ha.2.1 h2,
    Nat.cast_nonneg (α := ℝ) (kVal k (badPiltzProd k l h ac.1 * piltzDivisor k j.1)),
    Nat.cast_nonneg (α := ℝ) (kVal k (badPiltzProd k l h ac.2 * piltzDivisor k j.2))]

/-! ### Good-prime model mass vs. `cPiltzCond` and tail transfer from `tauRetainedPairs` -/

private def totalJumpLaw (S : Finset ℕ) := independentJumpLaw .total (fun p : S => (p : ℕ))

private theorem split_jumpLaw (S B : Finset ℕ) (hd : Disjoint S B) (hp : ∀ p ∈ S ∪ B, p.Prime) :
    MeasurePreserving (MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd)
      ((totalJumpLaw S).prod (totalJumpLaw B)) (totalJumpLaw (S ∪ B)) := by
  let ν (i : ℕ) := if i.Prime then jumpLaw .total (i : ℝ)⁻¹ else Measure.dirac (0 : ℤ)
  have (i : ℕ) : IsProbabilityMeasure (ν i) := by
    by_cases hi : i.Prime
    · simp only [ν, hi, ite_true]
      exact jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hi.two_le))
    · simpa only [ν, hi, ite_false] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℤ)))
  simpa only [totalJumpLaw, independentJumpLaw, ν, hp _ (mem_union_left _ (Subtype.property _)),
    hp _ (mem_union_right _ (Subtype.property _)), hp _ (Subtype.property _), ite_true]
    using measurePreserving_piFinsetUnion hd ν

theorem goodPairModelMass_sum_le_one (w l h : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, goodAdmissible w l h j) :
    ∑ j ∈ S, goodPairModelMass w l h j ≤ 1 := by
  let ν := totalJumpLaw (shiftedPrimes w l h)
  let probs (p : shiftedPrimes w l h) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1).two_le))
  let _ : IsProbabilityMeasure ν := by unfold ν totalJumpLaw independentJumpLaw; infer_instance
  have hinj : Set.InjOn (shiftedSmoothState w l h) S := fun i hi j hj hh => goodAdmissible_injective (hS i hi) (hS j hj) hh
  have heq : (∑ j ∈ S, goodPairModelMass w l h j) = ν.real ((S.image (shiftedSmoothState w l h)) : Set _) := by
    rw [← sum_measureReal_singleton, Finset.sum_image hinj]; rfl
  rw [heq, ← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)

private theorem restrict_jumpLaw_measurePreserving {S T : Finset ℕ} (hST : S ⊆ T) (hp : ∀ p ∈ T, p.Prime) :
    MeasurePreserving (fun (x : T → ℤ) (p : S) => x ⟨p.1, hST p.2⟩) (totalJumpLaw T) (totalJumpLaw S) := by
  let B := T \ S
  have hd : Disjoint S B := Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have hun : S ∪ B = T := union_sdiff_of_subset hST
  have hpSB : ∀ p ∈ S ∪ B, p.Prime := fun p hp' => hp p (hun ▸ hp')
  let probsS (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p (hST p.2)).two_le))
  let probsB (p : B) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p (mem_sdiff.mp p.2).1).two_le))
  let _ : IsProbabilityMeasure (totalJumpLaw S) := by unfold totalJumpLaw independentJumpLaw; infer_instance
  let _ : IsProbabilityMeasure (totalJumpLaw B) := by unfold totalJumpLaw independentJumpLaw; infer_instance
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd
  let castT : (T → ℤ) → (↥(S ∪ B) → ℤ) := fun x p => x ⟨p.1, hun ▸ p.2⟩
  have hcast : MeasurePreserving castT (totalJumpLaw T) (totalJumpLaw (S ∪ B)) := by
    refine ⟨measurable_of_countable _, ?_⟩
    have heqT : ∀ (T' : Finset ℕ) (h : S ∪ B = T'),
        (totalJumpLaw T').map (fun (x : T' → ℤ) (p : ↥(S ∪ B)) => x ⟨p.1, h ▸ p.2⟩) = totalJumpLaw (S ∪ B) := by
      intro T' h; subst h; simp
    exact heqT T hun
  have hcomp := (MeasureTheory.measurePreserving_fst (μ := totalJumpLaw S) (ν := totalJumpLaw B)).comp
    ((split_jumpLaw S B hd hpSB).symm.comp hcast)
  have hfun : (Prod.fst ∘ (e.symm ∘ castT)) = fun (x : T → ℤ) (p : S) => x ⟨p.1, hST p.2⟩ := by
    ext x p
    change (e.symm (castT x)).1 p = x ⟨p.1, hST p.2⟩
    have h1 := Equiv.piFinsetUnion_left (fun _ : ℕ => ℤ) hd (f := (e.symm (castT x)).1) (g := (e.symm (castT x)).2) p.2 (mem_union_left B p.2)
    have h2 : e (e.symm (castT x)) ⟨p.1, mem_union_left B p.2⟩ = castT x ⟨p.1, mem_union_left B p.2⟩ := by
      rw [e.apply_symm_apply]
    exact h1.symm.trans h2
  rwa [hfun] at hcomp

theorem goodPairModelMass_sum_ge_tauRetained (w l h : ℕ) (T H : ℝ) :
    ∑ j ∈ tauRetainedPairs w T H, smoothPairModelMass w j ≤
      ∑ j ∈ goodRetainedPairs w l h T H, goodPairModelMass w l h j := by
  let W := shiftedPrimes w l h
  have hsub : W ⊆ Nat.primesLE w := filter_subset _ _
  let probsAll (p : Nat.primesLE w) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE p.2).two_le))
  let probsW (p : W) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE (hsub p.2)).two_le))
  let _ : IsProbabilityMeasure (totalJumpLaw (Nat.primesLE w)) := by unfold totalJumpLaw independentJumpLaw; infer_instance
  let _ : IsProbabilityMeasure (totalJumpLaw W) := by unfold totalJumpLaw independentJumpLaw; infer_instance
  let res : (Nat.primesLE w → ℤ) → (W → ℤ) := fun x p => x ⟨p.1, hsub p.2⟩
  have hmp_res : MeasurePreserving res (totalJumpLaw (Nat.primesLE w)) (totalJumpLaw W) :=
    restrict_jumpLaw_measurePreserving hsub (fun _ hp => Nat.prime_of_mem_primesLE hp)
  let S1 := tauRetainedPairs w T H
  let S2 := goodRetainedPairs w l h T H
  let T1 := S1.image (smoothState w)
  let T2 := S2.image (shiftedSmoothState w l h)
  have hS1 : ∀ j ∈ S1, admissibleSmoothPair w j := fun j hj => (tauRetainedPairs_class hj).1
  have hS2 : ∀ j ∈ S2, goodAdmissible w l h j := fun j hj => (mem_filter.mp hj).2.1
  have hT1 : (totalJumpLaw (Nat.primesLE w)).real (T1 : Set _) = ∑ j ∈ S1, smoothPairModelMass w j := by
    rw [← sum_measureReal_singleton]
    exact (Finset.sum_image (f := fun x => (totalJumpLaw (Nat.primesLE w)).real {x})
      (fun i hi j hj hh => admissible_pairValuation_injective (hS1 i hi) (hS1 j hj) hh))
  have hT2 : (totalJumpLaw W).real (T2 : Set _) = ∑ j ∈ S2, goodPairModelMass w l h j := by
    rw [← sum_measureReal_singleton]
    exact (Finset.sum_image (f := fun x => (totalJumpLaw W).real {x})
      (fun i hi j hj hh => goodAdmissible_injective (hS2 i hi) (hS2 j hj) hh))
  have hpre : (T1 : Set _) ⊆ res ⁻¹' (T2 : Set _) := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨hj_prod, ha, htau1, htau2⟩ := mem_filter.mp hj
    obtain ⟨hj1, hj2⟩ := mem_product.mp hj_prod
    let j' : ℕ × ℕ := (smoothPartOn W j.1, smoothPartOn W j.2)
    have hd1 : j'.1 ∣ j.1 := smoothPartOn_dvd W j.1
    have hd2 : j'.2 ∣ j.2 := smoothPartOn_dvd W j.2
    have hj'_mem : j' ∈ S2 := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPartOn_pos' _ _, (Nat.le_of_dvd (Nat.pos_of_ne_zero ha.1) hd1).trans (Finset.mem_Icc.mp hj1).2⟩,
        Finset.mem_Icc.mpr ⟨smoothPartOn_pos' _ _, (Nat.le_of_dvd (Nat.pos_of_ne_zero ha.2.1) hd2).trans (Finset.mem_Icc.mp hj2).2⟩⟩, ?_, ?_, ?_⟩
      · refine ⟨(smoothPartOn_pos' _ _).ne', (smoothPartOn_pos' _ _).ne', ha.2.2.1.coprime_dvd_left hd1 |>.coprime_dvd_right hd2, ?_, ?_⟩
        · intro p hp
          have hne : (smoothPartOn W j.1).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
          rw [smoothPartOn_factorization ha.1] at hne; by_contra hnot; exact hnot (by simp at hne; exact hne.1)
        · intro p hp
          have hne : (smoothPartOn W j.2).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
          rw [smoothPartOn_factorization ha.2.1] at hne; by_contra hnot; exact hnot (by simp at hne; exact hne.1)
      · exact (show (tau j'.1 : ℝ) ≤ tau j.1 by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ha.1 hd1)).trans htau1
      · exact (show (tau j'.2 : ℝ) ≤ tau j.2 by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ha.2.1 hd2)).trans htau2
    have hres_eq : res (smoothState w j) = shiftedSmoothState w l h j' := by
      ext p; change pairValuation j.1 j.2 p = pairValuation j'.1 j'.2 p
      unfold pairValuation; rw [smoothPartOn_factorization ha.1, smoothPartOn_factorization ha.2.1, ite_eq_left p.2, ite_eq_left p.2]
    exact Set.mem_preimage.mpr (Finset.mem_coe.mpr (mem_image.mpr ⟨j', hj'_mem, hres_eq.symm⟩))
  rw [← hT1, ← hT2]
  have hmp_real : (totalJumpLaw (Nat.primesLE w)).real (res ⁻¹' (T2 : Set _)) = (totalJumpLaw W).real (T2 : Set _) := by
    rw [Measure.real, Measure.real, hmp_res.measure_preimage T2.measurableSet.nullMeasurableSet]
  rw [← hmp_real]
  exact measureReal_mono hpre

theorem piltz_good_mass_error {k l h w : ℕ} (hk : 2 ≤ k) (hw : 0 < w)
    (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, goodAdmissible w l h j) :
    |(∑ j ∈ S, if piltzGoodCoreMatch k l h ac j then goodPairModelMass w l h j else 0) -
      cPiltzCond k l h ac.1 ac.2| ≤
      (1 - ∑ j ∈ S, goodPairModelMass w l h j) + 2 / (w : ℝ) := by
  let W := shiftedPrimes w l h
  let ν := totalJumpLaw W
  let probs (p : W) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1).two_le))
  let _ : IsProbabilityMeasure ν := by unfold ν totalJumpLaw independentJumpLaw; infer_instance
  let st := shiftedSmoothState w l h
  have hp_prod {d : ℕ} (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p ∈ W) :
      piltzDivisor k d = ∏ p ∈ W, Nat.choose (d.factorization p + k - 1) (k - 1) := by
    rw [piltzDivisor, ite_eq_right hd]
    apply Finset.prod_subset hs; intro p _ hp; rw [Finsupp.notMem_support_iff.mp hp, zero_add, Nat.choose_self]
  have hiff (j : ℕ × ℕ) (hj : goodAdmissible w l h j) :
      st j ∈ piltzCondEvent k l h w ac.1 ac.2 ↔ piltzGoodCoreMatch k l h ac j := by
    obtain ⟨h1, h2, hc, hs, ht⟩ := hj
    have hv (p : W) : (-(pairValuation j.1 j.2 p)).toNat = j.1.factorization p ∧
        (pairValuation j.1 j.2 p).toNat = j.2.factorization p := by
      by_cases hpd : (p : ℕ) ∣ j.1
      · have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬(p : ℕ) ∣ j.2 from fun he =>
          Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1).one_lt hpd he hc)
        simp [pairValuation, hz]
      · simp [pairValuation, Nat.factorization_eq_zero_of_not_dvd hpd]
    change kCore k (badPiltzProd k l h ac.1 * ∏ p : W, ((-pairValuation j.1 j.2 p).toNat + k - 1).choose (k - 1)) =
        kCore k (badPiltzProd k l h ac.2 * ∏ p : W, ((pairValuation j.1 j.2 p).toNat + k - 1).choose (k - 1)) ↔ _
    simp only [fun p => (hv p).1, fun p => (hv p).2]
    rw [Finset.prod_coe_sort W (fun p => (j.1.factorization p + k - 1).choose (k - 1)),
      Finset.prod_coe_sort W (fun p => (j.2.factorization p + k - 1).choose (k - 1)),
      ← hp_prod h1 hs, ← hp_prod h2 ht]; rfl
  let T := S.image st; let A := piltzCondEvent k l h w ac.1 ac.2
  have inj : Set.InjOn st S := fun i hi j hj hh => goodAdmissible_injective (hS i hi) (hS j hj) hh
  have hT : ν.real (T : Set _) = ∑ j ∈ S, goodPairModelMass w l h j := by
    rw [← sum_measureReal_singleton]
    exact Finset.sum_image (f := fun x => ν.real {x}) inj
  have hA : ν.real A = cPiltzCondCut k l h w ac.1 ac.2 := (cPiltzCondCut_eq_jumpLaw k l h w ac.1 ac.2).symm
  have hAT : ν.real (A ∩ (T : Set _)) = ∑ j ∈ S, if piltzGoodCoreMatch k l h ac j then goodPairModelMass w l h j else 0 := by
    have hs : A ∩ (T : Set _) = ((T.filter (· ∈ A)) : Set _) := by ext x; simp [and_comm]
    rw [hs, ← sum_measureReal_singleton, Finset.sum_filter, Finset.sum_image inj]
    apply sum_congr rfl; intro j hj
    change (if st j ∈ piltzCondEvent k l h w ac.1 ac.2 then ν.real {st j} else 0) = _
    simp only [hiff j (hS j hj)]; rfl
  rw [← hAT, ← hT]
  refine (abs_sub_le _ (ν.real A) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono Set.inter_subset_left)), neg_sub]
    have hh := measureReal_sdiff (μ := ν) (show A ∩ (T : Set _) ⊆ A from Set.inter_subset_left) (Set.to_countable _).measurableSet
    rw [← hh, ← probReal_univ (μ := ν), ← measureReal_compl (μ := ν) T.measurableSet]
    exact measureReal_mono fun x hx hmem => hx.2 ⟨hx.1, hmem⟩
  · rw [hA, abs_sub_comm]; exact cPiltzCond_truncation_error hk hw ac.1 ac.2

end
end AllScalesEPSElliott
