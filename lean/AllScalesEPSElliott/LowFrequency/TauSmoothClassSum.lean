import AllScalesEPSElliott.LowFrequency.TauSmoothClassLaw
import AllScalesEPSElliott.LowFrequency.TauSmoothClasses
import AllScalesEPSElliott.LowFrequency.SmoothPairAggregation
import AllScalesEPSElliott.LowFrequency.SmoothedModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Finset Set Real Filter
open scoped Classical

noncomputable section

private theorem tau_odd_prime_product {w d : ℕ} (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p ≤ w) :
    oddPart (tau d) = ∏ p ∈ Nat.primesLE w, oddPart (d.factorization p + 1) := by
  have hmul (a b : ℕ) : oddPart (a*b) = oddPart a * oddPart b := Nat.ordCompl_mul a b 2
  have ho : oddPart 1 = 1 := by simp [oddPart]
  have hprod (s : Finset ℕ) (f : ℕ → ℕ) :
      oddPart (∏ p ∈ s, f p) = ∏ p ∈ s, oddPart (f p) := by
    induction s using Finset.induction_on with
    | empty => simp [ho]
    | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.prod_insert ha,hmul,ih]
  have hsub : d.primeFactors ⊆ Nat.primesLE w := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hs p hp,Nat.prime_of_mem_primeFactors hp⟩
  rw [tau,Nat.card_divisors hd,hprod]
  apply Finset.prod_subset hsub
  intro p _ hp
  have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simpa only [hz,zero_add] using ho

private def state (w : ℕ) (j : ℕ × ℕ) : Nat.primesLE w → ℤ := fun p => pairValuation j.1 j.2 p

theorem tau_state_odd_iff {w : ℕ} {j : ℕ × ℕ} (h : admissibleSmoothPair w j) :
    (fun p : Nat.primesLE w => pairValuation j.1 j.2 p) ∈ tauOddEvent w ↔ tauOddMatch j := by
  obtain ⟨h1,h2,hc,hs,ht⟩ := h
  have hv (p : Nat.primesLE w) :
      (-(pairValuation j.1 j.2 p)).toNat = j.1.factorization p ∧
      (pairValuation j.1 j.2 p).toNat = j.2.factorization p := by
    by_cases hpd : (p:ℕ) ∣ j.1
    · have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬(p:ℕ) ∣ j.2 from
        fun he => Nat.not_coprime_of_dvd_of_dvd (Nat.one_lt_of_mem_primesLE p.2) hpd he hc)
      simp [pairValuation,hz]
    · simp [pairValuation,Nat.factorization_eq_zero_of_not_dvd hpd]
  change (∏ p : Nat.primesLE w, oddPart ((-pairValuation j.1 j.2 p).toNat+1)) =
      (∏ p : Nat.primesLE w, oddPart ((pairValuation j.1 j.2 p).toNat+1)) ↔ _
  simp only [fun p => (hv p).1,fun p => (hv p).2]
  rw [Finset.prod_coe_sort (Nat.primesLE w) (fun p => oddPart (j.1.factorization p+1)),
    Finset.prod_coe_sort (Nat.primesLE w) (fun p => oddPart (j.2.factorization p+1)),
    ← tau_odd_prime_product h1 hs,← tau_odd_prime_product h2 ht]
  rfl

/-- The only price for restricting the finite odd-part law to S is the total mass missing from S. -/
theorem tau_smooth_mass_error {w : ℕ} (hw : 0 < w) (S : Finset (ℕ × ℕ))
    (hS : ∀ j ∈ S, admissibleSmoothPair w j) :
    |(∑ j ∈ S, if tauOddMatch j then smoothPairModelMass w j else 0) - cTau| ≤
      (1 - ∑ j ∈ S, smoothPairModelMass w j) + 2/(w:ℝ) := by
  classical
  let μ := independentJumpLaw .total (fun p : Nat.primesLE w => (p:ℕ))
  let probs (p : Nat.primesLE w) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  let _ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  let T := S.image (state w)
  let A := tauOddEvent w
  have inj : Set.InjOn (state w) S := fun i hi j hj hh =>
    admissible_pairValuation_injective (hS i hi) (hS j hj) hh
  have hT : μ.real (T:Set (Nat.primesLE w → ℤ)) = ∑ j ∈ S,smoothPairModelMass w j := by
    rw [← sum_measureReal_singleton,Finset.sum_image inj]
    rfl
  have hA : μ.real A = cTauCut w := (cTauCut_eq_jumpLaw w).symm
  have hAT : μ.real (A ∩ (T:Set _)) =
      ∑ j ∈ S, if tauOddMatch j then smoothPairModelMass w j else 0 := by
    have hs : A ∩ (T:Set _) = ((T.filter (· ∈ A)):Set _) := by ext x; simp [and_comm]
    rw [hs,← sum_measureReal_singleton,Finset.sum_filter,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro j hj
    have hh : state w j ∈ A ↔ tauOddMatch j := tau_state_odd_iff (hS j hj)
    simp only [hh]; rfl
  rw [← hAT,← hT]
  refine (abs_sub_le _ (μ.real A) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono Set.inter_subset_left)),neg_sub]
    have hh := measureReal_sdiff (μ:=μ) (show A ∩ (T : Set _) ⊆ A from Set.inter_subset_left)
      (Set.to_countable _ |>.measurableSet)
    rw [← hh,← probReal_univ (μ:=μ),← measureReal_compl (μ:=μ) (T.measurableSet)]
    exact measureReal_mono (by intro x hx hmem; exact hx.2 ⟨hx.1,hmem⟩)
  · rw [hA,abs_sub_comm]
    exact cTau_truncation_error hw

private theorem gaussian_shift {U H : ℝ} (hU : 0 < U) {m : ℤ} (hm : |(m:ℝ)| ≤ 2*log H) :
    |latticeGaussianMass U m - latticeGaussianMass U 0| ≤
      latticeGaussianMass U 0 * (log H)^2 / U := by
  let b := (m:ℝ)^2/(4*U)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have gpos : 0 ≤ latticeGaussianMass U 0 := by unfold latticeGaussianMass; positivity
  have hval : latticeGaussianMass U m = latticeGaussianMass U 0 * exp (-b) := by
    simp [latticeGaussianMass,b,div_eq_mul_inv,mul_comm]
  have hsmall : exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  have hl : 1-exp (-b) ≤ b := by linarith only [Real.add_one_le_exp (-b)]
  have hbnd : b ≤ (log H)^2/U := by
    have hpow := mul_self_le_mul_self (abs_nonneg (m:ℝ)) hm
    rw [← sq, sq_abs] at hpow
    dsimp [b]
    rw [div_le_div_iff₀ (by positivity) hU]
    nlinarith only [mul_le_mul_of_nonneg_right hpow hU.le]
  rw [hval,← mul_sub_one,abs_mul,abs_of_nonneg gpos,
    abs_of_nonpos (sub_nonpos.mpr hsmall),neg_sub, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hl.trans hbnd) gpos

/-- Sum the smoothed large-prime LLT over the retained odd-part classes. Every error is
weighted by the exact tiny-prime atom probability. -/
theorem tau_smooth_model_sum {w : ℕ} (hw : 0 < w) {U H T δ : ℝ} (hU : 0 < U)
    (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S, admissibleSmoothPair w j)
    (htr : ∀ j ∈ S, tauOddMatch j → j ∈ tauClasses T H)
    (G : ℤ → ℂ) (hG : ∀ m, ‖G m - (latticeGaussianMass U m:ℂ)‖ ≤ δ) :
    ‖(∑ j ∈ S, if tauOddMatch j then (smoothPairModelMass w j:ℂ)*G (tauClassShift j) else 0) -
        ((cTau*latticeGaussianMass U 0:ℝ):ℂ)‖ ≤
      δ + latticeGaussianMass U 0 * (log H)^2 / U +
        latticeGaussianMass U 0 * ((1-∑ j ∈ S,smoothPairModelMass w j)+2/(w:ℝ)) := by
  let W (j : ℕ × ℕ) := if tauOddMatch j then smoothPairModelMass w j else 0
  let g := latticeGaussianMass U 0
  have hg : 0 ≤ g := by unfold g latticeGaussianMass; positivity
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hG 0)
  let E := δ + g * (log H)^2 / U
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW (j : ℕ × ℕ) : 0 ≤ W j := by unfold W; split; exacts [measureReal_nonneg,le_rfl]
  have hW1 : ∑ j ∈ S, W j ≤ 1 := by
    refine (Finset.sum_le_sum (s:=S) (g:=smoothPairModelMass w) (fun j _ => ?_)).trans
      (smoothPairModelMass_sum_le_one S hS)
    unfold W; split; exacts [le_rfl,measureReal_nonneg]
  have hsum : ‖∑ j ∈ S, ((W j:ℂ)*(G (tauClassShift j)-(g:ℂ)))‖ ≤ E := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ j ∈ S, W j * E := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW j)]
        by_cases hm : tauOddMatch j
        · apply mul_le_mul_of_nonneg_left _ (hW j)
          refine (norm_sub_le_norm_sub_add_norm_sub _ (latticeGaussianMass U (tauClassShift j):ℂ) _).trans
            (add_le_add (hG _) ?_)
          simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
            gaussian_shift hU (tauClassShift_bound (htr j hj hm))
        · simp [W,hm]
      _ = (∑ j ∈ S,W j)*E := (Finset.sum_mul ..).symm
      _ ≤ E := mul_le_of_le_one_left hE hW1
  have heq : (∑ j ∈ S, if tauOddMatch j then (smoothPairModelMass w j:ℂ)*G (tauClassShift j) else 0) =
      ∑ j ∈ S, (W j:ℂ)*G (tauClassShift j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : tauOddMatch j <;> simp [W,h]
  have hmass := tau_smooth_mass_error hw S hS
  change |(∑ j ∈ S,W j)-cTau| ≤ _ at hmass
  rw [heq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((∑ j ∈ S,W j)*g:ℝ):ℂ) _).trans
    (add_le_add ?_ ?_)
  · convert hsum using 2
    push_cast
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hg,mul_comm]
    exact mul_le_mul_of_nonneg_left hmass hg

open scoped SchwartzMap

/-- The actual smoothed model on (w,z] may be substituted in the class sum uniformly on
the paper's dyadic range. -/
theorem tau_smoothed_independent_classes (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) (h0 : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, sqrt X/2 ≤ x → x ≤ X →
      let U := log (log X)
      let R := U^(1/4:ℝ)
      ∀ {w : ℕ}, 0 < w → (w:ℝ) ≤ U → ∀ (T H : ℝ) (S : Finset (ℕ × ℕ)),
      (∀ j ∈ S, admissibleSmoothPair w j) →
      (∀ j ∈ S, tauOddMatch j → j ∈ tauClasses T H) →
      let band := modelPrimeBand w (lowPrimeCutoff x U)
      let M := primeModelSum .total (fun p : band => (p:ℕ))
      ‖(∑ j ∈ S, if tauOddMatch j then (smoothPairModelMass w j:ℂ) *
          smoothedPointMass M η R (tauClassShift j) else 0) - ((cTau*latticeGaussianMass U 0:ℝ):ℂ)‖ ≤
        K*R/U + latticeGaussianMass U 0 * (log H)^2/U +
          latticeGaussianMass U 0 * ((1-∑ j ∈ S,smoothPairModelMass w j)+2/(w:ℝ)) := by
  obtain ⟨K,hK,he⟩ := smoothed_independent_band hM η h0 hsupp
  refine ⟨K,hK,?_⟩
  filter_upwards [he,(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ)]
    with X hX hU
  intro x hx hx' U R w hw hwU T H S hS htr band M
  exact tau_smooth_model_sum hw hU S hS htr (smoothedPointMass M η R)
    (fun m => (hX x hx hx' w hwU .total m).1)

end
end AllScalesEPSElliott
