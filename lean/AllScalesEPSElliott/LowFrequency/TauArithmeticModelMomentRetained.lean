import AllScalesEPSElliott.LowFrequency.TauArithmeticModelMoment
import AllScalesEPSElliott.LowFrequency.TauArithmeticModelMomentDivisor
import AllScalesEPSElliott.LowFrequency.TauArithmeticModelTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open MeasureTheory Finset Filter Real
open scoped Classical

noncomputable section

private def modelPair (w : ℕ) (x : w.primesLE → ℤ) :=
  (tauModelPart w false x,tauModelPart w true x)

private theorem model_pair_admissible (w : ℕ) (x : w.primesLE → ℤ) : admissibleSmoothPair w (modelPair w x) := by
  have hp (i : w.primesLE) := Nat.prime_of_mem_primesLE i.2
  have hn (r : Bool) : tauModelPart w r x ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun p _ => pow_ne_zero _ (hp p).ne_zero
  have hs (r : Bool) (p : ℕ) (h : p ∈ (tauModelPart w r x).primeFactors) : p ≤ w := by
    obtain ⟨q,_,hd⟩ := ((Nat.prime_of_mem_primeFactors h).prime.dvd_finsetProd_iff
      (S:=univ) (fun i : w.primesLE => (i:ℕ)^tauModelVal r (x i))).mp (Nat.dvd_of_mem_primeFactors h)
    have eq' := ((Nat.dvd_prime (hp q)).mp ((Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow hd)).resolve_left
      (Nat.prime_of_mem_primeFactors h).ne_one
    exact eq'.symm ▸ (Nat.mem_primesLE.mp q.2).1
  refine ⟨hn _,hn _,?_,hs _,hs _⟩
  dsimp only [modelPair,tauModelPart]
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.prod_right
  intro j _
  by_cases he : i = j
  · subst j
    by_cases hz : 0 ≤ x i
    · simp [tauModelVal,Int.toNat_of_nonpos (neg_nonpos.mpr hz)]
    · simp [tauModelVal,Int.toNat_of_nonpos (le_of_not_ge hz)]
  · exact (((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => he (Subtype.ext h))).pow_left _).pow_right _

private theorem model_pair_state (w : ℕ) (x : w.primesLE → ℤ) : smoothState w (modelPair w x) = x := by
  have hp (i : w.primesLE) := Nat.prime_of_mem_primesLE i.2
  have val (r : Bool) (p : w.primesLE) :
      (tauModelPart w r x).factorization p = tauModelVal r (x p) := by
    rw [tauModelPart,Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
    rw [sum_eq_single_of_mem p (mem_univ _) (fun i _ hip => ?_), Nat.factorization_pow_self (hp p)]
    rw [(hp i).factorization_pow,Finsupp.single_eq_of_ne (fun h => hip (Subtype.ext h.symm))]
  ext p
  change ((tauModelPart w true x).factorization p:ℤ)-(tauModelPart w false x).factorization p = _
  rw [val,val]
  simp only [tauModelVal,ite_true,Bool.false_eq_true,ite_false]
  omega

/-- Union bound for the exact smooth-class family entering the odd-part mass estimate.
It uses the independent local moments on both sides and no interval transfer. -/
theorem tau_retained_mass_from_model_moments (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∀ T H : ℝ, 0 < T → 0 < H →
      1 - ∑ j ∈ tauRetainedPairs w T H, smoothPairModelMass w j ≤
        2 * exp (K - log T/log w) + 2 * C * log w/H := by
  obtain ⟨K,hK,hs⟩ := tau_model_part_exponential_moment hθ
  obtain ⟨C,hC,hd⟩ := tau_model_part_divisor_moment hM
  refine ⟨K,hK,C,hC,?_⟩
  filter_upwards [hs,hd] with w hsize hdiv T H hT hH
  let S := tauRetainedPairs w T H
  let A := S.image (smoothState w)
  let μ := independentJumpLaw .total (fun p : w.primesLE => (p:ℕ))
  have pr (p : w.primesLE) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  have hinj : Set.InjOn (smoothState w) S := fun i hi j hj =>
    admissible_pairValuation_injective (tauRetainedPairs_class hi).1 (tauRetainedPairs_class hj).1
  have hmass : μ.real (A : Set (w.primesLE → ℤ)) = ∑ j ∈ S,smoothPairModelMass w j := by
    rw [← sum_measureReal_singleton,Finset.sum_image hinj]
    rfl
  let B (r : Bool) := {x : w.primesLE → ℤ | T < (tauModelPart w r x:ℝ)}
  let D (r : Bool) := {x : w.primesLE → ℤ | H < (tau (tauModelPart w r x):ℝ)}
  have hsub : (A : Set (w.primesLE → ℤ))ᶜ ⊆ (B false ∪ B true) ∪ (D false ∪ D true) := by
    intro x hx
    by_contra hn
    change ¬((T < _ ∨ T < _) ∨ (H < _ ∨ H < _)) at hn
    push Not at hn
    obtain ⟨⟨hd,he⟩,hd',he'⟩ := hn
    have ha := model_pair_admissible w x
    have hj : modelPair w x ∈ S := by
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha.1,Nat.le_floor hd⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha.2.1,Nat.le_floor he⟩⟩,ha,hd',he'⟩
    exact hx (mem_image.mpr ⟨_,hj,model_pair_state w x⟩)
  change 1 - ∑ j ∈ S,smoothPairModelMass w j ≤ _
  rw [← hmass,← probReal_univ (μ:=μ),← measureReal_compl A.measurableSet]
  have h := ((measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le ..)).trans
    (add_le_add (measureReal_union_le ..) (measureReal_union_le ..))
  have hs' (r) : μ.real (B r) ≤ _ := (hsize r).2.2 T hT
  have hd' (r) : μ.real (D r) ≤ _ := (hdiv r).2.2 H hH
  exact h.trans ((add_le_add (add_le_add (hs' false) (hs' true)) (add_le_add (hd' false) (hd' true))).trans_eq (by ring))

/-- The direct geometric-moment proof on the cutoffs used by the tau assembly. -/
theorem tau_retained_model_moment_at_scale (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ U : ℝ in atTop, 1 - ∑ j ∈ tauRetainedPairs ⌊U⌋₊ (exp (U^(1/4:ℝ))) U,
      smoothPairModelMass ⌊U⌋₊ j ≤ C/U^(5/8:ℝ) := by
  obtain ⟨K,_,C,hC,H⟩ := tau_retained_mass_from_model_moments hθ hM
  refine ⟨2*exp K+2*C,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually H, tau_tail_scales (c:=1) one_pos,
    eventually_ge_atTop (1:ℝ)] with U h hsc hU
  let T := exp (U^(1/4:ℝ))
  let w := ⌊U⌋₊
  let Q := U^(5/8:ℝ)
  have hu := zero_lt_one.trans_le hU
  have hbase := h T U (exp_pos _) hu
  have he : exp (-(log T/log w)) ≤ 1/U := by simpa only [neg_one_mul,neg_div] using hsc.2.1
  have h1 := one_div_le_one_div_of_le (rpow_pos_of_pos hu (5/8:ℝ)) (rpow_le_self_of_one_le hU (by norm_num))
  apply hbase.trans
  rw [sub_eq_add_neg, exp_add]
  have h₂ := mul_le_mul_of_nonneg_left (he.trans h1) (show 0 ≤ 2*exp K by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hsc.2.2 (show 0 ≤ 2*C by positivity)
  change 2*C*(log w/U) ≤ 2*C*(1/Q) at h₃
  change 2*exp K*exp (-(log T/log w)) ≤ (2*exp K)*(1/Q) at h₂
  change _ ≤ _/Q
  simp only [div_eq_mul_inv] at h₃ h₂ ⊢
  linarith only [h₂,h₃]

end
end AllScalesEPSElliott
