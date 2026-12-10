import AllScalesEPSElliott.LowFrequency.TauArithmeticModelTail
import AllScalesEPSElliott.LowFrequency.ArithmeticBandTransfer
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Filter
open scoped Classical

noncomputable section

private def totalLaw (S : Finset ℕ) := independentJumpLaw .total (fun p : S => (p:ℕ))
private def bandLaw (S : Finset ℕ) := primeModelSum .total (fun p : S => (p:ℕ))

private theorem split_law (S B : Finset ℕ) (hd : Disjoint S B)
    (hp : ∀ p ∈ S ∪ B, Nat.Prime p) :
    MeasurePreserving (MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd)
      ((totalLaw S).prod (totalLaw B)) (totalLaw (S ∪ B)) := by
  let μ (i : ℕ) := if i.Prime then jumpLaw .total (i:ℝ)⁻¹ else Measure.dirac (0:ℤ)
  have (i : ℕ) : IsProbabilityMeasure (μ i) := by
    by_cases hi : i.Prime
    · simp only [μ,hi,ite_true]
      exact jumpLaw_isProbability _ (by positivity) (by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hi.two_le))
    · simpa only [μ,hi,ite_false] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0:ℤ)))
  simpa only [totalLaw, independentJumpLaw, μ, hp _ (mem_union_left _ (Subtype.property _)),
    hp _ (mem_union_right _ (Subtype.property _)), hp _ (Subtype.property _), ite_true]
    using measurePreserving_piFinsetUnion hd μ

private theorem split_integral {S B T : Finset ℕ} (hd : Disjoint S B) (h : S ∪ B = T)
    (hp : ∀ p ∈ T, Nat.Prime p) (hs : S ⊆ T) (hb : B ⊆ T)
    (a : S → ℤ) (G : ℤ → ℂ) :
    (∫ x, if (fun i : S => x ⟨(i:ℕ),hs i.2⟩) = a then
      G (∑ j : B, x ⟨(j:ℕ),hb j.2⟩) else 0 ∂totalLaw T) =
      ((totalLaw S).real {a}:ℂ) * ∫ y, G y ∂bandLaw B := by
  subst T
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℤ) hd
  let μ := (totalLaw S).prod (totalLaw B)
  let F (x : (S ∪ B : Finset ℕ) → ℤ) :=
    if (fun i : S => x ⟨i,hs i.2⟩) = a then G (∑ j : B, x ⟨j,hb j.2⟩) else 0
  change (∫ x, F x ∂_) = _
  rw [← (split_law S B hd hp).map_eq, integral_map e.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  let A (x : S → ℤ) : ℂ := if x = a then 1 else 0
  let g (y : B → ℤ) := G (∑ i, y i)
  have point (x : (S → ℤ) × (B → ℤ)) : F (e x) = A x.1 * g x.2 := by
    obtain ⟨x,y⟩ := x
    have h₁ (i : S) : e (x,y) ⟨i,hs i.2⟩ = x i := Equiv.piFinsetUnion_left (fun _ : ℕ => ℤ) hd (f:=x) (g:=y) i.2 (hs i.2)
    have h₂ (i : B) : e (x,y) ⟨i,hb i.2⟩ = y i := Equiv.piFinsetUnion_right (fun _ : ℕ => ℤ) hd (f:=x) (g:=y) i.2 (hb i.2)
    simp only [F,A,g,h₁,h₂]
    split <;> simp
  change (∫ x, F (e x) ∂μ) = _
  simp_rw [point]
  rw [integral_prod_mul]
  have hA : (∫ x, A x ∂totalLaw S) = ((totalLaw S).real {a} : ℂ) := by
    have hi := integral_indicator_const (μ:=totalLaw S) (1:ℂ) (measurableSet_singleton a)
    simpa [A, Set.indicator, Complex.real_smul] using hi
  rw [hA, bandLaw, primeModelSum, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

private theorem combined_test_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (a : α → β) (ha : Set.InjOn a S) (g : α → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ j ∈ S, ‖g j‖ ≤ B) (x : β) :
    ‖∑ j ∈ S, if x = a j then g j else 0‖ ≤ B := by
  by_cases h : ∃ j ∈ S, x = a j
  · obtain ⟨i,hi,rfl⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => ite_eq_right (fun he => hji (ha hi hj he).symm)),
      ite_eq_left rfl]
    exact hg _ hi
  · rw [sum_eq_zero (fun j hj => ite_eq_right (fun he => h ⟨j,hj,he⟩)),norm_zero]
    exact hB

/-- Apply the sieve once to a bounded test chosen by the tiny-prime state.
Only the supremum of the tests enters the discrepancy. -/
theorem tau_joint_band_test (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {N z w : ℕ} {v : ℝ}, 1 < (N:ℝ) →
      8 ≤ v → v ≤ Real.log N/4 → 2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → w ≤ z →
      ∀ (S : Finset (ℕ × ℕ)), (∀ j ∈ S, admissibleSmoothPair w j) →
      ∀ (G : ℕ × ℕ → ℤ → ℂ) {B : ℝ}, 0 ≤ B → (∀ j ∈ S, ∀ k, ‖G j k‖ ≤ B) →
      let band := z.primesLE \ w.primesLE
      ‖(∑ n ∈ Ico N (2*N), ∑ j ∈ S, if dyadicSmoothPair w n = j then
          G j (primeBandDifference .total band n) else 0) -
        (N:ℂ)*(∑ j ∈ S, (smoothPairModelMass w j:ℂ) *
          ∫ k, G j k ∂primeModelSum .total (fun p : band => (p:ℕ)))‖ ≤ B*K*N*Real.exp (-c*v) := by
  obtain ⟨K,hK,c,hc,H⟩ := smoothPair_dyadic_test_transfer hF hT
  refine ⟨K,hK,c,hc,?_⟩
  intro N z w v hN hv hvN hz hzc hwz S hS G B hB hG band
  have hs : w.primesLE ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hwz,(Nat.mem_primesLE.mp hp).2⟩
  have hb : band ⊆ z.primesLE := sdiff_subset
  let small (x : z.primesLE → ℤ) (p : w.primesLE) := x ⟨p,hs p.2⟩
  let total (x : z.primesLE → ℤ) := ∑ p : band, x ⟨p,hb p.2⟩
  let test (j : ℕ × ℕ) (x : z.primesLE → ℤ) :=
    if small x = smoothState w j then G j (total x) else 0
  have hinj : Set.InjOn (smoothState w) S :=
    fun i hi j hj => admissible_pairValuation_injective (hS _ hi) (hS _ hj)
  have hbound (x : z.primesLE → ℤ) : ‖∑ j ∈ S, test j x‖ ≤ B :=
    combined_test_bound S _ hinj _ hB (fun j hj => hG j hj _) _
  have hh := H hN hv hvN hz hzc _ hB hbound
  have hcoord {n : ℕ} (p : w.primesLE) :
      small (smoothState z (dyadicSmoothPair z n)) p = smoothState w (dyadicSmoothPair w n) p := by
    have hp := (Nat.mem_primesLE.mp p.2).1
    have h₁ := arithmetic_band_state (singleton_subset_iff.mpr (hs p.2)) (n:=n) .total
    have h₂ := arithmetic_band_state (singleton_subset_iff.mpr p.2) (n:=n) .total
    simpa [small,modeJump] using h₁.trans h₂.symm
  have hn (n : ℕ) (hi : n ∈ Ico N (2*N)) : 0 < n :=
    lt_of_lt_of_le (by exact_mod_cast zero_lt_one.trans hN) (mem_Ico.mp hi).1
  have he (n : ℕ) (hi : n ∈ Ico N (2*N)) (j : ℕ × ℕ) (hj : j ∈ S) :
      test j (smoothState z (dyadicSmoothPair z n)) =
        if dyadicSmoothPair w n = j then G j (primeBandDifference .total band n) else 0 := by
    have hiff : smoothState w (dyadicSmoothPair w n) = smoothState w j ↔ dyadicSmoothPair w n = j :=
      ⟨admissible_pairValuation_injective (dyadicSmoothPair_admissible (hn n hi)) (hS _ hj),
        congrArg _⟩
    have hsum : total (smoothState z (dyadicSmoothPair z n)) = primeBandDifference .total band n :=
      arithmetic_band_state hb .total
    simp only [test, funext (@hcoord n), hiff, hsum]
  have hprob (i : z.primesLE) : IsProbabilityMeasure (jumpLaw .total ((i:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE i.2))
  have hprob' : IsProbabilityMeasure (totalLaw z.primesLE) := by
    unfold totalLaw independentJumpLaw; infer_instance
  have hint (j) (hj : j ∈ S) : Integrable (test j) (totalLaw z.primesLE) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
    exact .of_forall fun x => by dsimp [test]; split <;> simp [hG _ hj, hB]
  have hind (j) : (∫ x, test j x ∂totalLaw z.primesLE) =
      (smoothPairModelMass w j:ℂ)*∫ k, G j k ∂bandLaw band :=
    split_integral (Finset.disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)) (union_sdiff_of_subset hs)
      (fun _ => Nat.prime_of_mem_primesLE) hs hb _ _
  change ‖(∑ n ∈ _, ∑ j ∈ S, test j _) - _ * ∫ x, ∑ j ∈ S, test j x ∂totalLaw z.primesLE‖ ≤ _ at hh
  rw [sum_congr rfl (fun n hn' => sum_congr rfl (he n hn')), integral_finsetSum _ hint] at hh
  simpa only [hind, bandLaw] using hh

end
end AllScalesEPSElliott
