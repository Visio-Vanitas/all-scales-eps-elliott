import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels
import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset Real Filter
open scoped Classical
noncomputable section

def fullDivisibilityMass (G : Stage2Graph.Data) (f g : ℕ → ℂ) : ℝ :=
  ∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,
    u e.2 * ‖f (e.1*e.2)*g (e.1*e.2)‖ / ((e.1*e.2 : ℕ) : ℝ)

def tupleWeight (G : Stage2Graph.Data) (r : ℕ → ℝ) (x : G.Tuple) : ℝ :=
  ∏ i, (r (x i) / (x i : ℕ))

theorem tupleWeight_total (G : Stage2Graph.Data) (r : ℕ → ℝ) :
    ∑ x : G.Tuple, tupleWeight G r x = ∏ i, effectiveBandMass (G.bands i) r := by
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => r p / (p : ℕ))]
  exact prod_congr rfl fun i _ => sum_coe_sort (G.bands i) (fun p : ℕ => r p / p)

theorem pairWeight (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (x : G.Tuple) (t : Finset ℕ) (ht : t ⊆ G.Q) :
    let d := G.tupleProduct x
    let q := paddingProduct t
    let r := fun p => ‖f p*g p‖
    u q * ‖f (d*q)*g (d*q)‖ / ((d*q:ℕ):ℝ) =
      tupleWeight G r x * effectivePaddingWeight t r := by
  intro d q r
  have hP (p : ℕ) (hp : p ∈ t) := (G.q_prime ha (ht hp)).1
  have hd : 0 < d := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hq : 0 < q := prod_pos fun p hp => (hP p hp).pos
  have hfun (F : ℕ → ℂ) (hF : IsOneBoundedMultiplicative F) :
      F (d*q) = (∏ i, F (x i))*(∏ p ∈ t, F p) := by
    rw [hF.2.2 d q hd hq (G.tuple_padding_coprime ha x ht),
      show F d = ∏ i, F (x i) from mult_prime_product univ _ (fun i _ => G.tuple_entry_prime ha x i)
        (G.tuple_entry_injective ha x).injOn F hF,
      show F q = ∏ p ∈ t, F p from mult_prime_product t id hP Function.injective_id.injOn F hF]
  rw [hfun f hf,hfun g hg,u,G.q_paddingFactors ha ht]
  simp only [d,q,r,tupleWeight,tupleProduct,paddingProduct,effectivePaddingWeight,norm_mul,
    norm_prod,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,prod_mul_distrib,prod_const]
  ring

def pairFits (G : Stage2Graph.Data) (j d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧
    j * G.η ≤ Real.log ((d*q : ℕ):ℝ) ∧ Real.log ((d*q : ℕ):ℝ) < (j+1 : ℕ)*G.η

theorem pair_reindex (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ e ∈ G.binPairs j, F e.1 e.2) = ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset,
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F (G.tupleProduct x) (paddingProduct t)
      else 0 := by
  rw [binPairs,sum_filter, sum_product]
  rw [show G.D = univ.image G.tupleProduct from rfl, sum_image (G.tupleProduct_injective ha).injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image (G.q_paddingProduct_injOn ha)]
  apply sum_congr rfl
  intro t _
  by_cases hh : pairFits G j (G.tupleProduct x) (paddingProduct t) <;>
    simp only [pairFits] at hh ⊢ <;> simp [hh]

theorem fullDivisibilityMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let r := fun p => ‖f p * g p‖
      effectivePaddingMass G.Q r * (∏ i, effectiveBandMass (G.bands i) r) / 2 ≤
        G.fullDivisibilityMass f g := by
  filter_upwards [effectivePaddingMass_retained h] with L hret G A hL ha f g hf hg r
  have hQ : G.Q = paddingPrimes L 100 1 := by
    rw [ha.2.2.2.2.2.2.1, hL]
    unfold paddingPrimes primesTo
    apply filter_congr
    intro p hp
    simp [(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  let T := G.Q.powerset.filter (fun t : Finset ℕ =>
    (∑ p ∈ t, Real.log p) ≤ 98*G.L ∧ (t.card:ℝ) ≤ 100*Real.log G.L)
  have hR : effectivePaddingMass G.Q r / 2 ≤ ∑ t ∈ T, effectivePaddingWeight t r := by
    dsimp only [T]
    rw [hL,hQ]
    apply hret 1 r (fun _ => norm_nonneg _)
    intro p hp
    rw [← hQ] at hp
    have hp' := (G.q_prime ha hp).1.pos
    dsimp [r]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 p hp')).trans (hf.2.1 p hp')
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x * effectivePaddingWeight t r
  have hF (x : G.Tuple) (t : Finset ℕ) : 0 ≤ F x t := by
    dsimp only [F,r,tupleWeight,effectivePaddingWeight]
    apply mul_nonneg <;> apply prod_nonneg <;> intros <;> positivity
  have hη : 0 < G.η := Real.exp_pos _
  have hηbin (x : G.Tuple) {t : Finset ℕ} (ht : t ∈ T) :
      ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t) := by
    obtain ⟨hp,hsize,hdeg⟩ := mem_filter.mp ht
    have htp := mem_powerset.mp hp
    let j := paddingBin G.η (G.tupleProduct x) t
    have hj : j ≤ ⌊100*G.L/G.η⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith only [G.tuple_log_bound ha x,hsize] :
        Real.log (G.tupleProduct x)+∑ p ∈ t, Real.log p ≤ 100*G.L) hη.le)
    refine ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,?_⟩
    dsimp only [pairFits]
    rw [G.q_paddingFactors ha htp]
    refine ⟨hdeg,?_⟩
    have hd : 0 < G.tupleProduct x := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
    simpa [j,paddingProduct] using paddingBin_spec hη hd.ne' t (fun p hp => (G.q_prime ha (htp hp)).1)
  have hbin (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ T) :
      F x t ≤ ∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0 := by
    obtain ⟨j,hj,hfit⟩ := hηbin x ht
    simpa only [hfit,↓reduceIte] using single_le_sum (f := fun j =>
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0)
      (fun k _ => by split <;> simp [hF]) hj
  unfold fullDivisibilityMass
  simp_rw [pair_reindex G ha _ (fun d q => u q * ‖f (d*q) * g (d*q)‖ / ((d*q : ℕ) : ℝ))]
  rw [sum_comm]
  rw [← tupleWeight_total]
  calc
    _ = ∑ x : G.Tuple, tupleWeight G r x * (effectivePaddingMass G.Q r / 2) := by rw [← sum_mul]; ring
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ T, F x t := by
      apply sum_le_sum
      intro x _
      change _ ≤ ∑ t ∈ T, tupleWeight G r x * effectivePaddingWeight t r
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hR (prod_nonneg fun i _ => by dsimp [r]; positivity)
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine (sum_le_sum (fun t ht => hbin x t ht)).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        sum_nonneg fun j _ => by split <;> simp [hF])).trans ?_
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro j _
      split
      · rw [G.pairWeight ha f g hf hg x t (mem_powerset.mp ht)]
      · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data
