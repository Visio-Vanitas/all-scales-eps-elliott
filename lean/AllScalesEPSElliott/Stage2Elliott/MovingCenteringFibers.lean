import AllScalesEPSElliott.Stage2Elliott.MovingCenteringGeometry
import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def subLabels (G : Stage2Graph.Data) := G.D.biUnion Nat.divisors
def padLabels (G : Stage2Graph.Data) := G.Q.powerset.image paddingProduct
def missingShifts (G : Stage2Graph.Data) (j q d' : ℕ) :=
  G.subLabels.filter fun z => 1 < z ∧ (d'*z,q) ∈ G.binPairs j

/-- Regroup the nonempty missing sets by the padding q and extracted sublabel d′.
Within each fiber an integer shift z specifies exactly one original tuple. -/
theorem partial_divisor_fibers (G : Stage2Graph.Data) (j : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors.filter (fun t => t ≠ e.1), F e.2 t (e.1/t)) =
      ∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels, ∑ z ∈ G.missingShifts j q t, F q t z := by
  let S := (G.binPairs j).sigma (fun e => e.1.divisors.filter (fun t => t ≠ e.1))
  let T := (G.padLabels ×ˢ G.subLabels).sigma (fun u => G.missingShifts j u.1 u.2)
  rw [sum_sigma',← sum_product',sum_sigma']
  change (∑ x ∈ S,F x.1.2 x.2 (x.1.1/x.2)) = ∑ y ∈ T,F y.1.1 y.1.2 y.2
  let forward (x : (e : ℕ × ℕ) × ℕ) : (u : ℕ × ℕ) × ℕ := ⟨(x.1.2,x.2),x.1.1/x.2⟩
  let back (y : (u : ℕ × ℕ) × ℕ) : (e : ℕ × ℕ) × ℕ := ⟨(y.1.2*y.2,y.1.1),y.1.2⟩
  have bleft (x : (e : ℕ × ℕ) × ℕ) (hx : x ∈ S) : back (forward x)=x := by
    obtain ⟨⟨d,q⟩,t⟩ := x
    have hh := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
    simp [forward,back,Nat.mul_div_cancel' hh]
  apply sum_bij (fun x _ => forward x)
  · rintro ⟨⟨d,q⟩,t⟩ hx
    obtain ⟨he,ht⟩ := mem_sigma.mp hx
    obtain ⟨ht,hne⟩ := mem_filter.mp ht
    obtain ⟨htd,hd⟩ := Nat.mem_divisors.mp ht
    obtain ⟨hdD,hq⟩ := mem_product.mp (mem_filter.mp he).1
    change t ≠ d at hne
    change t ∣ d at htd
    change t ∈ d.divisors at ht
    change d ≠ 0 at hd
    have htd' : t*(d/t)=d := Nat.mul_div_cancel' htd
    have hz : 1 < d/t := by
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) htd) (Nat.pos_of_mem_divisors ht)
      by_contra! hn
      exact hne (by simpa [show d/t=1 by omega] using htd')
    apply mem_sigma.mpr
    refine ⟨mem_product.mpr ⟨hq,mem_biUnion.mpr ⟨d,hdD,ht⟩⟩,mem_filter.mpr ⟨?_,hz,?_⟩⟩
    · apply mem_biUnion.mpr
      exact ⟨d,hdD,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd,hd⟩⟩
    · simpa only [forward,htd'] using he
  · intro x hx y hy h
    exact (bleft x hx).symm.trans ((congrArg back h).trans (bleft y hy))
  · rintro ⟨⟨q,t⟩,z⟩ hy
    obtain ⟨hqt,hz⟩ := mem_sigma.mp hy
    obtain ⟨_,hzpos,he⟩ := mem_filter.mp hz
    change 1 < z at hzpos
    have htpos : 0 < t := by
      obtain ⟨d,_,ht⟩ := mem_biUnion.mp (mem_product.mp hqt).2
      exact Nat.pos_of_mem_divisors ht
    refine ⟨⟨(t*z,q),t⟩,mem_sigma.mpr ⟨he,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos htpos (by omega)).ne'⟩
    · exact ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hzpos htpos)
    · simp [forward,Nat.mul_div_cancel_left _ htpos]
  · intro _ _
    rfl

/-- The retained bins count each pair at most once. -/
theorem untilted_bin_mass_upper (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) :
    (∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, u e.2/((e.1*e.2:ℕ):ℝ)) ≤ G.S*G.V := by
  let f (_ : ℕ) : ℂ := 1
  have hf : IsOneBoundedMultiplicative f := by simp [IsOneBoundedMultiplicative,f]
  let r (_ : ℕ) : ℝ := 1
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x*effectivePaddingWeight t r
  have pairEq (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      u (paddingProduct t)/((G.tupleProduct x*paddingProduct t : ℕ):ℝ) = F x t := by
    simpa only [f,one_mul,norm_one,mul_one,F,r] using G.pairWeight ha f f hf hf x t (mem_powerset.mp ht)
  have hu (x : G.Tuple) (t : Finset ℕ) {i j : ℕ} (hi : pairFits G i (G.tupleProduct x) (paddingProduct t))
      (hj : pairFits G j (G.tupleProduct x) (paddingProduct t)) : i=j := by
    have he : 0 < G.η := exp_pos _
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(i+1):ℝ) ≤ j) he.le
      exact (not_lt_of_ge (hm.trans hj.2.1)) hi.2.2
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(j+1):ℝ) ≤ i) he.le
      exact (not_lt_of_ge (hm.trans hi.2.1)) hj.2.2
  have hmono (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      (∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then
        u (paddingProduct t)/((G.tupleProduct x*paddingProduct t:ℕ):ℝ) else 0) ≤ F x t := by
    rw [pairEq x t ht]
    by_cases h : ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t)
    · obtain ⟨j,hj,hfit⟩ := h
      rw [sum_eq_single_of_mem j hj (fun i _ hij => ite_eq_right (fun hi => hij (hu x t hi hfit))),ite_eq_left hfit]
    · rw [sum_eq_zero fun j hj => ite_eq_right fun hj' => h ⟨j,hj,hj'⟩,← pairEq x t ht]
      unfold u
      positivity
  simp_rw [pair_reindex G ha _ (fun d q => u q/((d*q:ℕ):ℝ))]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, F x t := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum (hmono x)
    _ = _ := by
      change (∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, tupleWeight G r x*effectivePaddingWeight t r) = _
      simp_rw [← mul_sum]
      rw [← sum_mul,← effectivePaddingMass_eq_sum,tupleWeight_total,mul_comm]
      simp [effectivePaddingMass,effectiveBandMass,r,S,V,one_div]

end
end AllScalesEPSElliott.Stage2Graph.Data
