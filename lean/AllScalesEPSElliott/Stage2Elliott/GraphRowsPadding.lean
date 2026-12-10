import AllScalesEPSElliott.Stage2Elliott.GraphRowsDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

theorem siteWeight_pos (G : Stage2Graph.Data) (n : ℤ) : 0 < G.siteWeight n := by
  unfold siteWeight
  positivity

/-- Normalized outgoing padding coefficient at a fixed tuple and endpoint. -/
def rowPadding (G : Stage2Graph.Data) (j d n : ℕ) (e : ℕ × ℕ) : ℝ :=
  if e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n then G.L * u e.2 / G.siteWeight n else 0

theorem rowPadding_nonneg (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j d n : ℕ) (e : ℕ × ℕ) : 0 ≤ G.rowPadding j d n e := by
  have hL := (zero_lt_one.trans_le ha.1).le
  have hw := (G.siteWeight_pos n).le
  dsimp only [rowPadding,u]
  split <;> positivity

/-- A one-step instance of the padding continuation bound in the common residue environment,
summed over the actual numerical members of the bin. -/
theorem rowPadding_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (j d n : ℕ) :
    ∑ e ∈ G.binPairs j, G.rowPadding j d n e ≤ G.K := by
  let E (s : ↥G.Q.powerset) := paddingEdge G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K (fun _ _ => 1) d n s
  have hK := exp_nonneg (4*G.J)
  have hL := zero_lt_one.trans_le ha.1
  have H := padding_backward_induction G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K hL hK (fun _ _ => 1) (by simp) (fun _ => d) (fun _ => 1) G.h 1 0 n
  have hE : ∑ s, ‖E s‖ ≤ G.K := by
    rw [← (Equiv.funUnique (Fin 1) ↥G.Q.powerset).symm.sum_comp] at H
    simpa [E,paddingWord] using H
  let V (q : ℕ) := ∑ s : ↥G.Q.powerset, if paddingProduct s = q then ‖E s‖ else 0
  have hV (q : ℕ) : 0 ≤ V q := sum_nonneg fun _ _ => by split <;> simp [norm_nonneg]
  have hs (e : ℕ × ℕ) (he : e ∈ G.binPairs j) :
      G.rowPadding j d n e ≤ if e.1 = d then V e.2 else 0 := by
    by_cases h : e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n
    · obtain ⟨hd,hq,hc⟩ := h
      obtain ⟨hep,hdeg,hlo,hhi⟩ := mem_filter.mp he
      obtain ⟨s,hs,hps⟩ := mem_image.mp (mem_product.mp hep).2
      let s' : ↥G.Q.powerset := ⟨s,hs⟩
      have hact (p : ℕ) (hp : p ∈ s) : (p:ℤ) ∣ (n:ℤ) := by
        rw [Int.natCast_dvd_natCast]
        apply (dvd_prod_of_mem id hp).trans
        change paddingProduct s ∣ n
        rwa [hps]
      have hc' := hc.2.1
      change binDensity G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n ≤ G.K/G.L at hc'
      have hfac := G.q_paddingFactors ha (mem_powerset.mp hs)
      have hdeg' : (s.card : ℝ) ≤ 100*log G.L := by simpa [← hps,hfac] using hdeg
      have hedge : ‖E s'‖ = G.L*u e.2/G.siteWeight n := by
        have hb : (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
            Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η := by simpa [hps,← hd,Nat.mul_comm] using And.intro hlo hhi
        have hweight : binWeight G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n s' =
            u e.2 / G.siteWeight n := by
          have hboth : (∀ p ∈ s, (p : ℤ) ∣ 0+(n:ℤ)) ∧
              (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
              Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η :=
            ⟨by simpa only [zero_add] using hact,hb⟩
          dsimp only [binWeight,s']
          split
          · simp only [siteWeight,degree,u,← hps,hfac,zero_add]
          · exact False.elim (by contradiction)
        simp only [E,paddingEdge,s',hc',hdeg',and_self,↓reduceIte,mul_one,Complex.norm_real,
          Real.norm_eq_abs]
        change |G.L * binWeight _ _ _ _ _ _ s'| = _
        rw [hweight,abs_of_nonneg (mul_nonneg hL.le (div_nonneg (show 0 ≤ u e.2 from pow_nonneg (by norm_num) _)
          (G.siteWeight_pos n).le))]
        ring
      simp only [rowPadding,hd,hq,hc,and_self,↓reduceIte,← hedge]
      simpa only [s',hps,↓reduceIte] using single_le_sum (s:=univ)
        (f:=fun t : ↥G.Q.powerset => if paddingProduct t = e.2 then ‖E t‖ else 0)
        (fun t _ => by split <;> simp [norm_nonneg]) (mem_univ s')
    · simp only [rowPadding,h,↓reduceIte]
      split <;> simp [hV]
  let Qn := G.Q.powerset.image paddingProduct
  calc
    _ ≤ ∑ e ∈ G.binPairs j, if e.1 = d then V e.2 else 0 := sum_le_sum hs
    _ ≤ ∑ e ∈ G.D ×ˢ Qn, if e.1 = d then V e.2 else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun e _ _ => by split <;> simp [hV])
    _ ≤ ∑ q ∈ Qn, V q := by
      rw [sum_product,sum_comm]
      apply sum_le_sum
      intro q _
      by_cases hd : d ∈ G.D <;> simp [hd,hV]
    _ = ∑ t, ‖E t‖ := by
      dsimp only [V]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      simp [Qn,mem_image_of_mem paddingProduct s.property]
    _ ≤ _ := hE

end
end AllScalesEPSElliott.Stage2Graph.Data
