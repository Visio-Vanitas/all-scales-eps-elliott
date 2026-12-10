import AllScalesEPSElliott.Stage2Elliott.GraphTesting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real WithLp DirectedSpectral
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def retainedTerm (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (n : ℕ) (e : ℕ × ℕ) : ℂ :=
  if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0

private theorem weighted_edge_test (j t : ℕ) (e : G.binPairs j) (i k : Fin G.M)
    (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    a e.val.1 e.val.2 * G.forwardEdge j t e i k * G.testVector t g k *
        star (G.testVector t (fun n => star (f n)) i) =
      if blockSite t k = G.arrival (blockSite t i) e.val.1 e.val.2 then
        (G.L : ℂ) * G.retainedTerm j a f g (blockSite t i) e.val else 0 := by
  let n := blockSite t i
  let n' := blockSite t k
  let d := e.val.1
  let q := e.val.2
  by_cases hend : n' = G.arrival n d q
  · have he : i ∈ G.projectedSites t ↔ (degree G.P n : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n]
    have he' : k ∈ G.projectedSites t ↔ (degree G.P n' : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n']
    have hk : G.keepPair j n d q ↔
        G.traceKeep j d n ∧ G.traceKeep j d n' ∧ i ∈ G.projectedSites t ∧ k ∈ G.projectedSites t := by
      simp only [keepPair,keep,← hend,he,he']
      tauto
    change a d q * (if n' = G.arrival n d q ∧ q ∣ n ∧ G.congruent n d q ∧
      G.traceKeep j d n ∧ G.traceKeep j d n' then
      ((G.L*u q*centered d n/sqrt (G.siteWeight n * G.siteWeight n') : ℝ) : ℂ) else 0) *
      (if k ∈ G.projectedSites t ∧ (degree G.Q n' : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n') : ℂ)*g n' else 0) *
      star (if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n) : ℂ)*star (f n) else 0) =
      if n' = G.arrival n d q then (G.L : ℂ) * (if G.keepPair j n d q then
        (if q ∣ n ∧ G.congruent n d q then ((u q*centered d n : ℝ):ℂ) * a d q * f n *
          g (G.arrival n d q) else 0) else 0) else 0
    simp only [hend, true_and, ↓reduceIte, hk] at *
    by_cases hd : q ∣ n
    · by_cases hcon : G.congruent n d q
      · by_cases h0 : G.traceKeep j d n
        · by_cases h1 : G.traceKeep j d (G.arrival n d q)
          · by_cases hP : i ∈ G.projectedSites t
            · by_cases hP' : k ∈ G.projectedSites t
              · have wpos (x : ℤ) : 0 < G.siteWeight x := by unfold siteWeight; positivity
                simp only [hd,hcon,h0,h1,hP,hP',h0.1,h1.1,and_self,↓reduceIte,
                  sqrt_mul (wpos _).le,Complex.ofReal_div,Complex.ofReal_mul,map_mul,
                  Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
                have nz (x : ℤ) : (sqrt (G.siteWeight x) : ℂ) ≠ 0 := by
                  exact_mod_cast (sqrt_pos.mpr (wpos x)).ne'
                field_simp [nz]
              · simp [hP']
            · simp [hP]
          · simp [h1]
        · simp [h0]
      · simp [hcon]
    · simp [hd]
  · change a d q * (if n' = G.arrival n d q ∧ _ then _ else _) * _ * _ =
      if n' = G.arrival n d q then _ else _
    simp [hend]

def blockForm (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :=
  inner ℂ (G.testVector t fun n => star (f n)) (G.forwardOp j t
    (fun e => a e.val.1 e.val.2) (G.testVector t g))

theorem blockForm_edges (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    G.blockForm j t a f g =
      (G.L : ℂ) * ∑ i : Fin G.M, ∑ e ∈ G.binPairs j,
        if G.arrival (blockSite t i) e.1 e.2 ∈ stridedBlock t G.M 1 then
          G.retainedTerm j a f g (blockSite t i) e else 0 := by
  unfold blockForm forwardOp
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,forwardSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    dotProduct,Finset.sum_mul,Pi.star_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [← sum_coe_sort (G.binPairs j)]
  apply sum_congr rfl
  intro e _
  change (∑ k, a _ _ * G.forwardEdge j t e i k * _ * _) = _
  simp_rw [G.weighted_edge_test j t e i _ a f g]
  let v := G.arrival (blockSite t i.val) e.val.1 e.val.2
  have hv : v ∈ stridedBlock t G.M 1 ↔ ∃ k : Fin G.M, blockSite t k.val = v := by
    simp only [stridedBlock,mem_image,mem_Icc,mul_one]
    constructor
    · rintro ⟨k,⟨h1,h2⟩,hk⟩
      refine ⟨⟨k-1,by omega⟩,?_⟩
      dsimp [blockSite]
      omega
    · rintro ⟨k,hk⟩
      exact ⟨k+1,⟨by omega,by omega⟩,by simpa [blockSite,Nat.add_assoc] using hk⟩
  by_cases hmem : v ∈ stridedBlock t G.M 1
  · obtain ⟨k,hk⟩ := hv.mp hmem
    rw [ite_eq_left hmem, sum_eq_single k]
    · rw [ite_eq_left hk]
    · intro i' _ hi
      apply ite_eq_right
      intro he
      have heq : blockSite t i'.val = blockSite t k.val := he.trans hk.symm
      exact hi (Fin.ext (by dsimp [blockSite] at heq; omega))
    · simp
  · rw [ite_eq_right hmem,mul_zero]
    exact sum_eq_zero fun k _ => ite_eq_right fun hk => hmem (hv.mpr ⟨k,hk⟩)

end
end AllScalesEPSElliott.Stage2Graph.Data
