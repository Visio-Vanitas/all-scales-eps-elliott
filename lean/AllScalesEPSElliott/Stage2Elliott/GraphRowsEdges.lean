import AllScalesEPSElliott.Stage2Elliott.GraphRowsPadding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

private theorem sqrt_weight {w v c x : ℝ} (hw : 0 < w) (hv : 0 < v) (hx : 0 ≤ x) :
    |x*c/sqrt (w*v)| * sqrt v = x/w * |c| * sqrt w := by
  have hsw := sqrt_pos.mpr hw
  have hsv := sqrt_pos.mpr hv
  rw [abs_div,abs_mul,abs_of_nonneg hx,abs_of_nonneg (sqrt_nonneg _),sqrt_mul hw.le]
  field_simp
  linear_combination (x * |c|) * (Real.sq_sqrt hw.le).symm

theorem forward_edge_active (G : Stage2Graph.Data) {j t : ℕ} {e : G.binPairs j}
    {i k : Fin G.M} (he : G.forwardEdge j t e i k ≠ 0) :
    blockSite t k.val = G.arrival (blockSite t i.val) e.val.1 e.val.2 ∧
    e.val.2 ∣ blockSite t i.val ∧ G.congruent (blockSite t i.val) e.val.1 e.val.2 ∧
    G.traceKeep j e.val.1 (blockSite t i.val) ∧ G.traceKeep j e.val.1 (blockSite t k.val) := by
  by_contra h
  exact he (by simp [forwardEdge,h])

private theorem forward_edge_both (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (e : G.binPairs j) (i k : Fin G.M) :
    let n := blockSite t i.val
    let m := blockSite t k.val
    let d := e.val.1
    (‖G.forwardEdge j t e i k‖ * sqrt (G.siteWeight m) ≤
      G.rowPadding j d n e.val * |centered d n| * sqrt (G.siteWeight n)) ∧
    (‖G.forwardEdge j t e i k‖ * sqrt (G.siteWeight n) ≤
      G.rowPadding j d m e.val * |centered d m| * sqrt (G.siteWeight m)) := by
  intro n m d
  let q := e.val.2
  by_cases he : G.forwardEdge j t e i k = 0
  · rw [he,norm_zero,zero_mul,zero_mul]
    exact ⟨mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _),
      mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _)⟩
  obtain ⟨harr,hq,hc,hkn,hkm⟩ := G.forward_edge_active he
  change m = G.arrival n d q at harr
  change G.traceKeep j d n at hkn
  change G.traceKeep j d m at hkm
  change q ∣ n at hq
  have hqm : q ∣ m := harr ▸ dvd_add hq (dvd_mul_of_dvd_left (dvd_mul_left q G.h) d)
  have hnm : centered d (m:ℤ) = centered d n := harr ▸ G.centered_at_arrival d q n
  have hval : ‖G.forwardEdge j t e i k‖ = |G.L*u q*centered d n /sqrt (G.siteWeight n*G.siteWeight m)| := by
    change ‖if _ then _ else (0:ℂ)‖ = _
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨harr,hq,hc,hkn,hkm⟩))]
    simp only [Complex.norm_real,Real.norm_eq_abs]
    rfl
  have hLn := (zero_lt_one.trans_le hA.1).le
  have hu : 0 ≤ G.L*u q := mul_nonneg hLn (pow_nonneg (by norm_num) _)
  have hrn : G.rowPadding j d n e.val = G.L*u q/G.siteWeight n := by
    change (if d = d ∧ q ∣ n ∧ G.traceKeep j d n then _ else _) = _
    simp [hq,hkn]
    rfl
  have hrm : G.rowPadding j d m e.val = G.L*u q/G.siteWeight m := by
    change (if d = d ∧ q ∣ m ∧ G.traceKeep j d m then _ else _) = _
    simp [hqm,hkm]
    rfl
  rw [hval,hrn,hrm,hnm]
  refine ⟨(sqrt_weight (G.siteWeight_pos n) (G.siteWeight_pos m) hu).le,?_⟩
  rw [mul_comm (G.siteWeight n) (G.siteWeight m)]
  exact (sqrt_weight (G.siteWeight_pos m) (G.siteWeight_pos n) hu).le

private theorem one_nonzero_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, v i ≤ B)
    (hu : ∀ i k, v i ≠ 0 → v k ≠ 0 → i=k) : ∑ i, v i ≤ B := by
  by_cases hn : ∃ i, v i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hji => by_contra (fun hj => hji (hu j i hj hi)))]
    exact h i
  · simp only [not_exists,not_not] at hn
    simpa only [hn,sum_const_zero] using hB

/-- A fixed numerical edge type admits at most one neighbor in each orientation at a site. -/
theorem edge_orientation_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (e : G.binPairs j) (i : Fin G.M) (rev : Bool) :
    let n := blockSite t i.val
    ∑ k : Fin G.M, ‖(if rev then G.forwardEdge j t e k i else G.forwardEdge j t e i k)‖ *
        sqrt (G.siteWeight (blockSite t k.val)) ≤
      G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * sqrt (G.siteWeight n) := by
  intro n
  apply one_nonzero_sum _ (mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _))
  · intro k
    cases rev
    · exact (G.forward_edge_both hA j t e i k).1
    · exact (G.forward_edge_both hA j t e k i).2
  · intro k k' hk hk'
    have hb (z : ℂ) (v : ℝ) (h : ‖z‖*v ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])
    have h₁ := hb _ _ hk
    have h₂ := hb _ _ hk'
    cases rev
    · have hh := (G.forward_edge_active h₁).1.trans (G.forward_edge_active h₂).1.symm
      dsimp [blockSite] at hh
      exact Fin.ext (by omega)
    · have hh := (G.forward_edge_active h₁).1.symm.trans (G.forward_edge_active h₂).1
      dsimp [blockSite,arrival] at hh
      exact Fin.ext (by omega)

end
end AllScalesEPSElliott.Stage2Graph.Data
