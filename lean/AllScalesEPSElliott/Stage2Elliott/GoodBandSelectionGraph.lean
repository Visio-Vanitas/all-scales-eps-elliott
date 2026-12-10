import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionSupply
import AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph

open Finset Filter Real
open scoped Topology
noncomputable section

/-- Relabel the selected (possibly nonconsecutive) bands in increasing order. -/
def selectedGraph (X L W : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ) : Data where
  X := X
  L := L
  W := W
  J := s.card
  h := h
  l := l
  b := b
  bands i := centeredPrimeBand L W 1 (s.orderEmbOfFin rfl i)
  Q := paddingPrimes L 100 1

private theorem edge_lower {W L : ℝ} (hw : 0 ≤ W) (hL : 0 < L) (i : ℕ) :
    L^(199/200 : ℝ) ≤ primeBandEdge L W i := by
  rw [rpow_def_of_pos hL,primeBandEdge,exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hw) (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]

set_option maxRecDepth 4096 in
theorem selectedGraph_admissible (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, 25 ≤ bandCount L W ∧
      ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ), exp (L^A) ≤ X →
      1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) → 1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      s ⊆ range (bandCount L W) → s.card = bandCount L W / 2 →
      (selectedGraph X L W h l b s).Admissible A := by
  have hw : 0 < W := by linarith only [hW]
  have ht := (tendsto_log_atTop.atTop_div_const (show 0 < 1200*W by positivity)).eventually_ge_atTop 25
  have hlarge := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,centeredPrimeBand_mass hθ hW,hlarge,eventually_gt_atTop (1:ℝ)]
    with L ht hmass hlarge hL
  have hm : 25 ≤ bandCount L W := Nat.le_floor ht
  refine ⟨hm,?_⟩
  intro A X h l b s hX hh hh' hl hl' hS hcard
  let I := s.orderEmbOfFin (k:=s.card) rfl
  let G := selectedGraph X L W h l b s
  have hLp := zero_lt_one.trans hL
  have hsm : L^(1/100 : ℝ) ≤ L := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL.le (show (1/100:ℝ) ≤ 1 by norm_num)
  have hidx (i : Fin s.card) := mem_range.mp (hS (s.orderEmbOfFin_mem rfl i))
  have hfloor : (s.card:ℝ) ≤ log L/(1200*W) := by
    apply le_trans (Nat.cast_le.mpr (hcard ▸ Nat.div_le_self _ _))
    exact Nat.floor_le (div_nonneg (log_nonneg hL.le) (by positivity))
  have hY (i : Fin s.card) (p : ℕ) (hp : p ∈ G.bands i) :
      p.Prime ∧ p%5=1 ∧ L^(199/200 : ℝ) ≤ log p ∧ log p ≤ primeBandEdge L W (I i+1) ∧ log p ≤ L := by
    obtain ⟨hp',hm,hlo,hhi,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp hp'
    exact ⟨hpp,hm,(edge_lower hw.le hLp _).trans hlo,hhi.le,
      (log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mpr hpe⟩
  have hq (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Prime ∧ L < (p:ℝ) := by
    rcases mem_union.mp hp with hq | hp
    · obtain ⟨hr,hg,_,_⟩ := mem_filter.mp hq
      have hpow : L ≤ L^(100:ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hL.le (show 1 ≤ (100:ℕ) by decide)
      exact ⟨(mem_primesTo.mp hr).1,hpow.trans_lt hg⟩
    · obtain ⟨i,_,hpi⟩ := mem_biUnion.mp hp
      have hi := hY i p hpi
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at hlarge
      exact ⟨hi.1,(log_lt_log_iff hLp (by exact_mod_cast hi.1.pos)).mp
        (by linarith only [hlarge,hi.2.2.1,hv])⟩
  refine ⟨hL.le,hX,hh,hh',hl,(hl'.trans hsm).trans (by change L ≤ exp L; linarith only [add_one_le_exp L]),?_,?_,?_,
    ?_,hfloor,?_,fun i => primeBandEdge L W (I i+1),?_,hY⟩
  · change paddingPrimes L 100 1 = _
    apply filter_congr
    intro p hp
    simp [selectedGraph,(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  · intro p hp
    obtain ⟨hpp,hpl⟩ := hq p hp
    apply hpp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hpp.dvd_mul.mp hd with hlp | hhp
    · exact (not_le_of_gt (hl'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hl hlp)
    · exact (not_le_of_gt (hh'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hh hhp)
  · intro i j hij
    have hn : I i ≠ I j := I.injective.ne hij
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact centeredPrimeBand_disjoint hw.le _ hh
    · exact (centeredPrimeBand_disjoint hw.le _ hh).symm
  · change 1 ≤ s.card
    omega
  · intro i
    exact hmass _ (hidx i)
  · change (∑ i, (fun j : s => primeBandEdge L W (j.val+1)) (s.orderIsoOfFin rfl i)) < _
    have he := (s.orderIsoOfFin (k:=s.card) rfl).toEquiv.sum_comp (fun j : s => primeBandEdge L W (j.val+1))
    exact he.trans_lt ((sum_coe_sort s (fun j : ℕ => primeBandEdge L W (j+1))).trans_lt
      (selected_primeBandEdge_sum hL.le hW s hS))

end
end AllScalesEPSElliott.Stage2Graph
