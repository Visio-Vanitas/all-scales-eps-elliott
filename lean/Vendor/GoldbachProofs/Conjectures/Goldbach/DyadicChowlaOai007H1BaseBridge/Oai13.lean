import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai12
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai13: 19 source units.
-/

universe u

namespace DyadicChowlaOai007

section MWalksForestCodeAsymptotics
namespace TwoPointCorrelations

open Filter

lemma eventually_sublinear_log_cost (d C : ℝ) (hd : d < 1) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L ^ d * Real.log L ≤ L := by
  by_cases hzero : C = 0
  · filter_upwards [eventually_ge_atTop 0] with L hL
    simpa only [hzero, zero_mul] using hL
  have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hzero)
  have hb := (isLittleO_log_rpow_atTop (show 0 < 1 - d by linarith)).bound
    (show 0 < 1 / C by positivity)
  filter_upwards [eventually_ge_atTop 1, hb] with L hL hb
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hb
  calc
    C * L ^ d * Real.log L ≤ C * L ^ d * ((1 / C) * L ^ (1 - d)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (C * (1 / C)) * (L ^ d * L ^ (1 - d)) := by ring
    _ = L := by
      rw [mul_one_div_cancel hzero, one_mul, ← Real.rpow_add hLp,
        show d + (1 - d) = 1 by ring, Real.rpow_one]

lemma eventually_forest_endpoint_cost (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L ^ (0.92 : ℝ) * Real.log (4 * L) ≤ L := by
  filter_upwards [eventually_ge_atTop 4,
    eventually_sublinear_log_cost 0.92 (2 * C) (by norm_num) (by positivity)] with L hL hc
  have hLp : 0 < L := by linarith
  have hlog : Real.log (4 * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul (by norm_num) hLp.ne']
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hL
    linarith
  calc
    _ ≤ C * L ^ (0.92 : ℝ) * (2 * Real.log L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (2 * C) * L ^ (0.92 : ℝ) * Real.log L := by ring
    _ ≤ L := hc

theorem eventually_column_code_exponential (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k N segments omitted imperfect : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      ((2 * segments + omitted + imperfect : ℕ) : ℝ) ≤ C * L ^ (0.92 : ℝ) →
      (Fintype.card (ColumnCode N segments omitted imperfect) : ℝ) ≤
        Real.exp (44 * k) := by
  filter_upwards [eventually_ge_atTop 4, eventually_forest_endpoint_cost C hC] with L hL hcost
  intro k N segments omitted imperfect hklo hkhi hN hNk hM
  let M := 2 * segments + omitted + imperfect
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNreal : (N : ℝ) ≤ 4 * L := by
    have h := (show (N : ℝ) ≤ 4 * k by exact_mod_cast hNk)
    linarith
  have hlogN : Real.log N ≤ Real.log (4 * L) := Real.log_le_log hNpos hNreal
  have hlogpos : 0 ≤ Real.log (4 * L) := Real.log_nonneg (by linarith)
  have hMcost : (M : ℝ) * Real.log N ≤ L := by
    calc
      _ ≤ (M : ℝ) * Real.log (4 * L) := mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ ≤ (C * L ^ (0.92 : ℝ)) * Real.log (4 * L) :=
        mul_le_mul_of_nonneg_right hM hlogpos
      _ ≤ L := hcost
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbits : (2 : ℝ) ^ (5 * N + 1) ≤ Real.exp (5 * N + 1) := by
    calc
      _ ≤ (Real.exp 1) ^ (5 * N + 1) := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcard : (Fintype.card (ColumnCode N segments omitted imperfect) : ℝ) ≤
      (2 : ℝ) ^ (5 * N + 1) * (N : ℝ) ^ M := by
    exact_mod_cast card_columnCode_le N segments omitted imperfect
  calc
    _ ≤ (2 : ℝ) ^ (5 * N + 1) * (N : ℝ) ^ M := hcard
    _ ≤ Real.exp (5 * N + 1) * Real.exp ((M : ℝ) * Real.log N) := by
      rw [Real.exp_nat_mul, Real.exp_log hNpos]
      exact mul_le_mul_of_nonneg_right hbits (by positivity)
    _ = Real.exp ((5 * N + 1) + (M : ℝ) * Real.log N) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (44 * k) := by
      apply Real.exp_le_exp.mpr
      have hNbound : (N : ℝ) ≤ 4 * k := by exact_mod_cast hNk
      linarith

end TwoPointCorrelations
end MWalksForestCodeAsymptotics

section MWalksForestGeometry
namespace TwoPointCorrelations

open Finset

theorem independent_directions_closed_chain {K ι V : Type*} [Field K]
    [Fintype ι] [AddCommGroup V] [Module K V]
    (d : ι → V) (hd : LinearIndependent K d) (p : ι → V)
    (next : Equiv.Perm ι) (c : ι → K)
    (hstep : ∀ i, p (next i) - p i = c i • d i) : ∀ i, c i = 0 := by
  apply Fintype.linearIndependent_iff.mp hd c
  simp_rw [← hstep]
  rw [sum_sub_distrib, Equiv.sum_comp next p, sub_self]

theorem independent_lines_cycle_degenerate {K ι V : Type*} [Field K]
    [Fintype ι] [AddCommGroup V] [Module K V]
    (d : ι → V) (hd : LinearIndependent K d) (anchor p : ι → V)
    (next : Equiv.Perm ι)
    (hincidence : ∀ i, ∃ s t : K,
      p i = anchor i + s • d i ∧ p (next i) = anchor i + t • d i) :
    ∀ i, p (next i) = p i := by
  choose s t hs ht using hincidence
  have hstep (i : ι) : p (next i) - p i = (t i - s i) • d i := by
    rw [ht i, hs i, sub_smul]
    abel
  have hc := independent_directions_closed_chain d hd p next (fun i => t i - s i) hstep
  intro i
  apply sub_eq_zero.mp
  rw [hstep i, hc i, zero_smul]

end TwoPointCorrelations
end MWalksForestGeometry

section MWalksForestLeaves
namespace TwoPointCorrelations

open SimpleGraph

theorem finite_forest_has_leaf {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ x : V, ∀ y z : V, G.Adj x y → G.Adj x z → y = z := by
  classical
  let v : V := Classical.choice inferInstance
  let C := G.connectedComponentMk v
  have htree : C.toSimpleGraph.IsTree := hG.isTree_connectedComponent C
  let : Fintype C := Fintype.ofFinite C
  by_cases hsub : Subsingleton C
  · let : Subsingleton C := hsub
    refine ⟨v, ?_⟩
    intro y z hxy hxz
    have hyv : y = v := congrArg Subtype.val (Subsingleton.elim
      (⟨y, C.mem_supp_of_adj_mem_supp (show v ∈ C from rfl) hxy⟩ : C) ⟨v, rfl⟩)
    exact (hxy.ne hyv.symm).elim
  · let : Nontrivial C := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x, hx⟩ := htree.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    refine ⟨x.val, ?_⟩
    intro y z hxy hxz
    let y' : C := ⟨y, C.mem_supp_of_adj_mem_supp x.property hxy⟩
    let z' : C := ⟨z, C.mem_supp_of_adj_mem_supp x.property hxz⟩
    have hy' : C.toSimpleGraph.Adj x y' := hxy
    have hz' : C.toSimpleGraph.Adj x z' := hxz
    exact congrArg Subtype.val ((huniq y' hy').trans (huniq z' hz').symm)

end TwoPointCorrelations
end MWalksForestLeaves

section MWalksForestRepresentation
namespace TwoPointCorrelations

open SimpleGraph BinaryTree

theorem exists_forest_representation {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      ∀ a b, forestAdjacent t a b ↔ G.Adj a b := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type u) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.IsAcyclic →
        ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
          ∀ a b, forestAdjacent t a b ↔ G.Adj a b by
    exact h _ V rfl G hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V inst hcard G hG
    by_cases hn : n = 0
    · let : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      exact ⟨.nil, by simp [forestNodes], isEmptyElim, fun a => isEmptyElim a⟩
    · let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x, hx⟩ := finite_forest_has_leaf G hG
      let W := {v : V // v ≠ x}
      let H : SimpleGraph W := G.comap Subtype.val
      have hW : Fintype.card W < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := x) (by simp)
      have hH : H.IsAcyclic := hG.of_comap ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨t, ht, hcover, hadj⟩ := ih (Fintype.card W) hW W rfl H hH
      let u := t.map (Subtype.val : W → V)
      have hu : (forestNodes u).Nodup := by
        rw [forestNodes_map]
        exact ht.map Subtype.val_injective
      have hnx : x ∉ forestNodes u := by
        rw [forestNodes_map, List.mem_map]
        rintro ⟨v, _, hv⟩
        exact v.property hv
      have hcov (v : V) (hv : v ≠ x) : v ∈ forestNodes u := by
        rw [forestNodes_map]
        exact List.mem_map.mpr ⟨⟨v, hv⟩, hcover _, rfl⟩
      have hOld (a b : V) : forestAdjacent u a b ↔ a ≠ x ∧ b ≠ x ∧ G.Adj a b := by
        constructor
        · intro h
          have hm := forestAdjacent_mem u h
          have ha : a ≠ x := by intro hax; subst a; exact hnx hm.1
          have hb : b ≠ x := by intro hbx; subst b; exact hnx hm.2
          refine ⟨ha, hb, ?_⟩
          have hh := (forestAdjacent_map (Subtype.val : W → V) Subtype.val_injective t
            (⟨a, ha⟩ : W) (⟨b, hb⟩ : W)).mp h
          exact (hadj _ _).mp hh
        · rintro ⟨ha, hb, h⟩
          exact (forestAdjacent_map (Subtype.val : W → V) Subtype.val_injective t
            (⟨a, ha⟩ : W) (⟨b, hb⟩ : W)).mpr ((hadj _ _).mpr h)
      by_cases hneigh : ∃ p, G.Adj x p
      · obtain ⟨p, hxp⟩ := hneigh
        have hp : p ≠ x := hxp.ne.symm
        let s := attachForestLeaf p x u
        have hsperm := attachForestLeaf_nodes_perm p x u hu (hcov p hp)
        refine ⟨s, attachForestLeaf_nodup p x u hu (hcov p hp) hnx, ?_, ?_⟩
        · intro v
          apply hsperm.mem_iff.mpr
          by_cases hv : v = x
          · simp [hv]
          · simp [hcov v hv]
        · intro a b
          rw [attachForestLeaf_adjacent p x u hu (hcov p hp), hOld]
          constructor
          · rintro (⟨_, _, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hab
            · exact hxp.symm
            · exact hxp
          · intro hab
            by_cases ha : a = x
            · right; right
              subst a
              exact ⟨(hx b p hab hxp), rfl⟩
            · by_cases hb : b = x
              · right; left
                subst b
                exact ⟨hx a p hab.symm hxp, rfl⟩
              · exact Or.inl ⟨ha, hb, hab⟩
      · refine ⟨.node x .nil u, ?_, ?_, ?_⟩
        · simpa only [forestNodes, List.nil_append] using List.nodup_cons.mpr ⟨hnx, hu⟩
        · intro v
          by_cases hv : v = x
          · simp [forestNodes, hv]
          · simp [forestNodes, hcov v hv]
        · intro a b
          simp only [forestAdjacent, forestRoots, List.not_mem_nil, and_false, false_or]
          rw [hOld]
          constructor
          · exact And.right ∘ And.right
          · intro hab
            have ha : a ≠ x := by intro heq; subst a; exact hneigh ⟨b, hab⟩
            have hb : b ≠ x := by intro heq; subst b; exact hneigh ⟨a, hab.symm⟩
            exact ⟨ha, hb, hab⟩

lemma forest_representation_numNodes {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← forestNodes_length]
  apply le_antisymm ht.length_le_card
  have hsurj : Function.Surjective (fun i : Fin (forestNodes t).length => (forestNodes t).get i) := by
    intro v
    exact List.mem_iff_get.mp (hcover v)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj

end TwoPointCorrelations
end MWalksForestRepresentation

section MWalksCanonicalForest
namespace TwoPointCorrelations

open SimpleGraph BinaryTree

variable {V W : Type*}

def forestIndexEquiv [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t) :
    V ≃ Fin (forestNodes t).length :=
  (List.Nodup.getEquivOfForallMemList (forestNodes t) ht hc).symm

@[simp] lemma forestIndexEquiv_val [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t) (v : V) :
    (forestIndexEquiv t ht hc v).val = (forestNodes t).idxOf v := rfl

lemma forest_shape_length (t : BinaryTree V) (s : BinaryTree W)
    (h : t.map (fun _ => ()) = s.map (fun _ => ())) :
    (forestNodes t).length = (forestNodes s).length := by
  simpa only [forestNodes_length, forest_numNodes_map] using congrArg numNodes h

def forestShapeEquiv [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) : V ≃ W :=
  (forestIndexEquiv t ht hc).trans
    ((finCongr (forest_shape_length t s hshape)).trans (forestIndexEquiv s hs hd).symm)

@[simp] theorem forestShapeEquiv_index [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) (v : V) :
    (forestNodes s).idxOf (forestShapeEquiv t s ht hc hs hd hshape v) =
      (forestNodes t).idxOf v := by
  change (forestIndexEquiv s hs hd (forestShapeEquiv t s ht hc hs hd hshape v)).val = _
  simp only [forestShapeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem forestShapeEquiv_adjacent [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) (a b : V) :
    forestAdjacent s (forestShapeEquiv t s ht hc hs hd hshape a)
      (forestShapeEquiv t s ht hc hs hd hshape b) ↔ forestAdjacent t a b := by
  rw [← numberForest_adjacent s hs hd, forestShapeEquiv_index, forestShapeEquiv_index,
    ← numberForest_eq_of_same_shape t s hshape 0, numberForest_adjacent t ht hc]

def representedGraphIso [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) : G ≃g H where
  toEquiv := forestShapeEquiv t s ht hc hs hd hshape
  map_rel_iff' := by
    intro a b
    rw [← hH, forestShapeEquiv_adjacent t s ht hc hs hd hshape, hG]

end TwoPointCorrelations
end MWalksCanonicalForest

section MWalksForestPathCode
namespace TwoPointCorrelations

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem forest_path_support_identified (e : G ≃g H) (hH : H.IsAcyclic)
    {a b : V} (p : G.Walk a b) (q : H.Walk (e a) (e b))
    (hp : p.IsPath) (hq : q.IsPath) : p.support.map e = q.support := by
  have heq : p.map e.toHom = q := by
    exact Subtype.mk.inj (hH.subsingleton_path (e a) (e b) |>.elim
      ⟨p.map e.toHom, hp.map e.injective⟩ ⟨q, hq⟩)
  have hh := congrArg SimpleGraph.Walk.support heq
  rw [SimpleGraph.Walk.support_map] at hh
  exact hh

theorem represented_walk_same_code [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ()))
    (hGa : G.IsAcyclic) (hHa : H.IsAcyclic)
    {a b : V} (p : G.Walk a b)
    (q : H.Walk (forestShapeEquiv t s ht hc hs hd hshape a)
      (forestShapeEquiv t s ht hc hs hd hshape b))
    (hp : List.IsChain (· ≠ ·) p.edges) (hq : List.IsChain (· ≠ ·) q.edges) :
    p.support.map (fun v => (forestNodes t).idxOf v) =
      q.support.map (fun w => (forestNodes s).idxOf w) := by
  let e := representedGraphIso G H t s ht hc hs hd hG hH hshape
  have hsupport := forest_path_support_identified e hHa p q
    ((hGa.isPath_iff_isChain p).mpr hp) ((hHa.isPath_iff_isChain q).mpr hq)
  calc
    _ = (p.support.map e).map (fun w => (forestNodes s).idxOf w) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro v _
      exact (forestShapeEquiv_index t s ht hc hs hd hshape v).symm
    _ = _ := congrArg (List.map (fun w => (forestNodes s).idxOf w)) hsupport

theorem represented_walk_same_endpoints [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ()))
    (hGa : G.IsAcyclic) (hHa : H.IsAcyclic)
    {a b : V} {c d : W} (p : G.Walk a b) (q : H.Walk c d)
    (hp : List.IsChain (· ≠ ·) p.edges) (hq : List.IsChain (· ≠ ·) q.edges)
    (ha : (forestNodes t).idxOf a = (forestNodes s).idxOf c)
    (hb : (forestNodes t).idxOf b = (forestNodes s).idxOf d) :
    p.support.map (fun v => (forestNodes t).idxOf v) =
      q.support.map (fun w => (forestNodes s).idxOf w) := by
  have hleft : forestShapeEquiv t s ht hc hs hd hshape a = c :=
    preorder_index_injective s hd ((forestShapeEquiv_index t s ht hc hs hd hshape a).trans ha)
  have hright : forestShapeEquiv t s ht hc hs hd hshape b = d :=
    preorder_index_injective s hd ((forestShapeEquiv_index t s ht hc hs hd hshape b).trans hb)
  have h := represented_walk_same_code t s ht hc hs hd hG hH hshape hGa hHa p
    (q.copy hleft.symm hright.symm) hp (by simpa only [Walk.edges_copy] using hq)
  simpa only [Walk.support_copy] using h

end TwoPointCorrelations
end MWalksForestPathCode

section MWalksForestPathCounting
namespace TwoPointCorrelations

open SimpleGraph

structure ForestPathData (N segments : ℕ) where
  vertices : ℕ
  vertex_bound : vertices ≤ N
  graph : SimpleGraph (Fin vertices)
  acyclic : graph.IsAcyclic
  tree : BinaryTree (Fin vertices)
  nodup : (forestNodes tree).Nodup
  cover : ∀ v, v ∈ forestNodes tree
  adjacent : ∀ a b, forestAdjacent tree a b ↔ graph.Adj a b
  color : Fin vertices → Bool
  start : Fin segments → Fin vertices
  finish : Fin segments → Fin vertices
  walk : ∀ i, graph.Walk (start i) (finish i)
  reduced : ∀ i, List.IsChain (· ≠ ·) (walk i).edges

namespace ForestPathData

variable {N segments : ℕ}

def pattern (d : ForestPathData N segments) : Fin segments → List ℕ :=
  fun i => (d.walk i).support.map (fun v => (forestNodes d.tree).idxOf v)

def shape (d : ForestPathData N segments) : {t : BinaryTree Bool // t.numNodes ≤ N} :=
  ⟨d.tree.map d.color, by
    rw [forest_numNodes_map, forest_representation_numNodes d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩

def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [forestNodes_length, forest_representation_numNodes d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩

abbrev Code (N segments : ℕ) :=
  {t : BinaryTree Bool // t.numNodes ≤ N} × (Fin segments → Fin N × Fin N)

def code (d : ForestPathData N segments) : Code N segments :=
  (d.shape, fun i => (d.index (d.start i), d.index (d.finish i)))

theorem pattern_eq_of_code_eq (d e : ForestPathData N segments) (h : d.code = e.code) :
    d.pattern = e.pattern := by
  have hshape : d.tree.map (fun _ => ()) = e.tree.map (fun _ => ()) := by
    have ht : d.tree.map d.color = e.tree.map e.color :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have hu := congrArg (fun t => t.map (fun _ => ())) ht
    simpa only [← BinaryTree.comp_map, Function.comp_def] using hu
  have hend := congrArg Prod.snd h
  funext i
  apply represented_walk_same_endpoints d.tree e.tree d.nodup d.cover e.nodup e.cover
    d.adjacent e.adjacent hshape d.acyclic e.acyclic (d.walk i) (e.walk i)
    (d.reduced i) (e.reduced i)
  · exact congrArg Fin.val (congrArg Prod.fst (congrFun hend i))
  · exact congrArg Fin.val (congrArg Prod.snd (congrFun hend i))

theorem card_code_le (N segments : ℕ) :
    Fintype.card (Code N segments) ≤ 2 ^ (3 * N + 1) * N ^ (2 * segments) := by
  have ht : Fintype.card {t : BinaryTree Bool // t.numNodes ≤ N} ≤ 2 ^ (3 * N + 1) := by
    simpa only [Nat.card_eq_fintype_card] using card_bounded_forests N
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (3 * N + 1) * (N * N) ^ segments := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [← pow_two, ← pow_mul]

end ForestPathData

def RealizableForestPaths (N segments : ℕ) :=
  {p : Fin segments → List ℕ // ∃ d : ForestPathData N segments, d.pattern = p}

noncomputable def realizableForestPathCode {N segments : ℕ}
    (p : RealizableForestPaths N segments) : ForestPathData.Code N segments :=
  p.property.choose.code

theorem realizableForestPathCode_injective (N segments : ℕ) :
    Function.Injective (@realizableForestPathCode N segments) := by
  intro p q h
  apply Subtype.ext
  have hp := p.property.choose_spec
  have hq := q.property.choose_spec
  exact hp.symm.trans ((ForestPathData.pattern_eq_of_code_eq _ _ h).trans hq)

theorem card_realizable_forest_paths (N segments : ℕ) :
    Nat.card (RealizableForestPaths N segments) ≤
      2 ^ (3 * N + 1) * N ^ (2 * segments) := by
  have h := Nat.card_le_card_of_injective (@realizableForestPathCode N segments)
    (realizableForestPathCode_injective N segments)
  exact h.trans (by
    simpa only [Nat.card_eq_fintype_card] using ForestPathData.card_code_le N segments)

end TwoPointCorrelations
end MWalksForestPathCounting

section MWalksColumnDecoder
namespace TwoPointCorrelations

noncomputable def decodeForestPaths {N segments : ℕ}
    (code : ForestPathData.Code N segments) : Fin segments → List ℕ := by
  classical
  exact if h : ∃ d : ForestPathData N segments, d.code = code then h.choose.pattern else fun _ => []

theorem decodeForestPaths_code {N segments : ℕ} (d : ForestPathData N segments) :
    decodeForestPaths d.code = d.pattern := by
  classical
  unfold decodeForestPaths
  split_ifs with h
  · exact ForestPathData.pattern_eq_of_code_eq _ _ h.choose_spec
  · exact (h ⟨d, rfl⟩).elim

inductive CanonicalColumnLabel
  | regular : ℕ → CanonicalColumnLabel
  | omitted : ℕ → CanonicalColumnLabel
  | freshImperfect : ℕ → CanonicalColumnLabel
  deriving DecidableEq

def evenEntries {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenEntries rest

def mergeColumnRuns {α : Type*} : List Bool → List (List α) → List α → List α
  | [], _, _ => []
  | true :: mask, regular, omitted =>
      regular.headD [] ++ mergeColumnRuns mask regular.tail omitted
  | false :: mask, regular, omitted =>
      omitted.head?.toList ++ mergeColumnRuns mask regular omitted.tail

lemma mergeColumnRuns_empty {α : Type*} (mask : List Bool) :
    mergeColumnRuns mask ([] : List (List α)) [] = [] := by
  induction mask with
  | nil => rfl
  | cons b mask ih => cases b <;> simp [mergeColumnRuns, ih]

theorem mergeColumnRuns_recover {α : Type*} (pieces : List (List α ⊕ α))
    (padding : List Bool) :
    mergeColumnRuns
      (pieces.map (fun x => match x with | .inl _ => true | .inr _ => false) ++ padding)
      (pieces.filterMap (fun x => match x with | .inl a => some a | .inr _ => none))
      (pieces.filterMap (fun x => match x with | .inl _ => none | .inr a => some a)) =
        pieces.flatMap (fun x => match x with | .inl a => a | .inr a => [a]) := by
  induction pieces with
  | nil => exact mergeColumnRuns_empty padding
  | cons piece pieces ih => cases piece <;> simp [mergeColumnRuns, ih]

def expandColumnRuns : List (Bool × Bool) → List CanonicalColumnLabel →
    Option CanonicalColumnLabel → List (Option CanonicalColumnLabel)
  | [], _, _ => []
  | (true, _) :: flags, runs, _ => none :: expandColumnRuns flags runs none
  | (false, true) :: flags, runs, _ =>
      runs.head? :: expandColumnRuns flags runs.tail runs.head?
  | (false, false) :: flags, runs, previous =>
      previous :: expandColumnRuns flags runs previous

theorem expandColumnRuns_repeat (n : ℕ) (flags : List (Bool × Bool))
    (runs : List CanonicalColumnLabel) (previous : Option CanonicalColumnLabel) :
    expandColumnRuns (List.replicate n (false, false) ++ flags) runs previous =
      List.replicate n previous ++ expandColumnRuns flags runs previous := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, expandColumnRuns, ih]

theorem expandColumnRuns_one_run (n : ℕ) (a : CanonicalColumnLabel)
    (flags : List (Bool × Bool)) (runs : List CanonicalColumnLabel)
    (previous : Option CanonicalColumnLabel) :
    expandColumnRuns ((false, true) :: (List.replicate n (false, false) ++ flags))
        (a :: runs) previous =
      List.replicate (n + 1) (some a) ++ expandColumnRuns flags runs (some a) := by
  simp only [expandColumnRuns, List.head?_cons, List.tail_cons, expandColumnRuns_repeat,
    List.replicate_succ, List.cons_append]

@[simp] theorem expandColumnRuns_length (flags : List (Bool × Bool))
    (runs : List CanonicalColumnLabel) (previous : Option CanonicalColumnLabel) :
    (expandColumnRuns flags runs previous).length = flags.length := by
  induction flags generalizing runs previous with
  | nil => rfl
  | cons flag flags ih => cases flag with
    | mk imperfect newRun =>
      cases imperfect <;> cases newRun <;> simp [expandColumnRuns, ih]

def attachImperfectLabels (full : List (Option CanonicalColumnLabel)) :
    List (Option CanonicalColumnLabel) → List ℕ → List CanonicalColumnLabel
  | [], _ => []
  | some a :: rest, refs => a :: attachImperfectLabels full rest refs
  | none :: rest, refs =>
      let j := refs.headD 0
      ((full[j]?.join).getD (.freshImperfect j)) ::
        attachImperfectLabels full rest refs.tail

@[simp] theorem attachImperfectLabels_length (full rest : List (Option CanonicalColumnLabel))
    (refs : List ℕ) : (attachImperfectLabels full rest refs).length = rest.length := by
  induction rest generalizing refs with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [attachImperfectLabels, ih]

abbrev ColumnDecoderCode (N segments omitted imperfect : ℕ) :=
  ForestPathData.Code N segments ×
    (Fin N → Bool) × (Fin N → Bool × Bool) ×
    (Fin omitted → Fin N) × (Fin imperfect → Fin N)

noncomputable def decodeColumnLabels {N segments omitted imperfect : ℕ}
    (code : ColumnDecoderCode N segments omitted imperfect) : List CanonicalColumnLabel :=
  let paths := List.ofFn (fun i => (evenEntries (decodeForestPaths code.1 i)).map
    CanonicalColumnLabel.regular)
  let omittedLabels := List.ofFn (fun i => CanonicalColumnLabel.omitted (code.2.2.2.1 i).val)
  let runs := mergeColumnRuns (List.ofFn code.2.1) paths omittedLabels
  let full := expandColumnRuns (List.ofFn code.2.2.1) runs none
  attachImperfectLabels full full (List.ofFn (fun i => (code.2.2.2.2 i).val))

theorem decodeColumnLabels_length {N segments omitted imperfect : ℕ}
    (code : ColumnDecoderCode N segments omitted imperfect) :
    (decodeColumnLabels code).length = N := by
  simp only [decodeColumnLabels, attachImperfectLabels_length, expandColumnRuns_length,
    List.length_ofFn]

noncomputable def decodeColumnPattern {N segments omitted imperfect : ℕ}
    (code : ColumnDecoderCode N segments omitted imperfect) : Fin N → Fin N → Bool :=
  fun i j => decide ((decodeColumnLabels code).getD i (.freshImperfect 0) =
    (decodeColumnLabels code).getD j (.freshImperfect 0))

theorem card_columnDecoderCode_le (N segments omitted imperfect : ℕ) :
    Fintype.card (ColumnDecoderCode N segments omitted imperfect) ≤
      2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect) := by
  have h := ForestPathData.card_code_le N segments
  calc
    _ = Fintype.card (ForestPathData.Code N segments) *
        (2 ^ N * ((2 * 2) ^ N * (N ^ omitted * N ^ imperfect))) := by
      simp only [ColumnDecoderCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    _ ≤ (2 ^ (3 * N + 1) * N ^ (2 * segments)) *
        (2 ^ N * ((2 * 2) ^ N * (N ^ omitted * N ^ imperfect))) :=
      Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [mul_pow]
      calc
        _ = (2 ^ (3 * N + 1) * 2 ^ N * 2 ^ N * 2 ^ N) *
            (N ^ (2 * segments) * N ^ omitted * N ^ imperfect) := by ring
        _ = _ := by
          have hb : 2 ^ (3 * N + 1) * 2 ^ N * 2 ^ N * 2 ^ N =
              2 ^ (6 * N + 1) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            omega
          rw [hb, ← pow_add, ← pow_add]

theorem card_decoded_column_patterns (N segments omitted imperfect : ℕ) :
    Nat.card (Set.range (@decodeColumnPattern N segments omitted imperfect)) ≤
      2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect) := by
  let f := @decodeColumnPattern N segments omitted imperfect
  have h : Nat.card (Set.range f) ≤ Nat.card (ColumnDecoderCode N segments omitted imperfect) :=
    Nat.card_le_card_of_surjective (fun c => (⟨f c, c, rfl⟩ : Set.range f)) (by
      rintro ⟨_, c, rfl⟩
      exact ⟨c, rfl⟩)
  exact h.trans (by
    simpa only [Nat.card_eq_fintype_card] using card_columnDecoderCode_le N segments omitted imperfect)

end TwoPointCorrelations
end MWalksColumnDecoder

section MWalksColumnDecoderAsymptotics
namespace TwoPointCorrelations

open Filter

theorem eventually_column_decoder_exponential (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k N segments omitted imperfect : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      ((2 * segments + omitted + imperfect : ℕ) : ℝ) ≤ C * L ^ (0.92 : ℝ) →
      (Fintype.card (ColumnDecoderCode N segments omitted imperfect) : ℝ) ≤
        Real.exp (52 * k) := by
  filter_upwards [eventually_ge_atTop 4, eventually_forest_endpoint_cost C hC] with L hL hcost
  intro k N segments omitted imperfect hklo hkhi hN hNk hM
  let M := 2 * segments + omitted + imperfect
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNreal : (N : ℝ) ≤ 4 * L := by
    have h := (show (N : ℝ) ≤ 4 * k by exact_mod_cast hNk)
    linarith
  have hlogN : Real.log N ≤ Real.log (4 * L) := Real.log_le_log hNpos hNreal
  have hlogpos : 0 ≤ Real.log (4 * L) := Real.log_nonneg (by linarith)
  have hMcost : (M : ℝ) * Real.log N ≤ L := by
    calc
      _ ≤ (M : ℝ) * Real.log (4 * L) := mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ ≤ (C * L ^ (0.92 : ℝ)) * Real.log (4 * L) :=
        mul_le_mul_of_nonneg_right hM hlogpos
      _ ≤ L := hcost
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbits : (2 : ℝ) ^ (6 * N + 1) ≤ Real.exp (6 * N + 1) := by
    calc
      _ ≤ (Real.exp 1) ^ (6 * N + 1) := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcard : (Fintype.card (ColumnDecoderCode N segments omitted imperfect) : ℝ) ≤
      (2 : ℝ) ^ (6 * N + 1) * (N : ℝ) ^ M := by
    exact_mod_cast card_columnDecoderCode_le N segments omitted imperfect
  calc
    _ ≤ (2 : ℝ) ^ (6 * N + 1) * (N : ℝ) ^ M := hcard
    _ ≤ Real.exp (6 * N + 1) * Real.exp ((M : ℝ) * Real.log N) := by
      rw [Real.exp_nat_mul, Real.exp_log hNpos]
      exact mul_le_mul_of_nonneg_right hbits (by positivity)
    _ = Real.exp ((6 * N + 1) + (M : ℝ) * Real.log N) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (52 * k) := by
      apply Real.exp_le_exp.mpr
      have hNbound : (N : ℝ) ≤ 4 * k := by exact_mod_cast hNk
      linarith

end TwoPointCorrelations
end MWalksColumnDecoderAsymptotics

section MBoundsBoundedColumnCodes
namespace TwoPointCorrelations

open Finset Filter

abbrev BoundedColumnDecoderCode (N segments omitted imperfect : ℕ) :=
  Σ s : Fin (segments + 1), Σ o : Fin (omitted + 1), Σ i : Fin (imperfect + 1),
    ColumnDecoderCode N s.val o.val i.val

theorem card_boundedColumnDecoderCode_le (N segments omitted imperfect : ℕ) (hN : 1 ≤ N) :
    Fintype.card (BoundedColumnDecoderCode N segments omitted imperfect) ≤
      ((segments + 1) * (omitted + 1) * (imperfect + 1)) *
        (2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect)) := by
  simp only [BoundedColumnDecoderCode, Fintype.card_sigma]
  calc
    _ ≤ ∑ _s : Fin (segments + 1), ∑ _o : Fin (omitted + 1), ∑ _i : Fin (imperfect + 1),
        (2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect)) := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro o _
      apply sum_le_sum
      intro i _
      apply (card_columnDecoderCode_le N s.val o.val i.val).trans
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right hN (by omega)
    _ = _ := by simp [mul_assoc]

noncomputable def decodeBoundedColumnPattern {N segments omitted imperfect : ℕ}
    (code : BoundedColumnDecoderCode N segments omitted imperfect) : Fin N → Fin N → Bool :=
  decodeColumnPattern code.2.2.2

theorem card_bounded_column_patterns (N segments omitted imperfect : ℕ) (hN : 1 ≤ N) :
    Nat.card (Set.range (@decodeBoundedColumnPattern N segments omitted imperfect)) ≤
      ((segments + 1) * (omitted + 1) * (imperfect + 1)) *
        (2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect)) := by
  let f := @decodeBoundedColumnPattern N segments omitted imperfect
  have hr : Nat.card (Set.range f) ≤ Nat.card (BoundedColumnDecoderCode N segments omitted imperfect) :=
    Nat.card_le_card_of_surjective (fun c => (⟨f c, c, rfl⟩ : Set.range f)) (by
      rintro ⟨_, c, rfl⟩
      exact ⟨c, rfl⟩)
  exact hr.trans (by simpa only [Nat.card_eq_fintype_card] using
    card_boundedColumnDecoderCode_le N segments omitted imperfect hN)

theorem eventually_bounded_column_code_exponential (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k N segments omitted imperfect : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      segments ≤ N → omitted ≤ N → imperfect ≤ N →
      ((2 * segments + omitted + imperfect : ℕ) : ℝ) ≤ C * L ^ (0.92 : ℝ) →
      (Fintype.card (BoundedColumnDecoderCode N segments omitted imperfect) : ℝ) ≤
        Real.exp (64 * k) := by
  filter_upwards [eventually_column_decoder_exponential C hC] with L hcode
  intro k N segments omitted imperfect hklo hkhi hN hNk hS hO hI hbudget
  have heach (s : Fin (segments + 1)) (o : Fin (omitted + 1)) (i : Fin (imperfect + 1)) :
      (Fintype.card (ColumnDecoderCode N s.val o.val i.val) : ℝ) ≤ Real.exp (52 * k) := by
    apply hcode k N s.val o.val i.val hklo hkhi hN hNk
    apply le_trans _ hbudget
    exact_mod_cast (show 2 * s.val + o.val + i.val ≤ 2 * segments + omitted + imperfect by omega)
  have hfactor (a : ℕ) (ha : a ≤ N) : (a : ℝ) + 1 ≤ Real.exp N := by
    have h : (a : ℝ) ≤ N := by exact_mod_cast ha
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hcounts : ((segments : ℝ) + 1) * (omitted + 1) * (imperfect + 1) ≤
      Real.exp (3 * N) := by
    calc
      _ ≤ Real.exp N * Real.exp N * Real.exp N := by
        gcongr
        · exact hfactor segments hS
        · exact hfactor omitted hO
        · exact hfactor imperfect hI
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = ∑ s : Fin (segments + 1), ∑ o : Fin (omitted + 1), ∑ i : Fin (imperfect + 1),
        (Fintype.card (ColumnDecoderCode N s.val o.val i.val) : ℝ) := by
      simp only [BoundedColumnDecoderCode, Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _s : Fin (segments + 1), ∑ _o : Fin (omitted + 1), ∑ _i : Fin (imperfect + 1),
        Real.exp (52 * k) := by
      exact sum_le_sum (fun s _ => sum_le_sum (fun o _ => sum_le_sum (fun i _ => heach s o i)))
    _ = (((segments : ℝ) + 1) * (omitted + 1) * (imperfect + 1)) * Real.exp (52 * k) := by
      simp [mul_assoc]
    _ ≤ Real.exp (3 * N) * Real.exp (52 * k) :=
      mul_le_mul_of_nonneg_right hcounts (Real.exp_pos _).le
    _ = Real.exp (3 * N + 52 * k) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (64 * k) := by
      apply Real.exp_le_exp.mpr
      have h : (N : ℝ) ≤ 4 * k := by exact_mod_cast hNk
      linarith

end TwoPointCorrelations
end MBoundsBoundedColumnCodes

section MWalksColumnBudget
namespace TwoPointCorrelations

open Filter

lemma eventually_short_block_floor :
    ∀ᶠ L : ℝ in atTop, L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ := by
  have h := (tendsto_rpow_atTop (show 0 < (1 / 10 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [h] with L hL
  have hf := Nat.lt_floor_add_one (L ^ (1 / 10 : ℝ))
  have hp : (0 : ℝ) < (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
  exact ⟨by linarith, by exact_mod_cast hp⟩

theorem column_budget_bound (L : ℝ) (hL : 1 ≤ L)
    (n s imperfect omittedLabels blocks segments omittedRuns : ℕ)
    (hn : (n : ℝ) ≤ 2 * L)
    (hs : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hI : (imperfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hO : (omittedLabels : ℝ) ≤ 2 * L ^ (1 / 50 : ℝ))
    (hB : blocks ≤ n / s + imperfect + 2)
    (hS : segments ≤ (omittedLabels + 1) * blocks)
    (hR : omittedRuns ≤ omittedLabels * blocks) :
    ((2 * segments + omittedRuns + imperfect : ℕ) : ℝ) ≤ 66 * L ^ (0.92 : ℝ) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hspos : (0 : ℝ) < s := (by positivity : (0 : ℝ) < L ^ (1 / 10 : ℝ) / 2).trans_le hs
  have hr : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hd : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hId : (imperfect : ℝ) ≤ 2 * L ^ (9 / 10 : ℝ) := hI.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num))
  have hprod : L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hdiv : ((n / s : ℕ) : ℝ) ≤ 4 * L ^ (9 / 10 : ℝ) := by
    apply Nat.cast_div_le.trans
    apply (div_le_iff₀ hspos).mpr
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * L ^ (9 / 10 : ℝ) by positivity)
    calc
      (n : ℝ) ≤ 2 * L := hn
      _ = 2 * (L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by rw [hprod]
      _ = 4 * L ^ (9 / 10 : ℝ) * (L ^ (1 / 10 : ℝ) / 2) := by ring
      _ ≤ _ := hm
  have hB' : (blocks : ℝ) ≤ 8 * L ^ (9 / 10 : ℝ) := by
    have hb : (blocks : ℝ) ≤ ((n / s : ℕ) : ℝ) + imperfect + 2 := by exact_mod_cast hB
    linarith
  have hS' : (segments : ℝ) ≤ ((omittedLabels : ℝ) + 1) * blocks := by exact_mod_cast hS
  have hR' : (omittedRuns : ℝ) ≤ (omittedLabels : ℝ) * blocks := by exact_mod_cast hR
  have hfactor : 3 * (omittedLabels : ℝ) + 2 ≤ 8 * L ^ (1 / 50 : ℝ) := by linarith
  have hcost : (2 * (segments : ℝ) + omittedRuns + imperfect) ≤
      (3 * (omittedLabels : ℝ) + 2) * blocks + imperfect := by nlinarith
  have hm := mul_le_mul hfactor hB' (Nat.cast_nonneg blocks) (by positivity)
  have hI' : (imperfect : ℝ) ≤ 2 * (L ^ (1 / 50 : ℝ) * L ^ (9 / 10 : ℝ)) := by
    have ht := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hLp.le (9 / 10 : ℝ))
    nlinarith
  have hp : L ^ (1 / 50 : ℝ) * L ^ (9 / 10 : ℝ) = L ^ (0.92 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  push_cast
  nlinarith

end TwoPointCorrelations
end MWalksColumnBudget

section MWalksColumnPatternRecovery
namespace TwoPointCorrelations

noncomputable def decodeColumnPrefixPattern {n N S O I : ℕ} (hn : n ≤ N)
    (code : ColumnDecoderCode N S O I) : Fin n → Fin n → Bool :=
  fun i j => decodeColumnPattern code (Fin.castLE hn i) (Fin.castLE hn j)

theorem column_prefix_pattern_recovers {α : Type*} [DecidableEq α] {n N S O I : ℕ}
    (hn : n ≤ N) (code : ColumnDecoderCode N S O I)
    (label : Fin n → α) (names : Fin n → CanonicalColumnLabel)
    (hprefix : (decodeColumnLabels code).take n = List.ofFn names)
    (heq : ∀ i j, names i = names j ↔ label i = label j) :
    decodeColumnPrefixPattern hn code = fun i j => decide (label i = label j) := by
  have hlookup (i : Fin n) :
      (decodeColumnLabels code).getD i.val (.freshImperfect 0) = names i := by
    have h := congrArg (fun l => l.getD i.val (.freshImperfect 0)) hprefix
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt,
      List.getElem?_ofFn, dite_eq_left i.isLt, Fin.eta, Option.getD_some] using h
  funext i j
  unfold decodeColumnPrefixPattern decodeColumnPattern
  simp only [Fin.val_castLE, hlookup]
  simp only [heq i j]

theorem card_column_prefix_patterns {n N S O I : ℕ} (hn : n ≤ N) :
    Nat.card (Set.range (@decodeColumnPrefixPattern n N S O I hn)) ≤
      2 ^ (6 * N + 1) * N ^ (2 * S + O + I) := by
  let f := @decodeColumnPrefixPattern n N S O I hn
  have h := Nat.card_le_card_of_surjective (fun code => (⟨f code, code, rfl⟩ : Set.range f))
    (by rintro ⟨_, code, rfl⟩; exact ⟨code, rfl⟩)
  exact h.trans (by simpa only [Nat.card_eq_fintype_card] using card_columnDecoderCode_le N S O I)

end TwoPointCorrelations
end MWalksColumnPatternRecovery

section MWalksColumnCodeUniverse
namespace TwoPointCorrelations

open Filter

noncomputable def columnBudgetCap (N : ℕ) (L : ℝ) : ℕ :=
  min N ⌊66 * L ^ (0.92 : ℝ)⌋₊

noncomputable abbrev BudgetColumnCode (N : ℕ) (L : ℝ) :=
  BoundedColumnDecoderCode N (columnBudgetCap N L) (columnBudgetCap N L) (columnBudgetCap N L)

noncomputable def decodeBudgetColumnPattern {n N : ℕ} {L : ℝ} (hn : n ≤ N)
    (code : BudgetColumnCode N L) : Fin n → Fin n → Bool :=
  decodeColumnPrefixPattern hn code.2.2.2

theorem budget_column_code_of_counts {n N S O I : ℕ} {L : ℝ}
    (hn : n ≤ N) (hS : S ≤ N) (hO : O ≤ N) (hI : I ≤ N)
    (hcost : ((2 * S + O + I : ℕ) : ℝ) ≤ 66 * L ^ (0.92 : ℝ))
    (code : ColumnDecoderCode N S O I) :
    ∃ full : BudgetColumnCode N L,
      decodeBudgetColumnPattern hn full = decodeColumnPrefixPattern hn code := by
  have htotal : 2 * S + O + I ≤ ⌊66 * L ^ (0.92 : ℝ)⌋₊ := Nat.le_floor hcost
  have hs : S < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  have ho : O < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  have hi : I < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  exact ⟨⟨⟨S, hs⟩, ⟨O, ho⟩, ⟨I, hi⟩, code⟩, rfl⟩

theorem eventually_budget_column_code_card :
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      (Fintype.card (BudgetColumnCode N L) : ℝ) ≤ Real.exp (64 * k) := by
  filter_upwards [eventually_bounded_column_code_exponential 264 (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L h hL
  intro k N hklo hkhi hN hNk
  have hc : columnBudgetCap N L ≤ N := Nat.min_le_left _ _
  have hfloor : (columnBudgetCap N L : ℝ) ≤ 66 * L ^ (0.92 : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ 66 * L ^ (0.92 : ℝ) by positivity)
    have hm : (columnBudgetCap N L : ℝ) ≤ ⌊66 * L ^ (0.92 : ℝ)⌋₊ := by
      exact_mod_cast (Nat.min_le_right N ⌊66 * L ^ (0.92 : ℝ)⌋₊)
    exact hm.trans hf
  apply h k N _ _ _ hklo hkhi hN hNk hc hc hc
  push_cast
  nlinarith

theorem card_budget_column_patterns {n N : ℕ} {L : ℝ} (hn : n ≤ N) :
    Nat.card (Set.range (@decodeBudgetColumnPattern n N L hn)) ≤
      Fintype.card (BudgetColumnCode N L) := by
  let f := @decodeBudgetColumnPattern n N L hn
  have hr := Nat.card_le_card_of_surjective
    (fun c => (⟨f c, c, rfl⟩ : Set.range f)) (by
      rintro ⟨_, c, rfl⟩
      exact ⟨c, rfl⟩)
  simpa only [Nat.card_eq_fintype_card] using hr

noncomputable abbrev BudgetColumnArrayCode (J N : ℕ) (L : ℝ) :=
  Fin J → BudgetColumnCode N L

noncomputable instance budgetColumnArrayFintype (J N : ℕ) (L : ℝ) :
    Fintype (BudgetColumnArrayCode J N L) := by
  classical
  letI : Fintype (BudgetColumnCode N L) := inferInstance
  exact Pi.instFintype

noncomputable def decodeBudgetColumnArray {n J N : ℕ} {L : ℝ} (hn : n ≤ N)
    (code : BudgetColumnArrayCode J N L) : Fin J → Fin n → Fin n → Bool :=
  fun j => decodeBudgetColumnPattern hn (code j)

theorem budget_column_array_cover {n J N : ℕ} {L : ℝ} (hn : n ≤ N)
    (pattern : Fin J → Fin n → Fin n → Bool)
    (h : ∀ j, ∃ code : BudgetColumnCode N L, decodeBudgetColumnPattern hn code = pattern j) :
    ∃ code : BudgetColumnArrayCode J N L, decodeBudgetColumnArray hn code = pattern := by
  classical
  choose code hc using h
  exact ⟨code, funext hc⟩

theorem eventually_budget_column_array_card :
    ∀ᶠ L : ℝ in atTop, ∀ k J N : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      (Fintype.card (BudgetColumnArrayCode J N L) : ℝ) ≤ Real.exp (64 * k * J) := by
  filter_upwards [eventually_budget_column_code_card] with L h
  intro k J N hklo hkhi hN hNk
  let : Fintype (BudgetColumnCode N L) := inferInstance
  have hc := h k N hklo hkhi hN hNk
  calc
    _ = (Fintype.card (BudgetColumnCode N L) : ℝ) ^ J := by
      simp only [BudgetColumnArrayCode, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    _ ≤ (Real.exp (64 * k)) ^ J := pow_le_pow_left₀ (by positivity) hc J
    _ = Real.exp (64 * k * J) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end TwoPointCorrelations
end MWalksColumnCodeUniverse

section MWalksColumnRunEncoding
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in

theorem mergeColumnRuns_append (pieces : List (List α ⊕ α))
    (padding : List Bool) (regularTail : List (List α)) (omittedTail : List α) :
    mergeColumnRuns
      (pieces.map (Sum.elim (fun _ => true) (fun _ => false)) ++ padding)
      (pieces.filterMap (Sum.elim some (fun _ => none)) ++ regularTail)
      (pieces.filterMap (Sum.elim (fun _ => none) some) ++ omittedTail) =
        pieces.flatMap (Sum.elim id List.singleton) ++
          mergeColumnRuns padding regularTail omittedTail := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih => cases piece <;>
      simp [mergeColumnRuns, List.filterMap_cons, Sum.elim, List.singleton, ih, List.append_assoc]

def columnFlags : List (Option α) → Option α → List (Bool × Bool)
  | [], _ => []
  | none :: rest, _ => (true, false) :: columnFlags rest none
  | some a :: rest, previous =>
      (false, decide (previous ≠ some a)) :: columnFlags rest (some a)

def columnRunHeads : List (Option α) → Option α → List α
  | [], _ => []
  | none :: rest, _ => columnRunHeads rest none
  | some a :: rest, previous =>
      if previous = some a then columnRunHeads rest (some a)
      else a :: columnRunHeads rest (some a)

@[simp] theorem columnFlags_length (entries : List (Option α)) (previous : Option α) :
    (columnFlags entries previous).length = entries.length := by
  induction entries generalizing previous with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [columnFlags, ih]

theorem columnRunHeads_length_le (entries : List (Option α)) (previous : Option α) :
    (columnRunHeads entries previous).length ≤ entries.length := by
  induction entries generalizing previous with
  | nil => simp [columnRunHeads]
  | cons a rest ih =>
      cases a with
      | none => simpa only [columnRunHeads, List.length_cons] using (ih none).trans (Nat.le_succ _)
      | some a =>
          simp only [columnRunHeads]
          split_ifs
          · exact (ih (some a)).trans (Nat.le_succ _)
          · simpa only [List.length_cons] using Nat.succ_le_succ (ih (some a))

theorem expandColumnRuns_recover (entries : List (Option CanonicalColumnLabel))
    (previous : Option CanonicalColumnLabel) :
    expandColumnRuns (columnFlags entries previous) (columnRunHeads entries previous) previous =
      entries := by
  induction entries generalizing previous with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => simpa only [columnFlags, columnRunHeads, expandColumnRuns] using
          congrArg (List.cons none) (ih none)
      | some a =>
          by_cases h : previous = some a
          · subst previous
            simpa [columnFlags, columnRunHeads, expandColumnRuns] using
              congrArg (List.cons (some a)) (ih (some a))
          · simpa [columnFlags, columnRunHeads, h, expandColumnRuns] using
              congrArg (List.cons (some a)) (ih (some a))

theorem expandColumnRuns_take_append (flags padding : List (Bool × Bool))
    (runs : List CanonicalColumnLabel) (previous : Option CanonicalColumnLabel) :
    (expandColumnRuns (flags ++ padding) runs previous).take flags.length =
      expandColumnRuns flags runs previous := by
  induction flags generalizing runs previous with
  | nil => rfl
  | cons flag flags ih =>
      rcases flag with ⟨imperfect, boundary⟩
      cases imperfect <;> cases boundary <;> simp [expandColumnRuns, ih]

theorem expandColumnRuns_recover_append (entries : List (Option CanonicalColumnLabel))
    (previous : Option CanonicalColumnLabel) (tail : List CanonicalColumnLabel) :
    expandColumnRuns (columnFlags entries previous) (columnRunHeads entries previous ++ tail)
      previous = entries := by
  induction entries generalizing previous with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => simpa [columnFlags, columnRunHeads, expandColumnRuns] using
          congrArg (List.cons none) (ih none)
      | some a =>
          by_cases h : previous = some a
          · subst previous
            simpa [columnFlags, columnRunHeads, expandColumnRuns] using
              congrArg (List.cons (some a)) (ih (some a))
          · simpa [columnFlags, columnRunHeads, h, expandColumnRuns] using
              congrArg (List.cons (some a)) (ih (some a))

def markedColumn (label : α → CanonicalColumnLabel) (entries : List (α × Bool)) :
    List (Option CanonicalColumnLabel) :=
  entries.map (fun a => if a.2 then some (label a.1) else none)

def imperfectColumnReferences (reference : α → ℕ) (entries : List (α × Bool)) : List ℕ :=
  entries.filterMap (fun a => if a.2 then none else some (reference a.1))

def resolveColumnReference (full : List (Option CanonicalColumnLabel)) (j : ℕ) :
    CanonicalColumnLabel := (full[j]?.join).getD (.freshImperfect j)

omit [DecidableEq α] in

theorem attachImperfectLabels_recover (full : List (Option CanonicalColumnLabel))
    (label : α → CanonicalColumnLabel) (reference : α → ℕ) (entries : List (α × Bool))
    (hreference : ∀ a ∈ entries, a.2 = false →
      resolveColumnReference full (reference a.1) = label a.1) :
    attachImperfectLabels full (markedColumn label entries)
        (imperfectColumnReferences reference entries) = entries.map (fun a => label a.1) := by
  induction entries with
  | nil => rfl
  | cons a rest ih =>
      have hr : ∀ b ∈ rest, b.2 = false →
          resolveColumnReference full (reference b.1) = label b.1 :=
        fun b hb => hreference b (List.mem_cons_of_mem _ hb)
      rcases a with ⟨a, perfect⟩
      cases perfect with
      | false =>
          have ha := hreference (a, false) (List.mem_cons_self) rfl
          dsimp only [resolveColumnReference] at ha
          simpa only [markedColumn, imperfectColumnReferences, List.map_cons, List.filterMap_cons,
            Bool.false_eq_true, ↓reduceIte, attachImperfectLabels, List.headD_cons,
            List.tail_cons, ha] using
              congrArg (List.cons (label a)) (ih hr)
      | true =>
          simpa only [markedColumn, imperfectColumnReferences, List.map_cons, List.filterMap_cons,
            ↓reduceIte, attachImperfectLabels] using congrArg (List.cons (label a)) (ih hr)

omit [DecidableEq α] in

theorem attachImperfectLabels_recover_append (full : List (Option CanonicalColumnLabel))
    (label : α → CanonicalColumnLabel) (reference : α → ℕ) (entries : List (α × Bool))
    (padding : List (Option CanonicalColumnLabel)) (referenceTail : List ℕ)
    (hreference : ∀ a ∈ entries, a.2 = false →
      resolveColumnReference full (reference a.1) = label a.1) :
    attachImperfectLabels full (markedColumn label entries ++ padding)
        (imperfectColumnReferences reference entries ++ referenceTail) =
      entries.map (fun a => label a.1) ++ attachImperfectLabels full padding referenceTail := by
  induction entries with
  | nil => rfl
  | cons a rest ih =>
      have hr : ∀ b ∈ rest, b.2 = false →
          resolveColumnReference full (reference b.1) = label b.1 :=
        fun b hb => hreference b (List.mem_cons_of_mem _ hb)
      rcases a with ⟨a, perfect⟩
      cases perfect with
      | false =>
          have ha := hreference (a, false) (List.mem_cons_self) rfl
          dsimp only [resolveColumnReference] at ha
          simpa only [markedColumn, imperfectColumnReferences, List.map_cons, List.filterMap_cons,
            Bool.false_eq_true, ↓reduceIte, List.cons_append, attachImperfectLabels,
            List.headD_cons, List.tail_cons, ha] using congrArg (List.cons (label a)) (ih hr)
      | true =>
          simpa only [markedColumn, imperfectColumnReferences, List.map_cons, List.filterMap_cons,
            ↓reduceIte, List.cons_append, attachImperfectLabels] using
              congrArg (List.cons (label a)) (ih hr)

end TwoPointCorrelations
end MWalksColumnRunEncoding

section MWalksCanonicalColumnNames
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α] {N : ℕ}

def perfectColumnName : ℕ ⊕ ℕ → CanonicalColumnLabel
  | .inl a => .regular a
  | .inr a => .omitted a

lemma perfectColumnName_injective : Function.Injective perfectColumnName := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

lemma perfectColumnName_ne_fresh (a : ℕ ⊕ ℕ) (j : ℕ) :
    perfectColumnName a ≠ .freshImperfect j := by
  cases a <;> simp [perfectColumnName]

def canonicalColumnName (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) (i : Fin N) : CanonicalColumnLabel :=
  let j := columnRepresentative label perfect i
  if j ∈ perfect then perfectColumnName (name j) else .freshImperfect j.val

lemma canonicalColumnName_of_label_eq (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) {i j : Fin N} (h : label i = label j) :
    canonicalColumnName label perfect name i = canonicalColumnName label perfect name j := by
  have hr := (columnRepresentative_eq_iff label perfect i j).mpr h
  simp only [canonicalColumnName, hr]

theorem canonicalColumnName_eq_iff (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ)
    (hname : ∀ i ∈ perfect, ∀ j ∈ perfect, name i = name j ↔ label i = label j)
    (i j : Fin N) :
    canonicalColumnName label perfect name i = canonicalColumnName label perfect name j ↔
      label i = label j := by
  constructor
  · intro heq
    let ri := columnRepresentative label perfect i
    let rj := columnRepresentative label perfect j
    change (if ri ∈ perfect then perfectColumnName (name ri) else .freshImperfect ri.val) =
      (if rj ∈ perfect then perfectColumnName (name rj) else .freshImperfect rj.val) at heq
    have hi := columnRepresentative_label label perfect i
    have hj := columnRepresentative_label label perfect j
    by_cases hri : ri ∈ perfect <;> by_cases hrj : rj ∈ perfect
    · rw [ite_eq_left hri, ite_eq_left hrj] at heq
      exact hi.symm.trans (((hname ri hri rj hrj).mp
        (perfectColumnName_injective heq)).trans hj)
    · rw [ite_eq_left hri, ite_eq_right hrj] at heq
      exact (perfectColumnName_ne_fresh _ _ heq).elim
    · rw [ite_eq_right hri, ite_eq_left hrj] at heq
      exact (perfectColumnName_ne_fresh _ _ heq.symm).elim
    · rw [ite_eq_right hri, ite_eq_right hrj] at heq
      have hr : ri = rj := Fin.ext (CanonicalColumnLabel.freshImperfect.inj heq)
      exact hi.symm.trans ((congrArg label hr).trans hj)
  · exact canonicalColumnName_of_label_eq label perfect name

noncomputable def canonicalPerfectEntries (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) : List (Option CanonicalColumnLabel) :=
  List.ofFn (fun i => if i ∈ perfect then some (canonicalColumnName label perfect name i) else none)

theorem canonical_reference_resolves (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) (i : Fin N) :
    resolveColumnReference (canonicalPerfectEntries label perfect name)
      (columnRepresentative label perfect i).val = canonicalColumnName label perfect name i := by
  let j := columnRepresentative label perfect i
  have hj : j.val < N := j.isLt
  have heq : canonicalColumnName label perfect name j = canonicalColumnName label perfect name i :=
    canonicalColumnName_of_label_eq label perfect name (columnRepresentative_label label perfect i)
  have hget : (canonicalPerfectEntries label perfect name)[j.val]? =
      some (if j ∈ perfect then some (canonicalColumnName label perfect name j) else none) := by
    simp only [canonicalPerfectEntries, List.getElem?_ofFn, dite_eq_left hj, Fin.eta]
  change ((canonicalPerfectEntries label perfect name)[j.val]?.join).getD
    (.freshImperfect j.val) = _
  rw [hget]
  by_cases hp : j ∈ perfect
  · rw [ite_eq_left hp]
    exact heq
  · rw [ite_eq_right hp]
    change .freshImperfect j.val = canonicalColumnName label perfect name i
    symm
    exact ite_eq_right hp

def columnPositionEntries (perfect : Finset (Fin N)) : List (Fin N × Bool) :=
  List.ofFn (fun i => (i, decide (i ∈ perfect)))

theorem marked_position_entries (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) :
    markedColumn (canonicalColumnName label perfect name) (columnPositionEntries perfect) =
      canonicalPerfectEntries label perfect name := by
  simp [markedColumn, columnPositionEntries, canonicalPerfectEntries, List.map_ofFn,
    Function.comp_def]

theorem canonical_imperfect_reconstruction (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) :
    attachImperfectLabels (canonicalPerfectEntries label perfect name)
        (canonicalPerfectEntries label perfect name)
        (imperfectColumnReferences (fun i => (columnRepresentative label perfect i).val)
          (columnPositionEntries perfect)) =
      List.ofFn (canonicalColumnName label perfect name) := by
  have h := attachImperfectLabels_recover (canonicalPerfectEntries label perfect name)
    (canonicalColumnName label perfect name)
    (fun i => (columnRepresentative label perfect i).val) (columnPositionEntries perfect)
    (fun a _ _ => canonical_reference_resolves label perfect name a.1)
  rw [marked_position_entries] at h
  simpa only [columnPositionEntries, List.map_ofFn, Function.comp_def] using h

end TwoPointCorrelations
end MWalksCanonicalColumnNames

section MBoundsRegularColumnNames
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α] {n : ℕ}

def forestPerfectName (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n) : ℕ ⊕ ℕ :=
  if hi : label i ∈ regular then .inl (number ⟨label i, hi⟩)
  else .inr (columnRepresentative label perfect i).val

theorem forestPerfectName_of_label_eq (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i j : Fin n) (h : label i = label j) :
    forestPerfectName label perfect regular number i = forestPerfectName label perfect regular number j := by
  by_cases hi : label i ∈ regular <;> by_cases hj : label j ∈ regular
  · have he : (⟨label i, hi⟩ : regular) = ⟨label j, hj⟩ := Subtype.ext h
    simp only [forestPerfectName, dite_eq_left hi, dite_eq_left hj, he]
  · exact (hj (h ▸ hi)).elim
  · exact (hi (h.symm ▸ hj)).elim
  · simp only [forestPerfectName, dite_eq_right hi, dite_eq_right hj,
      (columnRepresentative_eq_iff label perfect i j).mpr h]

theorem forestPerfectName_eq_iff (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i : Fin n) (hi : i ∈ perfect) (j : Fin n) (hj : j ∈ perfect) :
    forestPerfectName label perfect regular number i = forestPerfectName label perfect regular number j ↔
      label i = label j := by
  constructor
  · intro heq
    by_cases hir : label i ∈ regular <;> by_cases hjr : label j ∈ regular
    · simp only [forestPerfectName, dite_eq_left hir, dite_eq_left hjr, Sum.inl.injEq] at heq
      exact hinj i hi j hj hir hjr heq
    · simp only [forestPerfectName, dite_eq_left hir, dite_eq_right hjr, Sum.inl_ne_inr] at heq
    · simp only [forestPerfectName, dite_eq_right hir, dite_eq_left hjr, Sum.inr_ne_inl] at heq
    · simp only [forestPerfectName, dite_eq_right hir, dite_eq_right hjr, Sum.inr.injEq] at heq
      exact (columnRepresentative_eq_iff label perfect i j).mp (Fin.ext heq)
  · exact forestPerfectName_of_label_eq label perfect regular number i j

theorem canonical_forest_name_eq_iff (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i j : Fin n) :
    canonicalColumnName label perfect (forestPerfectName label perfect regular number) i =
      canonicalColumnName label perfect (forestPerfectName label perfect regular number) j ↔ label i = label j := by
  apply canonicalColumnName_eq_iff
  exact forestPerfectName_eq_iff label perfect regular number hinj

end TwoPointCorrelations
end MBoundsRegularColumnNames

section MBoundsObservedColumnNames
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α] {n : ℕ}

noncomputable def observedColumnName (label : Fin n → α) (perfect : Finset (Fin n))
    (name : Fin n → ℕ ⊕ ℕ) (a : α) : CanonicalColumnLabel := by
  classical
  exact if h : ∃ i, label i = a then canonicalColumnName label perfect name h.choose
    else .freshImperfect 0

theorem observedColumnName_at (label : Fin n → α) (perfect : Finset (Fin n))
    (name : Fin n → ℕ ⊕ ℕ) (i : Fin n) :
    observedColumnName label perfect name (label i) = canonicalColumnName label perfect name i := by
  classical
  have h : ∃ j, label j = label i := ⟨i, rfl⟩
  simp only [observedColumnName, dite_eq_left h]
  exact canonicalColumnName_of_label_eq label perfect name h.choose_spec

theorem canonical_forest_name_at_perfect (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n) (hi : i ∈ perfect) :
    canonicalColumnName label perfect (forestPerfectName label perfect regular number) i =
      perfectColumnName (forestPerfectName label perfect regular number i) := by
  have hp := columnRepresentative_perfect label perfect i ⟨i, hi, rfl⟩
  rw [canonicalColumnName, ite_eq_left hp]
  exact congrArg perfectColumnName (forestPerfectName_of_label_eq label perfect regular number
    _ i (columnRepresentative_label label perfect i))

theorem observed_forest_name_regular (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n)
    (hi : i ∈ perfect) (hr : label i ∈ regular) :
    observedColumnName label perfect (forestPerfectName label perfect regular number) (label i) =
      .regular (number ⟨label i, hr⟩) := by
  rw [observedColumnName_at, canonical_forest_name_at_perfect label perfect regular number i hi]
  simp only [forestPerfectName, dite_eq_left hr, perfectColumnName]

theorem observed_forest_name_omitted (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n)
    (hi : i ∈ perfect) (hr : label i ∉ regular) :
    observedColumnName label perfect (forestPerfectName label perfect regular number) (label i) =
      .omitted (columnRepresentative label perfect i).val := by
  rw [observedColumnName_at, canonical_forest_name_at_perfect label perfect regular number i hi]
  simp only [forestPerfectName, dite_eq_right hr, perfectColumnName]

theorem observed_forest_name_eq_iff (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i j : Fin n) :
    observedColumnName label perfect (forestPerfectName label perfect regular number) (label i) =
      observedColumnName label perfect (forestPerfectName label perfect regular number) (label j) ↔
        label i = label j := by
  rw [observedColumnName_at, observedColumnName_at]
  exact canonical_forest_name_eq_iff label perfect regular number hinj i j

end TwoPointCorrelations
end MBoundsObservedColumnNames

section MWalksColumnBoundaryEncoding
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

def columnFlagsWithCuts : List (Option α × Bool) → Option α → List (Bool × Bool)
  | [], _ => []
  | (none, _) :: rest, _ => (true, false) :: columnFlagsWithCuts rest none
  | (some a, cut) :: rest, previous =>
      (false, cut || decide (previous ≠ some a)) :: columnFlagsWithCuts rest (some a)

def columnRunHeadsWithCuts : List (Option α × Bool) → Option α → List α
  | [], _ => []
  | (none, _) :: rest, _ => columnRunHeadsWithCuts rest none
  | (some a, cut) :: rest, previous =>
      if cut = false ∧ previous = some a then columnRunHeadsWithCuts rest (some a)
      else a :: columnRunHeadsWithCuts rest (some a)

@[simp] theorem columnFlagsWithCuts_length (entries : List (Option α × Bool)) (previous : Option α) :
    (columnFlagsWithCuts entries previous).length = entries.length := by
  induction entries generalizing previous with
  | nil => rfl
  | cons entry rest ih => rcases entry with ⟨a, cut⟩; cases a <;> simp [columnFlagsWithCuts, ih]

theorem expandColumnRuns_cuts_recover (entries : List (Option CanonicalColumnLabel × Bool))
    (previous : Option CanonicalColumnLabel) (tail : List CanonicalColumnLabel) :
    expandColumnRuns (columnFlagsWithCuts entries previous)
      (columnRunHeadsWithCuts entries previous ++ tail) previous = entries.map Prod.fst := by
  induction entries generalizing previous with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, cut⟩
      cases a with
      | none => simpa [columnFlagsWithCuts, columnRunHeadsWithCuts, expandColumnRuns] using
          congrArg (List.cons none) (ih none)
      | some a =>
          cases cut with
          | true =>
              simpa [columnFlagsWithCuts, columnRunHeadsWithCuts, expandColumnRuns] using
                congrArg (List.cons (some a)) (ih (some a))
          | false =>
              by_cases h : previous = some a
              · subst previous
                simpa [columnFlagsWithCuts, columnRunHeadsWithCuts, expandColumnRuns] using
                  congrArg (List.cons (some a)) (ih (some a))
              · simpa [columnFlagsWithCuts, columnRunHeadsWithCuts, h, expandColumnRuns] using
                  congrArg (List.cons (some a)) (ih (some a))

end TwoPointCorrelations
end MWalksColumnBoundaryEncoding

section MWalksColumnEncodingRealization
namespace TwoPointCorrelations

private def columnPieceMask (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel)) :
    List Bool := pieces.map (Sum.elim (fun _ => true) (fun _ => false))

private def columnPieceRegular (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel)) :
    List (List CanonicalColumnLabel) :=
  pieces.filterMap (Sum.elim some (fun _ => none))

private def columnPieceOmitted (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel)) :
    List CanonicalColumnLabel :=
  pieces.filterMap (Sum.elim (fun _ => none) some)

private def columnPieceFlatten (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel)) :
    List CanonicalColumnLabel :=
  pieces.flatMap (Sum.elim id List.singleton)

theorem resolveColumnReference_append (full padding : List (Option CanonicalColumnLabel))
    (j : ℕ) (hj : j < full.length) :
    resolveColumnReference (full ++ padding) j = resolveColumnReference full j := by
  simp only [resolveColumnReference, List.getElem?_append_left hj]

theorem column_encoding_realization {α : Type*} {N segments omitted imperfect : ℕ} (hN : 0 < N)
    (name : α → CanonicalColumnLabel)
    (pathCode : ForestPathData.Code N segments)
    (entries : List (α × Bool)) (hentries : entries.length ≤ N)
    (cuts : List (Option CanonicalColumnLabel × Bool))
    (hcuts : cuts.map Prod.fst = markedColumn name entries)
    (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel))
    (hpieces : pieces.length ≤ N)
    (regularTail : List (List CanonicalColumnLabel))
    (hregular : List.ofFn (fun i => (evenEntries (decodeForestPaths pathCode i)).map CanonicalColumnLabel.regular) =
      columnPieceRegular pieces ++ regularTail)
    (omittedNames : List (Fin N)) (homittedSize : omittedNames.length ≤ omitted)
    (homitted : columnPieceOmitted pieces =
      omittedNames.map (fun j => CanonicalColumnLabel.omitted j.val))
    (hheads : columnPieceFlatten pieces = columnRunHeadsWithCuts cuts none)
    (reference : α → Fin N)
    (hreferenceSize :
      (entries.filterMap (fun a => if a.2 then none else some (reference a.1))).length ≤ imperfect)
    (hreferenceBound : ∀ a ∈ entries, a.2 = false → (reference a.1).val < entries.length)
    (hreference : ∀ a ∈ entries, a.2 = false →
      resolveColumnReference (markedColumn name entries) (reference a.1).val = name a.1) :
    ∃ code : ColumnDecoderCode N segments omitted imperfect,
      (decodeColumnLabels code).take entries.length = entries.map (fun a => name a.1) := by
  let zero : Fin N := ⟨0, hN⟩
  let marked := markedColumn name entries
  let flags := columnFlagsWithCuts cuts none
  have hflags : flags.length ≤ N := by
    have hc := congrArg List.length hcuts
    simp only [List.length_map, markedColumn] at hc
    simpa only [flags, columnFlagsWithCuts_length] using hc.le.trans hentries
  have hmask : (columnPieceMask pieces).length ≤ N := by
    simpa only [columnPieceMask, List.length_map] using hpieces
  let refs := entries.filterMap (fun a => if a.2 then none else some (reference a.1))
  let code : ColumnDecoderCode N segments omitted imperfect :=
    (pathCode, paddedListCode (columnPieceMask pieces) hmask false,
      paddedListCode flags hflags (false, false),
      paddedListCode omittedNames homittedSize zero,
      paddedListCode refs hreferenceSize zero)
  let omittedTail := (List.replicate (omitted - omittedNames.length) zero).map
    (fun j => CanonicalColumnLabel.omitted j.val)
  let maskPadding := List.replicate (N - (columnPieceMask pieces).length) false
  let extraRuns := mergeColumnRuns maskPadding regularTail omittedTail
  have hpaths : List.ofFn (fun i => (evenEntries (decodeForestPaths code.1 i)).map
      CanonicalColumnLabel.regular) = columnPieceRegular pieces ++ regularTail := by
    change List.ofFn (fun i => (evenEntries (decodeForestPaths pathCode i)).map
      CanonicalColumnLabel.regular) = _
    exact hregular
  have homit : List.ofFn (fun i => CanonicalColumnLabel.omitted (code.2.2.2.1 i).val) =
      columnPieceOmitted pieces ++ omittedTail := by
    change List.ofFn (fun i => CanonicalColumnLabel.omitted
      (paddedListCode omittedNames homittedSize zero i).val) = _
    rw [List.ofFn_comp' (paddedListCode omittedNames homittedSize zero)
      (fun j : Fin N => CanonicalColumnLabel.omitted j.val),
      paddedListCode_ofFn, List.map_append, ← homitted]
  have hruns : mergeColumnRuns (List.ofFn code.2.1)
      (List.ofFn (fun i => (evenEntries (decodeForestPaths code.1 i)).map CanonicalColumnLabel.regular))
      (List.ofFn (fun i => CanonicalColumnLabel.omitted (code.2.2.2.1 i).val)) =
        columnRunHeadsWithCuts cuts none ++ extraRuns := by
    rw [hpaths, homit]
    change mergeColumnRuns (List.ofFn (paddedListCode (columnPieceMask pieces) hmask false)) _ _ = _
    rw [paddedListCode_ofFn]
    have hm := mergeColumnRuns_append pieces maskPadding regularTail omittedTail
    have hm' : mergeColumnRuns (columnPieceMask pieces ++ maskPadding)
        (columnPieceRegular pieces ++ regularTail) (columnPieceOmitted pieces ++ omittedTail) =
        columnPieceFlatten pieces ++ extraRuns := by
      simpa only [columnPieceMask, columnPieceRegular, columnPieceOmitted,
        columnPieceFlatten, extraRuns] using hm
    rw [hheads] at hm'
    exact hm'
  let full := expandColumnRuns (List.ofFn code.2.2.1) (columnRunHeadsWithCuts cuts none ++ extraRuns) none
  have hfullPrefix : full.take entries.length = marked := by
    have ht := expandColumnRuns_take_append flags (List.replicate (N - flags.length) (false, false))
      (columnRunHeadsWithCuts cuts none ++ extraRuns) none
    rw [expandColumnRuns_cuts_recover] at ht
    rw [hcuts] at ht
    change (expandColumnRuns (List.ofFn (paddedListCode flags hflags (false, false)))
      (columnRunHeadsWithCuts cuts none ++ extraRuns) none).take entries.length = marked
    rw [paddedListCode_ofFn]
    have hc : cuts.length = entries.length := by
      have hh := congrArg List.length hcuts
      simpa only [List.length_map, markedColumn] using hh
    simpa only [flags, columnFlagsWithCuts_length, hc, marked] using ht
  have hfull : full = marked ++ full.drop entries.length := by
    rw [← hfullPrefix]
    exact (List.take_append_drop _ _).symm
  have hlookup : ∀ a ∈ entries, a.2 = false →
      resolveColumnReference full (reference a.1).val = name a.1 := by
    intro a ha hp
    rw [hfull, resolveColumnReference_append]
    · exact hreference a ha hp
    · simpa only [marked, markedColumn, List.length_map] using hreferenceBound a ha hp
  have hrefs : List.ofFn (fun i => (code.2.2.2.2 i).val) =
      imperfectColumnReferences (fun a => (reference a).val) entries ++
        (List.replicate (imperfect - refs.length) zero).map Fin.val := by
    change List.ofFn (fun i => (paddedListCode refs hreferenceSize zero i).val) = _
    rw [List.ofFn_comp', paddedListCode_ofFn, List.map_append]
    congr 1
    simp only [refs, imperfectColumnReferences, List.map_filterMap]
    apply List.filterMap_congr
    intro a _
    cases a.2 <;> rfl
  have hatt := attachImperfectLabels_recover_append full name (fun a => (reference a).val)
    entries (full.drop entries.length)
    ((List.replicate (imperfect - refs.length) zero).map Fin.val) hlookup
  refine ⟨code, ?_⟩
  have hdecode : decodeColumnLabels code =
      entries.map (fun a => name a.1) ++ attachImperfectLabels full (full.drop entries.length)
        ((List.replicate (imperfect - refs.length) zero).map Fin.val) := by
    dsimp only [decodeColumnLabels]
    rw [hruns]
    change attachImperfectLabels full full (List.ofFn (fun i => (code.2.2.2.2 i).val)) = _
    rw [hrefs]
    calc
      _ = attachImperfectLabels full (marked ++ full.drop entries.length)
          (imperfectColumnReferences (fun a => (reference a).val) entries ++
            (List.replicate (imperfect - refs.length) zero).map Fin.val) :=
        congrArg (fun l => attachImperfectLabels full l _) hfull
      _ = _ := hatt
  rw [hdecode]
  simpa only [List.length_map] using
    (List.take_left (l₁ := entries.map (fun a => name a.1))
      (l₂ := attachImperfectLabels full (full.drop entries.length)
        ((List.replicate (imperfect - refs.length) zero).map Fin.val)))

end TwoPointCorrelations
end MWalksColumnEncodingRealization

end DyadicChowlaOai007
