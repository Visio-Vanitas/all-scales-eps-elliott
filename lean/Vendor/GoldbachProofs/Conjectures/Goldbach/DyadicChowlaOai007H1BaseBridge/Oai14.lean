import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai13
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai14: 16 source units.
-/

namespace DyadicChowlaOai007

section MWalksCanonicalColumnEncoding
namespace TwoPointCorrelations

private theorem reference_filterMap_length {α β : Type*} (reference : α → β)
    (entries : List (α × Bool)) :
    (entries.filterMap (fun a => if a.2 then none else some (reference a.1))).length =
      (entries.filter (fun a => !a.2)).length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, flag⟩
      cases flag <;> simp [ih]

theorem canonical_column_encoding {α : Type*} [DecidableEq α]
    {n N segments omitted imperfect : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n)) (name : Fin n → ℕ ⊕ ℕ)
    (pathCode : ForestPathData.Code N segments)
    (cuts : List (Option CanonicalColumnLabel × Bool))
    (hcuts : cuts.map Prod.fst = canonicalPerfectEntries label perfect name)
    (pieces : List (List CanonicalColumnLabel ⊕ CanonicalColumnLabel))
    (hpieces : pieces.length ≤ N)
    (regularTail : List (List CanonicalColumnLabel))
    (hregular : List.ofFn (fun i => (evenEntries (decodeForestPaths pathCode i)).map
      CanonicalColumnLabel.regular) =
        pieces.filterMap (Sum.elim some (fun _ => none)) ++ regularTail)
    (omittedNames : List (Fin N)) (homittedSize : omittedNames.length ≤ omitted)
    (homitted : pieces.filterMap (Sum.elim (fun _ => none) some) =
      omittedNames.map (fun j => CanonicalColumnLabel.omitted j.val))
    (hheads : pieces.flatMap (Sum.elim id List.singleton) = columnRunHeadsWithCuts cuts none)
    (hI : ((columnPositionEntries perfect).filter (fun a => !a.2)).length ≤ imperfect) :
    ∃ code : ColumnDecoderCode N segments omitted imperfect,
      (decodeColumnLabels code).take n = List.ofFn (canonicalColumnName label perfect name) := by
  let reference : Fin n → Fin N := fun i => Fin.castLE hn (columnRepresentative label perfect i)
  have h := column_encoding_realization (imperfect := imperfect) hN (canonicalColumnName label perfect name) pathCode
    (columnPositionEntries perfect) (by simpa [columnPositionEntries] using hn)
    cuts (hcuts.trans (marked_position_entries label perfect name).symm)
    pieces hpieces regularTail hregular omittedNames homittedSize homitted hheads reference
    (by rw [reference_filterMap_length]; exact hI)
    (by intro a _ _; simpa only [reference, columnPositionEntries, List.length_ofFn, Fin.val_castLE] using
      (columnRepresentative label perfect a.1).isLt)
    (by intro a _ _; rw [marked_position_entries]; exact canonical_reference_resolves label perfect name a.1)
  simpa only [columnPositionEntries, List.length_ofFn, List.map_ofFn, Function.comp_def] using h

end TwoPointCorrelations
end MWalksCanonicalColumnEncoding

section MWalksForestPathRealization
namespace TwoPointCorrelations

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
  {N segments : ℕ}

omit [Fintype V] in
lemma list_idxOf_map_injective {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (l : List V) (v : V) :
    (l.map f).idxOf (f v) = l.idxOf v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hav : a = v
      · simp [hav]
      · have hfv : f a ≠ f v := fun h => hav (hf h)
        simp only [List.map_cons, List.idxOf_cons_ne _ hfv, List.idxOf_cons_ne _ hav, ih]

noncomputable def forestPathDataOfRepresentation
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hN : Fintype.card V ≤ N)
    (t : BinaryTree V) (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (ha : ∀ a b, forestAdjacent t a b ↔ G.Adj a b) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) : ForestPathData N segments := by
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  have hH : H.IsAcyclic := hG.of_comap e.symm.toEmbedding
  let f : G →g H := ⟨e, by
    intro a b hab
    change G.Adj (e.symm (e a)) (e.symm (e b))
    simpa only [Equiv.symm_apply_apply] using hab⟩
  refine {
    vertices := Fintype.card V
    vertex_bound := hN
    graph := H
    acyclic := hH
    tree := t.map e
    nodup := by rw [forestNodes_map]; exact ht.map e.injective
    cover := ?_
    adjacent := ?_
    color := color ∘ e.symm
    start := e ∘ start
    finish := e ∘ finish
    walk := fun i => (p i).map f
    reduced := ?_ }
  · intro v
    rw [forestNodes_map]
    exact List.mem_map.mpr ⟨e.symm v, hc _, e.apply_symm_apply v⟩
  · intro a b
    have h := forestAdjacent_map e e.injective t (e.symm a) (e.symm b)
    change _ ↔ G.Adj (e.symm a) (e.symm b)
    simpa only [Equiv.apply_symm_apply] using h.trans (ha _ _)
  · intro i
    apply (hH.isPath_iff_isChain _).mp
    exact ((hG.isPath_iff_isChain _).mpr (hp i)).map e.injective

theorem forestPathDataOfRepresentation_pattern
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hN : Fintype.card V ≤ N)
    (t : BinaryTree V) (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (ha : ∀ a b, forestAdjacent t a b ↔ G.Adj a b) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) :
    (forestPathDataOfRepresentation G hG hN t ht hc ha color start finish p hp).pattern =
      fun i => (p i).support.map (fun v => (forestNodes t).idxOf v) := by
  funext i
  simp only [ForestPathData.pattern, forestPathDataOfRepresentation, Walk.support_map,
    forestNodes_map, List.map_map]
  apply List.map_congr_left
  intro v _
  exact list_idxOf_map_injective (Fintype.equivFin V) (Fintype.equivFin V).injective _ v

theorem forest_paths_realizable (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hN : Fintype.card V ≤ N) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) :
    ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      (fun i => (p i).support.map (fun v => (forestNodes t).idxOf v)) ∈
        Set.range (@ForestPathData.pattern N segments) := by
  obtain ⟨t, ht, hc, ha⟩ := exists_forest_representation G hG
  refine ⟨t, ht, hc, ?_⟩
  exact ⟨forestPathDataOfRepresentation G hG hN t ht hc ha color start finish p hp,
    forestPathDataOfRepresentation_pattern G hG hN t ht hc ha color start finish p hp⟩

end TwoPointCorrelations
end MWalksForestPathRealization

section MBoundsFiniteWalkFamily
namespace TwoPointCorrelations

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {segments N : ℕ}
  (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))

def walkFamilySupport : Finset V :=
  univ.biUnion (fun i => (p i).support.toFinset)

lemma mem_walkFamilySupport (i : Fin segments) (v : V) (hv : v ∈ (p i).support) :
    v ∈ walkFamilySupport start finish p :=
  mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hv⟩

theorem walkFamilySupport_card_le :
    (walkFamilySupport start finish p).card ≤ ∑ i, (p i).support.length := by
  apply (card_biUnion_le).trans
  exact sum_le_sum (fun i _ => List.toFinset_card_le (p i).support)

abbrev walkFamilyGraph := G.induce (walkFamilySupport start finish p : Set V)

def walkFamilyStart (i : Fin segments) : (walkFamilySupport start finish p) :=
  ⟨start i, mem_walkFamilySupport start finish p i _ (p i).start_mem_support⟩

def walkFamilyFinish (i : Fin segments) : (walkFamilySupport start finish p) :=
  ⟨finish i, mem_walkFamilySupport start finish p i _ (p i).end_mem_support⟩

def restrictedFamilyWalk (i : Fin segments) :
    (walkFamilyGraph start finish p).Walk
      (walkFamilyStart start finish p i) (walkFamilyFinish start finish p i) :=
  (p i).induce _ (mem_walkFamilySupport start finish p i)

theorem restrictedFamilyWalk_reduced (hG : G.IsAcyclic)
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) (i : Fin segments) :
    List.IsChain (· ≠ ·) (restrictedFamilyWalk start finish p i).edges := by
  have hH := hG.induce (walkFamilySupport start finish p : Set V)
  apply (hH.isPath_iff_isChain _).mp
  apply (Walk.isPath_map_iff_of_injective (f := (Embedding.induce _).toHom)
    (show Function.Injective (Subtype.val : (walkFamilySupport start finish p) → V)
      from Subtype.val_injective)).mp
  have hm : (restrictedFamilyWalk start finish p i).map (Embedding.induce _).toHom = p i :=
    Walk.map_induce (p i) (mem_walkFamilySupport start finish p i)
  rw [hm]
  exact (hG.isPath_iff_isChain _).mpr (hp i)

theorem finite_walk_family_realizable (hG : G.IsAcyclic)
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges)
    (hsize : (∑ i, (p i).support.length) ≤ N) (color : V → Bool) :
    ∃ t : BinaryTree (walkFamilySupport start finish p),
      (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      (fun i => (restrictedFamilyWalk start finish p i).support.map
        (fun v => @List.idxOf _ instBEqOfDecidableEq v (forestNodes t))) ∈
          Set.range (@ForestPathData.pattern N segments) := by
  have hcard : Fintype.card (walkFamilySupport start finish p) ≤ N := by
    rw [Fintype.card_coe]
    exact (walkFamilySupport_card_le start finish p).trans hsize
  exact forest_paths_realizable (walkFamilyGraph start finish p) (hG.induce _) hcard
    (fun v => color v) (walkFamilyStart start finish p) (walkFamilyFinish start finish p)
    (restrictedFamilyWalk start finish p) (restrictedFamilyWalk_reduced start finish p hG hp)

end TwoPointCorrelations
end MBoundsFiniteWalkFamily

section MBoundsFiniteWalkNumbering
namespace TwoPointCorrelations

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {segments N : ℕ}

theorem finite_walk_family_numbering
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hG : G.IsAcyclic) (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges)
    (hsize : (∑ i, (p i).support.length) ≤ N) (color : V → Bool) :
    ∃ (number : V → ℕ) (code : ForestPathData.Code N segments),
      Set.InjOn number (walkFamilySupport start finish p : Set V) ∧
      (∀ v ∈ walkFamilySupport start finish p, number v < N) ∧
      ∀ i, decodeForestPaths code i = (p i).support.map number := by
  classical
  obtain ⟨t, ht, hcover, d, hd⟩ := finite_walk_family_realizable start finish p hG hp hsize color
  let index : (walkFamilySupport start finish p) → ℕ :=
    fun v => @List.idxOf _ instBEqOfDecidableEq v (forestNodes t)
  let number : V → ℕ := fun v =>
    if hv : v ∈ walkFamilySupport start finish p then index ⟨v, hv⟩ else 0
  have hnumber (v : walkFamilySupport start finish p) : number v.val = index v := by
    simp only [number, dite_eq_left v.property]
  have hindex : Function.Injective index := preorder_index_injective t hcover
  have hnodes : (forestNodes t).length ≤ N := by
    rw [forestNodes_length, forest_representation_numNodes t ht hcover, Fintype.card_coe]
    exact (walkFamilySupport_card_le start finish p).trans hsize
  refine ⟨number, d.code, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have heq : index ⟨a, ha⟩ = index ⟨b, hb⟩ := by
      simpa only [← hnumber] using hab
    exact congrArg Subtype.val (hindex heq)
  · intro v hv
    let : BEq (walkFamilySupport start finish p) := instBEqOfDecidableEq
    rw [show number v = index ⟨v, hv⟩ from hnumber ⟨v, hv⟩]
    exact (List.idxOf_lt_length_iff.mpr (hcover ⟨v, hv⟩)).trans_le hnodes
  · intro i
    rw [decodeForestPaths_code]
    have hi := congrFun hd i
    change d.pattern i = (restrictedFamilyWalk start finish p i).support.map index at hi
    rw [hi]
    have hm : (restrictedFamilyWalk start finish p i).map (Embedding.induce _).toHom = p i :=
      Walk.map_induce (p i) (mem_walkFamilySupport start finish p i)
    have hs : (p i).support = (restrictedFamilyWalk start finish p i).support.map
        (fun v => v.val) := by
      exact (congrArg (fun q : G.Walk (start i) (finish i) => q.support) hm).symm.trans
        (Walk.support_map _ _)
    rw [hs, List.map_map]
    apply List.map_congr_left
    intro v _
    exact (hnumber v).symm

end TwoPointCorrelations
end MBoundsFiniteWalkNumbering

section MWalksIncidenceForest
namespace TwoPointCorrelations

open SimpleGraph

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_coordinate_functionals [DecidableEq ι] (d : ι → V) (hd : LinearIndependent K d) :
    ∃ φ : ι → V →ₗ[K] K, ∀ i j, φ i (d j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K d).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hd)
  refine ⟨fun i => (Finsupp.lapply i).comp g, ?_⟩
  intro i j
  have hj := LinearMap.congr_fun hg (Finsupp.single j 1)
  have hdj : g (d j) = Finsupp.single j 1 := by
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using hj
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, hdj, Finsupp.single_apply]
  simp only [eq_comm]

def affineIncidenceGraph (anchor d : ι → V) : SimpleGraph (ι ⊕ V) where
  Adj
    | .inl i, .inr x => ∃ t : K, x = anchor i + t • d i
    | .inr x, .inl i => ∃ t : K, x = anchor i + t • d i
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

private theorem coordinate_injective_on_line (anchor d : ι → V)
    (φ : V →ₗ[K] K) (i : ι) (hφ : φ (d i) = 1)
    {x y : V} (hx : ∃ t : K, x = anchor i + t • d i)
    (hy : ∃ t : K, y = anchor i + t • d i) (hxy : φ x = φ y) : x = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  have hst : s = t := by
    simpa only [map_add, map_smul, hφ, smul_eq_mul, mul_one, add_right_inj] using hxy
  rw [hst]

private def edgeSide (anchor : ι → V) (φ : V →ₗ[K] K) (i : ι) (x : V) :
    (ι ⊕ V) → Prop
  | .inl j => j ≠ i ∧ φ (anchor j) = φ x
  | .inr y => φ y = φ x

private theorem edgeSide_incidence [DecidableEq ι] (anchor d : ι → V) (φ : V →ₗ[K] K)
    (i : ι) (hφ : ∀ j, φ (d j) = if i = j then 1 else 0)
    (x : V) (hx : ∃ t : K, x = anchor i + t • d i)
    (j : ι) (y : V) (hy : ∃ t : K, y = anchor j + t • d j)
    (hne : ¬ (j = i ∧ y = x)) :
    edgeSide anchor φ i x (.inl j) ↔ edgeSide anchor φ i x (.inr y) := by
  classical
  by_cases hji : j = i
  · subst j
    have hneq : φ y ≠ φ x := by
      intro heq
      exact hne ⟨rfl, coordinate_injective_on_line anchor d φ i (by simpa using hφ i)
        hy hx heq⟩
    simp [edgeSide, hneq]
  · obtain ⟨t, rfl⟩ := hy
    have hdir : φ (d j) = 0 := by simp [hφ, Ne.symm hji]
    simp [edgeSide, hji, map_add, map_smul, hdir]

theorem affineIncidenceGraph_edge_isBridge (anchor d : ι → V)
    (hd : LinearIndependent K d) (i : ι) (x : V)
    (hx : ∃ t : K, x = anchor i + t • d i) :
    (affineIncidenceGraph (K := K) anchor d).IsBridge s(Sum.inl i, Sum.inr x) := by
  classical
  obtain ⟨φ, hφ⟩ := independent_coordinate_functionals d hd
  let G := affineIncidenceGraph (K := K) anchor d
  let H := G.deleteEdges {s(Sum.inl i, Sum.inr x)}
  let side := edgeSide anchor (φ i) i x
  have hinv : ∀ {u v}, H.Adj u v → (side u ↔ side v) := by
    intro u v huv
    obtain ⟨huv, hdel⟩ := deleteEdges_adj.mp huv
    have hne : s(u, v) ≠ s(Sum.inl i, Sum.inr x) := by
      simpa only [Set.mem_singleton_iff] using hdel
    cases u with
    | inl j =>
      cases v with
      | inl k => exact huv.elim
      | inr y =>
        apply edgeSide_incidence anchor d (φ i) i (hφ i) x hx j y huv
        rintro ⟨rfl, rfl⟩
        exact hne rfl
    | inr y =>
      cases v with
      | inl j =>
        apply Iff.symm
        apply edgeSide_incidence anchor d (φ i) i (hφ i) x hx j y huv
        rintro ⟨rfl, rfl⟩
        exact hne (by simp only [Sym2.eq_swap])
      | inr z => exact huv.elim
  have hwalk : ∀ {u v} (w : H.Walk u v), side u ↔ side v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons h w ih => exact (hinv h).trans ih
  apply isBridge_iff.mpr
  rintro ⟨w⟩
  have hf := (hwalk w).mpr (show side (Sum.inr x) by rfl)
  exact hf.1 rfl

theorem affineIncidenceGraph_isAcyclic (anchor d : ι → V)
    (hd : LinearIndependent K d) : (affineIncidenceGraph (K := K) anchor d).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl j => exact huv.elim
    | inr x => exact affineIncidenceGraph_edge_isBridge anchor d hd i x huv
  | inr x =>
    cases v with
    | inl i =>
      simpa only [Sym2.eq_swap] using affineIncidenceGraph_edge_isBridge anchor d hd i x huv
    | inr y => exact huv.elim

theorem incidence_walk_unique (anchor d : ι → V) (hd : LinearIndependent K d)
    {u v : ι ⊕ V} (p q : (affineIncidenceGraph (K := K) anchor d).Walk u v)
    (hp : List.IsChain (· ≠ ·) p.edges) (hq : List.IsChain (· ≠ ·) q.edges) : p = q := by
  have hG := affineIncidenceGraph_isAcyclic anchor d hd
  have hp' := (hG.isPath_iff_isChain p).mpr hp
  have hq' := (hG.isPath_iff_isChain q).mpr hq
  exact Subtype.mk.inj (hG.subsingleton_path u v |>.elim ⟨p, hp'⟩ ⟨q, hq'⟩)

end TwoPointCorrelations
end MWalksIncidenceForest

section MBoundsRegularQuotient
namespace TwoPointCorrelations

open Finset Submodule

variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι]

def EqualLabelPairs (label : ι → α) :=
  {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}

instance equalLabelPairsFintype (label : ι → α) : Fintype (EqualLabelPairs label) :=
  inferInstanceAs (Fintype {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})

instance equalLabelPairsDecidableEq (label : ι → α) : DecidableEq (EqualLabelPairs label) :=
  inferInstanceAs (DecidableEq {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})

noncomputable def labelPairVectors (label : ι → α) (offset : ι → α → K)
    (p : EqualLabelPairs label) : Fin 2 → (α → K) :=
  ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun K α p.val.1]

theorem exists_regular_quotient (label : ι → α) (offset : ι → α → K) (r : ℕ)
    (hno : ∀ S : Finset (EqualLabelPairs label), S.card = r →
      ¬LinearIndependent K (pairFamily (labelPairVectors label offset) S)) :
    ∃ (D : Submodule K (α → K)) (R : Finset α), Rᶜ.card < 2 * r ∧
      LinearIndependent K (fun z : R => D.mkQ (Pi.basisFun K α z)) ∧
      span K (Set.range (fun z : R => D.mkQ (Pi.basisFun K α z))) = ⊤ ∧
      ∀ (z : R) i j, label i = z → label j = z →
        ∃ c : K, D.mkQ (offset i) = D.mkQ (offset j) +
          c • D.mkQ (Pi.basisFun K α z) := by
  classical
  let v := labelPairVectors label offset
  obtain ⟨S, hcard, hind, hdim, hmax⟩ := exists_small_maximal_independent_pairs v r hno
  let D := span K (Set.range (pairFamily v S))
  obtain ⟨R, hRcard, hRind, hRspan⟩ := exists_coordinate_quotient_basis D
  refine ⟨D, R, ?_, hRind, hRspan, ?_⟩
  · rw [hRcard, hdim]
    omega
  · intro z i j hi hj
    let p : EqualLabelPairs label := ⟨(z, i, j), hi, hj⟩
    have hx : D.mkQ (v p 1) ≠ 0 := by
      exact hRind.ne_zero z
    have hpS : p ∉ S := by
      intro hp
      apply hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact subset_span ⟨(⟨p, hp⟩, 1), rfl⟩
    have hpv : v p = ![offset i - offset j, Pi.basisFun K α z] := rfl
    obtain ⟨c, hc⟩ := quotient_line_of_nonextendable_pair (pairFamily v S) hind
      (Pi.basisFun K α z) (offset i - offset j) hx
      (by simpa only [← hpv] using hmax p hpS)
    refine ⟨c, ?_⟩
    rw [map_sub] at hc
    exact sub_eq_iff_eq_add'.mp hc

end TwoPointCorrelations
end MBoundsRegularQuotient

section MBoundsFormalDepartures
namespace TwoPointCorrelations

open Finset

variable {K α V : Type*} [Field K] [Fintype α]
  [AddCommGroup V] [Module K V]

noncomputable def formalDeparture (label : ℕ → α) (coefficient : ℕ → K) (n : ℕ) : α → K :=
  ∑ i ∈ range n, coefficient i • Pi.basisFun K α (label i)

theorem formalDeparture_const_run (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z) :
    formalDeparture label coefficient b = formalDeparture label coefficient a +
      (∑ i ∈ Ico a b, coefficient i) • Pi.basisFun K α z := by
  unfold formalDeparture
  rw [← sum_range_add_sum_Ico _ hab]
  congr 1
  rw [Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [hz i hi]

theorem quotient_departure_const_run (D : Submodule K (α → K))
    (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z) :
    D.mkQ (formalDeparture label coefficient b) =
      D.mkQ (formalDeparture label coefficient a) +
        (∑ i ∈ Ico a b, coefficient i) • D.mkQ (Pi.basisFun K α z) := by
  rw [formalDeparture_const_run label coefficient a b hab z hz, map_add, map_smul]

theorem affine_line_successor (anchor direction x y : V)
    (hx : ∃ t : K, x = anchor + t • direction)
    (c : K) (hy : y = x + c • direction) :
    ∃ t : K, y = anchor + t • direction := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨t + c, ?_⟩
  rw [hy, add_smul, add_assoc]

theorem nonzero_direction_increment {direction x y : V} {c : K}
    (hd : direction ≠ 0) (hc : c ≠ 0) (hy : y = x + c • direction) : x ≠ y := by
  intro heq
  have hz : c • direction = 0 := by
    have h := hy
    rw [← heq] at h
    exact (add_eq_left.mp h.symm)
  exact (smul_ne_zero hc hd) hz

theorem run_coefficient_ne_zero (coefficient : ℕ → K) (a b : ℕ) (prime : K)
    (hnonzero : (∑ i ∈ Ico a b, coefficient i * prime) ≠ 0) :
    (∑ i ∈ Ico a b, coefficient i) ≠ 0 := by
  intro hz
  apply hnonzero
  rw [← Finset.sum_mul, hz, zero_mul]

theorem quotient_run_endpoints_ne (D : Submodule K (α → K))
    (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z)
    (hdir : D.mkQ (Pi.basisFun K α z) ≠ 0)
    (hc : (∑ i ∈ Ico a b, coefficient i) ≠ 0) :
    D.mkQ (formalDeparture label coefficient a) ≠ D.mkQ (formalDeparture label coefficient b) :=
  nonzero_direction_increment hdir hc
    (quotient_departure_const_run D label coefficient a b hab z hz)

end TwoPointCorrelations
end MBoundsFormalDepartures

section MBoundsRegularLineAnchors
namespace TwoPointCorrelations

open Finset Submodule

variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι]

theorem exists_regular_line_anchors (label : ι → α) (offset : ι → α → K) (r : ℕ)
    (hno : ∀ S : Finset (EqualLabelPairs label), S.card = r →
      ¬LinearIndependent K (pairFamily (labelPairVectors label offset) S)) :
    ∃ (D : Submodule K (α → K)) (R : Finset α)
      (anchor : R → (α → K) ⧸ D), Rᶜ.card < 2 * r ∧
      LinearIndependent K (fun z : R => D.mkQ (Pi.basisFun K α z)) ∧
      ∀ (z : R) i, label i = z →
        ∃ c : K, D.mkQ (offset i) = anchor z + c • D.mkQ (Pi.basisFun K α z) := by
  classical
  obtain ⟨D, R, hcard, hind, _, hline⟩ := exists_regular_quotient label offset r hno
  let anchor : R → (α → K) ⧸ D := fun z =>
    if h : ∃ i, label i = z then D.mkQ (offset h.choose) else 0
  refine ⟨D, R, anchor, hcard, hind, ?_⟩
  intro z i hi
  have hex : ∃ j, label j = z := ⟨i, hi⟩
  obtain ⟨c, hc⟩ := hline z i hex.choose hi hex.choose_spec
  refine ⟨c, ?_⟩
  simpa only [anchor, dite_eq_left hex] using hc

end TwoPointCorrelations
end MBoundsRegularLineAnchors

section MWalksHighRankMinor
namespace TwoPointCorrelations

open Finset Submodule Matrix

variable {K α ρ : Type*} [Field K] [Fintype α] [DecidableEq α]
  [Fintype ρ] [DecidableEq ρ]

omit [Fintype ρ] [DecidableEq ρ] in

lemma pairFamily_sum_independent (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (fun z : ρ × Fin 2 =>
      if z.2 = 0 then w z.1 else Pi.basisFun K α (control z.1))) :
    LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i))) := by
  let f : ρ ⊕ ρ → ρ × Fin 2 := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [f]
  convert hind.comp f hf using 1
  funext z
  cases z <;> simp [f]

omit [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma independent_control_injective (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    Function.Injective control := by
  have hd := hind.comp Sum.inr Sum.inr_injective
  intro i j hij
  apply hd.injective
  simp only [Function.comp_apply, Sum.elim_inr, hij]

noncomputable def controlCoordinates (control : ρ → α) : Finset α := univ.image control

noncomputable def deleteControlCoordinates (control : ρ → α) :
    (α → K) →ₗ[K] ({j : α // j ∉ controlCoordinates control} → K) :=
  LinearMap.pi (fun i => LinearMap.proj (i : α))

lemma deleteControlCoordinates_ker_le (control : ρ → α) (hcontrol : Function.Injective control) :
    LinearMap.ker (deleteControlCoordinates (K := K) control) ≤
      span K (Set.range (fun i => Pi.basisFun K α (control i))) := by
  classical
  intro x hx
  have hzero : ∀ j ∉ controlCoordinates control, x j = 0 := by
    intro j hj
    change deleteControlCoordinates control x = 0 at hx
    exact congrFun hx ⟨j, hj⟩
  have heq : x = ∑ i, x (control i) • Pi.basisFun K α (control i) := by
    ext j
    by_cases hj : j ∈ controlCoordinates control
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      simp [Pi.basisFun_apply, hcontrol.eq_iff, Pi.single_apply]
    · have hne : ∀ i, control i ≠ j := by
        intro i hij
        exact hj (mem_image.mpr ⟨i, mem_univ _, hij⟩)
      simp [Pi.basisFun_apply, hne, hzero j hj]
  rw [heq]
  exact sum_mem (fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))

theorem independent_rows_outside_controls (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    LinearIndependent K (fun i => deleteControlCoordinates control (w i)) := by
  have hsplit := linearIndependent_sum.mp hind
  have hcontrol := independent_control_injective w control hind
  apply hsplit.1.map
  apply hsplit.2.2.mono_right
  exact deleteControlCoordinates_ker_le control hcontrol

omit [DecidableEq α] in

theorem independent_rows_minor (w : ρ → α → K) (hind : LinearIndependent K w) :
    ∃ pivot : ρ → α, Function.Injective pivot ∧
      (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  classical
  let M : Matrix ρ α K := w
  have hspan : span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← M.rank_eq_finrank_span_cols, hind.rank_matrix, Module.finrank_pi]
  obtain ⟨η, a, ha, hspan', hind'⟩ := exists_linearIndependent' K M.col
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K (ρ → K) := Module.Basis.mk hind' (by rw [hspan', hspan])
  have hcard : Fintype.card ρ = Fintype.card η := by
    rw [← Module.finrank_pi (ι := ρ) K]
    exact Module.finrank_eq_card_basis b
  let e : ρ ≃ η := Fintype.equivOfCardEq hcard
  let pivot : ρ → α := a ∘ e
  have hpivot : Function.Injective pivot := ha.comp e.injective
  have hcols : LinearIndependent K (fun j => fun i => w i (pivot j)) := by
    exact hind'.comp e e.injective
  have hunit : IsUnit (Matrix.of fun i j => w i (pivot j)) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp hcols
  refine ⟨pivot, hpivot, ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

theorem independent_pairs_disjoint_minor (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    Function.Injective control ∧ ∃ pivot : ρ → α, Function.Injective pivot ∧
      (∀ i j, pivot i ≠ control j) ∧
      (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  classical
  have hc := independent_control_injective w control hind
  obtain ⟨p, hp, hdet⟩ := independent_rows_minor
    (fun i => deleteControlCoordinates control (w i)) (independent_rows_outside_controls w control hind)
  let pivot : ρ → α := fun i => (p i : α)
  refine ⟨hc, pivot, ?_, ?_, ?_⟩
  · intro i j hij
    exact hp (Subtype.ext hij)
  · intro i j hij
    have hn : (p i : α) ∉ controlCoordinates control := by simpa using (p i).property
    exact hn (mem_image.mpr ⟨j, mem_univ _, hij.symm⟩)
  · exact hdet

omit [Field K] in

theorem integral_independent_pairs_disjoint_minor (w : ρ → α → ℤ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim (fun i z => (w i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i)))) :
    Function.Injective control ∧ ∃ pivot : ρ → α, Function.Injective pivot ∧
      (∀ i j, pivot i ≠ control j) ∧ (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  obtain ⟨hc, pivot, hp, hdisjoint, hdet⟩ :=
    independent_pairs_disjoint_minor (fun i z => (w i z : ℝ)) control hind
  refine ⟨hc, pivot, hp, hdisjoint, ?_⟩
  intro hz
  apply hdet
  change ((Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j => w i (pivot j))).det = 0
  rw [← (Int.castRingHom ℝ).map_det, hz, map_zero]

end TwoPointCorrelations
end MWalksHighRankMinor

section MWalksProhibitedWords
namespace TwoPointCorrelations

structure SignedStep where
  forward : Bool
  tuple : ℕ
  padding : ℕ
  deriving DecidableEq

namespace SignedStep

def flip (a : SignedStep) : SignedStep := ⟨!a.forward, a.tuple, a.padding⟩

@[simp] lemma flip_flip (a : SignedStep) : a.flip.flip = a := by
  cases a
  simp [flip]

def displacement (h : ℕ) (a : SignedStep) : ℤ :=
  (if a.forward then 1 else -1) * (h : ℤ) * a.padding * a.tuple

def divisor (a : SignedStep) : ℤ := (a.padding : ℤ) * a.tuple

@[simp] lemma displacement_flip (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement]

lemma divisor_dvd_displacement (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring

@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl

lemma divisor_dvd_arrival (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.divisor_dvd_displacement h)

lemma prime_not_dvd_displacement (h p : ℕ) (hp : p.Prime) (a : SignedStep)
    (hh : ¬p ∣ h) (hq : ¬p ∣ a.padding) (hd : ¬p ∣ a.tuple) :
    ¬(p : ℤ) ∣ a.displacement h := by
  have hn : ¬p ∣ h * a.padding * a.tuple := hp.not_dvd_mul (hp.not_dvd_mul hh hq) hd
  have hi : ¬(p : ℤ) ∣ ((h * a.padding * a.tuple : ℕ) : ℤ) := by exact_mod_cast hn
  rcases a with ⟨b, d, q⟩
  cases b <;> simpa [displacement, Int.natCast_mul, mul_assoc] using hi

end SignedStep

def wordDisplacement (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum

@[simp] lemma wordDisplacement_nil (h : ℕ) : wordDisplacement h [] = 0 := rfl

@[simp] lemma wordDisplacement_cons (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    wordDisplacement h (a :: w) = a.displacement h + wordDisplacement h w := rfl

@[simp] lemma wordDisplacement_append (h : ℕ) (u v : List SignedStep) :
    wordDisplacement h (u ++ v) = wordDisplacement h u + wordDisplacement h v := by
  simp [wordDisplacement]

def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip

@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl

@[simp] lemma reverseWord_cons (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]

@[simp] lemma reverseWord_append (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]

@[simp] lemma reverseWord_length (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]

@[simp] lemma reverseWord_reverseWord (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]

@[simp] lemma wordDisplacement_reverseWord (h : ℕ) (w : List SignedStep) :
    wordDisplacement h (reverseWord w) = -wordDisplacement h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

def PositiveWord (h : ℕ) (x : ℤ) : List SignedStep → Prop
  | [] => True
  | a :: w => a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w

@[simp] lemma positiveWord_nil (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial

@[simp] lemma positiveWord_cons (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl

lemma positiveWord_append (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + wordDisplacement h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, positiveWord_cons, ih, wordDisplacement_cons]
      simp only [add_assoc, and_assoc]

lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + wordDisplacement h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [reverseWord_cons, positiveWord_append]
      constructor
      · simpa only [wordDisplacement_cons, add_assoc] using ih hw
      · have hav := a.divisor_dvd_arrival h x ha
        simpa [PositiveWord, wordDisplacement_cons, add_assoc] using hav

def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + wordDisplacement h u

lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + wordDisplacement h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [reverseWord_reverseWord, reverseWord_append] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (wordDisplacement h) huv
  simp only [wordDisplacement_reverseWord, wordDisplacement_append] at hsum ⊢
  omega

lemma PositiveWord.subword {h : ℕ} {x : ℤ} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : u <:+: w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  obtain ⟨a, b, hab⟩ := hu
  have hpositive : PositiveWord h x (a ++ (u ++ b)) := by
    rw [← hab] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨_, hub⟩ := (positiveWord_append h x a (u ++ b)).mp hpositive
  refine ⟨x + wordDisplacement h a, ⟨a, u ++ b, by simpa only [List.append_assoc] using hab.symm, rfl⟩,
    ((positiveWord_append h (x + wordDisplacement h a) u b).mp hub).1⟩

def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w

lemma OrientedInfix.refl (w : List SignedStep) : OrientedInfix w w := Or.inl ⟨[], [], by simp⟩

lemma reverseWord_infix {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip

lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (reverseWord_infix hv))
  · exact Or.inl (hu.trans (by simpa using reverseWord_infix hv))

lemma OrientedInfix.length_le {u w : List SignedStep} (hu : OrientedInfix u w) :
    u.length ≤ w.length := by
  rcases hu with hu | hu
  · exact hu.length_le
  · simpa using hu.length_le

lemma PositiveWord.orientedInfix {h : ℕ} {x : ℤ} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : OrientedInfix u w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  rcases hu with hu | hu
  · exact hw.subword hu
  · obtain ⟨y, hy, hu⟩ := hw.reverse.subword hu
    exact ⟨y, hy.reverse, hu⟩

def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u

theorem exists_minimal_orientedInfix (P : List SignedStep → Prop) (w : List SignedStep)
    (hw : P w) : ∃ u, OrientedInfix u w ∧ MinimalWord P u := by
  classical
  have hex : ∃ n : ℕ, ∃ u, OrientedInfix u w ∧ u.length = n ∧ P u :=
    ⟨w.length, w, OrientedInfix.refl w, rfl, hw⟩
  obtain ⟨u, hu, hlen, hP⟩ := Nat.find_spec hex
  refine ⟨u, hu, hP, ?_⟩
  intro v hv hlt hPv
  have hmin := Nat.find_min' hex ⟨v, hv.trans hu, rfl, hPv⟩
  omega

def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple

def TuplePrimeIntervals (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j

def ForwardProhibited (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ TuplePrimeIntervals w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a)

def ProhibitedWitness (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (ForwardProhibited h s supply) w

def ProhibitedSite (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, ProhibitedWitness h s supply x w

theorem PositiveWord.prohibited_witness {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w)
    (hpro : ForwardProhibited h s supply w) :
    ∃ y, WordVertex h x w y ∧ ProhibitedSite h s supply y := by
  obtain ⟨u, hu, hmin⟩ := exists_minimal_orientedInfix (ForwardProhibited h s supply) w hpro
  obtain ⟨y, hy, hpositive⟩ := hw.orientedInfix hu
  exact ⟨y, hy, u, hpositive, hmin⟩

theorem PositiveWord.not_prohibited {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y) :
    ¬ForwardProhibited h s supply w := by
  intro hpro
  obtain ⟨y, hy, hbad⟩ := hw.prohibited_witness hpro
  exact hsurvive y hy hbad

theorem PositiveWord.not_prohibited_orientedInfix {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {u w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hu : OrientedInfix u w) : ¬ForwardProhibited h s supply u := by
  intro hpro
  obtain ⟨v, hv, hmin⟩ := exists_minimal_orientedInfix (ForwardProhibited h s supply) u hpro
  obtain ⟨y, hy, hpositive⟩ := hw.orientedInfix (hv.trans hu)
  exact hsurvive y hy ⟨v, hpositive, hmin⟩

end TwoPointCorrelations
end MWalksProhibitedWords

section MBoundsIntegerShiftWords
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def signedIntegerWeight (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ) : ℝ :=
  if a.forward then
    directedIntegerEdge Q u eligible g center L K extra h a.tuple a.padding n
      (n + a.displacement h)
  else
    directedIntegerEdge Q u eligible g center L K extra h a.tuple a.padding
      (n + a.displacement h) n

lemma forward_edge_as_shift (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) :
    directedIntegerEdge Q u eligible g center L K extra h d q n m =
      if m = n + (SignedStep.mk true d q).displacement h then
        signedIntegerWeight Q u eligible g center L K extra h ⟨true, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk true d q).displacement h = (h * q * d : ℕ) := by
    simp [SignedStep.displacement, Nat.cast_mul]
  rw [hd]
  by_cases he : m = n + (h * q * d : ℕ)
  · subst m
    simp only [signedIntegerWeight, ↓reduceIte, hd]
  · have hf : ¬(q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m) := fun hh => he hh.2.1
    rw [directedIntegerEdge, ite_eq_right hf, ite_eq_right he]

lemma backward_edge_as_shift (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) :
    directedIntegerEdge Q u eligible g center L K extra h d q m n =
      if m = n + (SignedStep.mk false d q).displacement h then
        signedIntegerWeight Q u eligible g center L K extra h ⟨false, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : ℕ) := by
    simp [SignedStep.displacement, Nat.cast_mul]
  rw [hd]
  by_cases he : m = n + -(h * q * d : ℕ)
  · subst m
    simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte, hd]
  · have hn : n ≠ m + (h * q * d : ℕ) := by omega
    have hf : ¬(q ∈ Q ∧ n = m + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ m ∧
        integerEdgeKeep Q u eligible g L K extra m ∧
        integerEdgeKeep Q u eligible g L K extra n) := fun hh => hn hh.2.1
    rw [directedIntegerEdge, ite_eq_right hf, ite_eq_right he]

lemma signedIntegerWeight_nonzero (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ)
    (ha : signedIntegerWeight Q u eligible g center L K extra h a n ≠ 0) :
    a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) := by
  classical
  rcases a with ⟨b, d, q⟩
  cases b
  · simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte] at ha
    unfold directedIntegerEdge at ha
    split_ifs at ha with he
    · refine ⟨he.1, he.2.2.1, ?_, he.2.2.2.2.2, he.2.2.2.2.1⟩
      exact (padding_dvd_along_edge h q d _ _ he.2.1).mpr he.2.2.2.1
    · contradiction
  · simp only [signedIntegerWeight, ↓reduceIte] at ha
    unfold directedIntegerEdge at ha
    split_ifs at ha with he
    · exact ⟨he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩
    · contradiction

lemma integerEdgeMatrix_signed_shifts {V : Type*} [Fintype V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : V) :
    integerEdgeMatrix site Q u eligible g center L K extra h d i j =
      ∑ q : Q, ∑ b : Bool,
        if site j = site i + (SignedStep.mk b d q).displacement h then
          signedIntegerWeight Q u eligible g center L K extra h ⟨b, d, q⟩ (site i)
        else 0 := by
  classical
  rw [integerEdgeMatrix, ← sum_coe_sort Q]
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_bool, forward_edge_as_shift, backward_edge_as_shift]

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

def integerShiftNext (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (e : D × (Q × Bool)) (x : D × ℤ) : D × ℤ :=
  (e.1, x.2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h)

noncomputable def integerShiftWeight (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ := by
  classical
  exact if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
    signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
      ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0

omit [DecidableEq V] in

theorem block_integer_matrix_eq_shift
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop) :
    blockNonbacktrackingMatrix (fun d i j =>
      if gate d (site i) (site j) then
        integerEdgeMatrix site Q u (eligible d) g (center d) L K (extra d) h (tuple d) i j
      else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) := by
  classical
  ext x y
  change (if x.1 ≠ y.1 then
    (if gate y.1 (site x.2) (site y.2) then
      integerEdgeMatrix site Q u (eligible y.1) g (center y.1) L K (extra y.1) h
        (tuple y.1) x.2 y.2 else 0) else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) x y
  rw [shiftMatrix, Fintype.sum_prod_type]
  rw [sum_eq_single y.1]
  · rw [Fintype.sum_prod_type]
    have ht (q : Q) (b : Bool) :
        (if integerShiftNext Q tuple h (y.1, q, b) (x.1, site x.2) = (y.1, site y.2)
          then integerShiftWeight Q tuple u eligible g center L K extra h gate
            (y.1, q, b) (x.1, site x.2) else 0) =
        if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
          if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
            signedIntegerWeight Q u (eligible y.1) g (center y.1) L K (extra y.1) h
              ⟨b, tuple y.1, q⟩ (site x.2) else 0
        else 0 := by
      by_cases he : site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h
      · simp only [integerShiftNext, ← he, ↓reduceIte]
        simp [integerShiftWeight, integerShiftNext, ← he]
      · simp [integerShiftNext, Ne.symm he, he]
    trans ∑ q : Q, ∑ b : Bool,
      if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
        if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
          signedIntegerWeight Q u (eligible y.1) g (center y.1) L K (extra y.1) h
            ⟨b, tuple y.1, q⟩ (site x.2) else 0
      else 0
    · by_cases hc : x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2)
      · rw [ite_eq_left hc.1, ite_eq_left hc.2]
        simp only [ite_eq_left hc]
        exact integerEdgeMatrix_signed_shifts site Q u (eligible y.1) g (center y.1)
          L K (extra y.1) h (tuple y.1) x.2 y.2
      · simp only [hc, ↓reduceIte, sum_const_zero]
        by_cases hd : x.1 ≠ y.1
        · have hg : ¬gate y.1 (site x.2) (site y.2) := fun hg => hc ⟨hd, hg⟩
          simp [hd, hg]
        · simp [hd]
    · apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro b _
      convert (ht q b).symm using 1
      split_ifs <;> rfl
  · intro d _ hd
    apply sum_eq_zero
    intro e _
    have hn : integerShiftNext Q tuple h (d, e) (x.1, site x.2) ≠ (y.1, site y.2) := by
      intro he
      exact hd (congrArg Prod.fst he)
    simp only [hn, ↓reduceIte]
  · simp

end TwoPointCorrelations
end MBoundsIntegerShiftWords

section MBoundsIntegerShiftGeometry
namespace TwoPointCorrelations

open scoped Classical

variable {D V : Type*}

def integerStepWord (Q : Finset ℕ) (tuple : D → ℕ) {k : ℕ}
    (w : Fin k → D × (Q × Bool)) : List SignedStep :=
  (List.ofFn w).map (fun e => ⟨e.2.2, tuple e.1, e.2.1⟩)

lemma integerShiftEnd_site (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    (shiftWordEnd (integerShiftNext Q tuple h) x w).2 =
      x.2 + wordDisplacement h (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordEnd, integerStepWord]
  | succ k ih =>
      rw [shiftWordEnd, ih]
      simp only [integerStepWord, List.ofFn_succ, List.map_cons, wordDisplacement_cons,
        integerShiftNext, Fin.tail_def]
      ring

lemma integer_closed_word_displacement (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) {k : ℕ}
    (x : D × ℤ) (u v : Fin k → D × (Q × Bool))
    (he : shiftWordEnd (integerShiftNext Q tuple h) x u =
      shiftWordEnd (integerShiftNext Q tuple h) x v) :
    wordDisplacement h (integerStepWord Q tuple u ++ reverseWord (integerStepWord Q tuple v)) = 0 := by
  have hs := congrArg Prod.snd he
  rw [integerShiftEnd_site, integerShiftEnd_site] at hs
  rw [wordDisplacement_append, wordDisplacement_reverseWord]
  omega

lemma signedIntegerWeight_flip (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ) :
    signedIntegerWeight Q u eligible g center L K extra h a.flip (n + a.displacement h) =
      signedIntegerWeight Q u eligible g center L K extra h a n := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [signedIntegerWeight, SignedStep.flip, SignedStep.displacement]

lemma signedIntegerWeight_departure (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ)
    (hperiod : ∀ q ∈ Q, ∀ z, center (z + (h * q * a.tuple : ℕ)) = center z) :
    signedIntegerWeight Q u eligible g center L K extra h a n =
      if a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) then
        L * u a.padding * center n / (g n * g (n + a.displacement h)) else 0 := by
  classical
  rcases a with ⟨b, d, q⟩
  by_cases hq : q ∈ Q
  · cases b
    · have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : ℕ) := by
        simp [SignedStep.displacement, Nat.cast_mul]
      have hn : n + -(h * q * d : ℕ) + (h * q * d : ℕ) = n := by ring
      have hc : center (n + -(h * q * d : ℕ)) = center n := by
        have hh := hperiod q hq (n + -(h * q * d : ℕ))
        rw [hn] at hh
        exact hh.symm
      have hqd : (q : ℤ) ∣ n + -(h * q * d : ℕ) ↔ (q : ℤ) ∣ n := by
        apply dvd_add_left
        apply dvd_neg.mpr
        exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left q h) d
      simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte, hd, directedIntegerEdge,
        hq, hn, true_and, hqd, hc]
      rw [mul_comm (g (n + -(h * q * d : ℕ))) (g n)]
      congr 1
      apply propext
      tauto
    · have hd : (SignedStep.mk true d q).displacement h = (h * q * d : ℕ) := by
        simp [SignedStep.displacement, Nat.cast_mul]
      simp [signedIntegerWeight, directedIntegerEdge, hd]
  · cases b <;> simp [signedIntegerWeight, directedIntegerEdge, hq]

variable [DecidableEq D]

lemma integerShiftWeight_nonzero (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ)
    (he : integerShiftWeight Q tuple u eligible g center L K extra h gate e x ≠ 0) :
    x.1 ≠ e.1 ∧ signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
      ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 ≠ 0 := by
  unfold integerShiftWeight at he
  split_ifs at he with hc
  · exact ⟨hc.1, he⟩
  · contradiction

variable [Fintype V]

theorem integerShiftWord_chain (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    {k : ℕ} (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) x w ≠ 0) :
    (x.1 :: (List.ofFn w).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have he := (retainedShiftWeight_nonzero _ _ _ _ _ hp.1).2
      have hc := (integerShiftWeight_nonzero Q tuple u eligible g center L K extra h gate
        (w 0) x he).1
      have ht := ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w) hp.2
      simp only [List.ofFn_succ, List.map_cons]
      exact ht.cons_cons hc

variable [Fintype D] [DecidableEq V]

omit [DecidableEq D] [Fintype V] [Fintype D] [DecidableEq V] in
lemma integerStateEmbedding_injective (site : V → ℤ) (hinj : Function.Injective site) :
    Function.Injective (fun x : D × V => (x.1, site x.2)) := by
  intro x y he
  exact Prod.ext (congrArg (fun z : D × ℤ => z.1) he)
    (hinj (congrArg (fun z : D × ℤ => z.2) he))

theorem integer_matrix_moment_forced_words
    (site : V → ℤ) (hinj : Function.Injective site) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop) (k : ℕ) :
    matrixFrobeniusSq (blockNonbacktrackingMatrix (fun d i j =>
      if gate d (site i) (site j) then
        integerEdgeMatrix site Q u (eligible d) g (center d) L K (extra d) h (tuple d) i j
      else 0) ^ k) =
      ∑ x : D × V, ∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
        if shiftWordEnd (integerShiftNext Q tuple h) (x.1, site x.2) a =
          shiftWordEnd (integerShiftNext Q tuple h) (x.1, site x.2) b then
          shiftWordWeight (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
            (integerShiftWeight Q tuple u eligible g center L K extra h gate) (x.1, site x.2) a *
          shiftWordWeight (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
            (integerShiftWeight Q tuple u eligible g center L K extra h gate) (x.1, site x.2) b
        else 0 := by
  classical
  rw [block_integer_matrix_eq_shift]
  refine (shiftMatrix_moment_forced_words (fun x : D × V => (x.1, site x.2))
    (integerStateEmbedding_injective (D := D) site hinj) (integerShiftNext Q tuple h)
    (integerShiftWeight Q tuple u eligible g center L K extra h gate) k).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> rfl

end TwoPointCorrelations
end MBoundsIntegerShiftGeometry

section MBoundsIntegerClosedCatalog
namespace TwoPointCorrelations

variable {D : Type*}

theorem integerStepWord_injective (Q : Finset ℕ) (tuple : D → ℕ)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (integerStepWord (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hs : (fun i => SignedStep.mk (a i).2.2 (tuple (a i).1) (a i).2.1.val) =
      (fun i => SignedStep.mk (b i).2.2 (tuple (b i).1) (b i).2.1.val) := by
    apply List.ofFn_injective
    simpa only [integerStepWord, List.map_ofFn, Function.comp_def] using hab
  funext i
  apply Prod.ext
  · exact hinj (congrArg SignedStep.tuple (congrFun hs i))
  · apply Prod.ext
    · exact Subtype.ext (congrArg SignedStep.padding (congrFun hs i))
    · exact congrArg SignedStep.forward (congrFun hs i)

def integerClosedWordCode (Q : Finset ℕ) (tuple : D → ℕ) {k : ℕ}
    (a : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : List SignedStep :=
  integerStepWord Q tuple a.1 ++ reverseWord (integerStepWord Q tuple a.2)

theorem integerClosedWordCode_injective (Q : Finset ℕ) (tuple : D → ℕ)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (integerClosedWordCode (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hlen (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).take k =
      integerStepWord Q tuple w := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple w))
  have hdrop (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple w))
  apply Prod.ext
  · apply integerStepWord_injective Q tuple hinj k
    have he := congrArg (List.take k) hab
    simpa only [integerClosedWordCode, List.take_append, hlen, Nat.sub_self,
      List.take_zero, List.append_nil, htake] using he
  · apply integerStepWord_injective Q tuple hinj k
    have he := congrArg (List.drop k) hab
    have hr : reverseWord (integerStepWord Q tuple a.2) =
        reverseWord (integerStepWord Q tuple b.2) := by
      simpa only [integerClosedWordCode, List.drop_append, hlen, Nat.sub_self,
        List.drop_zero, hdrop, List.nil_append] using he
    simpa only [reverseWord_reverseWord] using congrArg reverseWord hr

end TwoPointCorrelations
end MBoundsIntegerClosedCatalog

section MBoundsPrimeSlotCode
namespace TwoPointCorrelations

open Finset
open scoped Classical

structure PrimeSlotData (R N : ℕ) where
  forward : Fin R → Bool
  row : Fin N → Fin R
  isPadding : Fin N → Bool
  prime : Fin N → ℕ

namespace PrimeSlotData

variable {R N : ℕ}

def slots (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => a.row j = i ∧ a.isPadding j = b)

def factor (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : ℕ :=
  ∏ j ∈ a.slots i b, a.prime j

def word (a : PrimeSlotData R N) : List SignedStep :=
  List.ofFn (fun i => ⟨a.forward i, a.factor i false, a.factor i true⟩)

noncomputable def code (a : PrimeSlotData R N) : CrudeWordCode R N R :=
  (a.forward, columnRepresentative a.prime ∅, a.row, a.isPadding)

lemma code_class_eq_iff (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  columnRepresentative_eq_iff a.prime ∅ i j

lemma code_class_prime (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  columnRepresentative_label a.prime ∅ i

end PrimeSlotData

namespace CrudeWordCode

variable {R N : ℕ}

def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1

def classAt (c : CrudeWordCode R N R) (i : Fin N) : c.usedClasses :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

def primeData (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : PrimeSlotData R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)

def numericalWord (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : List SignedStep :=
  (c.primeData value).word

lemma primeData_encode (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact columnRepresentative_label prime ∅ i

lemma numericalWord_encode (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (primeData_encode a)

lemma numericalWord_length (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) :
    (c.numericalWord value).length = R := by
  simp [numericalWord, PrimeSlotData.word]

lemma numericalWord_get (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) (i : Fin R) :
    (c.numericalWord value)[i.val]'(by rw [numericalWord_length]; exact i.isLt) =
      ⟨c.1 i,
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = false), value (c.classAt j),
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = true), value (c.classAt j)⟩ := by
  simp [numericalWord, PrimeSlotData.word, PrimeSlotData.factor, PrimeSlotData.slots, primeData]
  constructor <;> congr 1

end CrudeWordCode

end TwoPointCorrelations
end MBoundsPrimeSlotCode

section MBoundsActualPrimeSlots
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {R : ℕ}

abbrev ActualPrimeSlot (w : Fin R → SignedStep) :=
  Σ i : Fin R, (w i).tuple.primeFactors ⊕ (w i).padding.primeFactors

def actualSlotPrime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : ℕ :=
  match s.2 with
  | .inl p => p.val
  | .inr p => p.val

def actualSlotKind (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : Bool :=
  match s.2 with
  | .inl _ => false
  | .inr _ => true

lemma actualSlotPrime_prime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) :
    (actualSlotPrime w s).Prime := by
  rcases s with ⟨i, p | p⟩
  · exact Nat.prime_of_mem_primeFactors p.property
  · exact Nat.prime_of_mem_primeFactors p.property

lemma actualPrimeSlot_card_ge (w : Fin R → SignedStep)
    (hused : ∀ i, 1 ≤ (w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) :
    R ≤ Fintype.card (ActualPrimeSlot w) := by
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin R))) => hused i)
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_coe,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hs

theorem actualPrimeSlot_card_le (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp

noncomputable def actualPrimeSlotEquiv (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)

noncomputable def actualPrimeSlotData (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((actualPrimeSlotEquiv w).symm j).1
  isPadding j := actualSlotKind w ((actualPrimeSlotEquiv w).symm j)
  prime j := actualSlotPrime w ((actualPrimeSlotEquiv w).symm j)

lemma actualSlot_factor (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (∏ s : ActualPrimeSlot w,
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1) =
        if b then (w i).padding else (w i).tuple := by
  rw [Fintype.prod_sigma]
  rw [prod_eq_single i]
  · rw [Fintype.prod_sum_type]
    cases b
    · have hp := (Finset.prod_coe_sort (s := (w i).tuple.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree ht)
      simpa [actualSlotKind, actualSlotPrime] using hp
    · have hp := (Finset.prod_coe_sort (s := (w i).padding.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree hq)
      simpa [actualSlotKind, actualSlotPrime] using hp
  · intro j _ hji
    simp only [hji, false_and, ite_false, prod_const_one]
  · simp

lemma actualPrimeSlotData_factor (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (actualPrimeSlotData w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (actualPrimeSlotEquiv w).symm.prod_comp
    (fun s : ActualPrimeSlot w =>
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1)
  calc
    _ = ∏ s : ActualPrimeSlot w,
        if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1 := by
      unfold PrimeSlotData.factor PrimeSlotData.slots
      rw [prod_filter]
      refine Eq.trans ?_ he
      apply prod_congr rfl
      intro j _
      dsimp only [actualPrimeSlotData]
      congr 1
    _ = _ := actualSlot_factor w i b ht hq

theorem actualPrimeSlotData_word (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    (actualPrimeSlotData w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [actualPrimeSlotData_factor w i false (ht i) (hq i),
    actualPrimeSlotData_factor w i true (ht i) (hq i)]
  cases he : w i
  simp [actualPrimeSlotData, he]

theorem actual_word_code (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    ∃ c : CrudeWordCode R (Fintype.card (ActualPrimeSlot w)) R,
      ∃ value : c.usedClasses → ℕ, c.numericalWord value = List.ofFn w := by
  refine ⟨(actualPrimeSlotData w).code, (fun c => (actualPrimeSlotData w).prime c.val), ?_⟩
  rw [CrudeWordCode.numericalWord_encode]
  exact actualPrimeSlotData_word w ht hq

end TwoPointCorrelations
end MBoundsActualPrimeSlots

section MWalksBlockGeometry
namespace TwoPointCorrelations

open Finset

def OccurrenceIntervals {α : Type*} (P : α → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ p i j k, a ≤ i → i ≤ j → j ≤ k → k < b → P p i → P p k → P p j

def OccurrenceHole {α : Type*} (P : α → ℕ → Prop) (n : ℕ) (p : α) (i j : ℕ) : Prop :=
  i < j ∧ j < n ∧ P p i ∧ P p j ∧ ∃ k, i < k ∧ k < j ∧ ¬P p k

lemma not_occurrenceIntervals_iff {α : Type*} (P : α → ℕ → Prop) (n : ℕ) :
    ¬OccurrenceIntervals P 0 n ↔ ∃ p i j, OccurrenceHole P n p i j := by
  classical
  constructor
  · intro h
    simp only [OccurrenceIntervals, not_forall] at h
    obtain ⟨p, i, k, j, h⟩ := h
    obtain ⟨_, hik, hkj, hjn, hpi, hpj, hpk⟩ := h
    have hik' : i < k := lt_of_le_of_ne hik (fun heq => hpk (heq ▸ hpi))
    have hkj' : k < j := lt_of_le_of_ne hkj (fun heq => hpk (heq.symm ▸ hpj))
    exact ⟨p, i, j, hik'.trans hkj', hjn, hpi, hpj, k, hik', hkj', hpk⟩
  · rintro ⟨p, i, j, hij, hjn, hpi, hpj, k, hik, hkj, hpk⟩ h
    exact hpk (h p i k j (Nat.zero_le _) hik.le hkj.le hjn hpi hpj)

theorem exists_shortest_occurrence_hole {α : Type*} (P : α → ℕ → Prop) (n : ℕ)
    (h : ¬OccurrenceIntervals P 0 n) :
    ∃ p i j, OccurrenceHole P n p i j ∧
      (∀ k, i < k → k < j → ¬P p k) ∧ OccurrenceIntervals P i j := by
  classical
  obtain ⟨p, i, j, hgap⟩ := (not_occurrenceIntervals_iff P n).mp h
  have hex : ∃ d : ℕ, ∃ p i j, OccurrenceHole P n p i j ∧ j - i = d :=
    ⟨j - i, p, i, j, hgap, rfl⟩
  obtain ⟨p, i, j, hgap, hlength⟩ := Nat.find_spec hex
  have hmin (q : α) (u v : ℕ) (huv : OccurrenceHole P n q u v) : j - i ≤ v - u := by
    have h := Nat.find_min' hex ⟨q, u, v, huv, rfl⟩
    omega
  rcases hgap with ⟨hij, hjn, hpi, hpj, r, hir, hrj, hpr⟩
  refine ⟨p, i, j, ⟨hij, hjn, hpi, hpj, r, hir, hrj, hpr⟩, ?_, ?_⟩
  · intro k hik hkj hpk
    rcases lt_trichotomy r k with hrk | hrk | hrk
    · have h := hmin p i k ⟨hik, hkj.trans hjn, hpi, hpk, r, hir, hrk, hpr⟩
      omega
    · exact hpr (hrk ▸ hpk)
    · have h := hmin p k j ⟨hkj, hjn, hpk, hpj, r, hrk, hrj, hpr⟩
      omega
  · intro q a b c hia hab hbc hcj hqa hqc
    by_contra hqb
    have hab' : a < b := lt_of_le_of_ne hab (fun heq => hqb (heq ▸ hqa))
    have hbc' : b < c := lt_of_le_of_ne hbc (fun heq => hqb (heq.symm ▸ hqc))
    have h := hmin q a c ⟨hab'.trans hbc', hcj.trans hjn, hqa, hqc, b, hab', hbc', hqb⟩
    omega

def intervalDisplacement (D : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ i ∈ Ico a b, D i

lemma intervalDisplacement_eq_sub (D : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    intervalDisplacement D a b = (∑ i ∈ range b, D i) - ∑ i ∈ range a, D i :=
  sum_Ico_eq_sub D hab

lemma intervalDisplacement_cons (D : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    intervalDisplacement D a b = D a + intervalDisplacement D (a + 1) b := by
  rw [intervalDisplacement_eq_sub D hab.le,
    intervalDisplacement_eq_sub D (by omega), sum_range_succ]
  ring

@[simp] lemma intervalDisplacement_singleton (D : ℕ → ℤ) (a : ℕ) :
    intervalDisplacement D a (a + 1) = D a := by simp [intervalDisplacement]

def ProhibitedInterval {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (a b : ℕ) : Prop :=
  a + 2 < b ∧ OccurrenceIntervals P a b ∧
  ∃ p, P p a ∧ ¬P p (b - 1) ∧ ∃ c, a < c ∧ c + 1 < b ∧
    (prime p : ℤ) ∣ intervalDisplacement D c b

lemma departure_difference_dvd {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (x : ℤ) (n : ℕ)
    (hpositive : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ x + ∑ a ∈ range i, D a)
    {p : α} {i j : ℕ} (hij : i ≤ j) (hj : j < n) (hi : P p i) (hjP : P p j) :
    (prime p : ℤ) ∣ intervalDisplacement D i j := by
  have hleft := hpositive p i (lt_of_le_of_lt hij hj) hi
  have hright := hpositive p j hj hjP
  have hsub := hright.sub hleft
  rw [intervalDisplacement_eq_sub D hij]
  convert hsub using 1; ring

theorem block_occurrence_intervals {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (x : ℤ) (n : ℕ)
    (hpositive : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ x + ∑ a ∈ range i, D a)
    (hon : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ D i)
    (hoff : ∀ p i, (∃ j, j < n ∧ P p j) → i < n → ¬P p i → ¬(prime p : ℤ) ∣ D i)
    (havoid : ∀ a b, b ≤ n → ¬ProhibitedInterval P D prime a b) :
    OccurrenceIntervals P 0 n := by
  classical
  by_contra h
  obtain ⟨p, i, j, hhole, hgap, hlocal⟩ := exists_shortest_occurrence_hole P n h
  obtain ⟨hij, hjn, hpi, hpj, k, hik, hkj, _⟩ := hhole
  have hsum := departure_difference_dvd P D prime x n hpositive hij.le hjn hpi hpj
  have hfirst := hon p i (hij.trans hjn) hpi
  have htail : (prime p : ℤ) ∣ intervalDisplacement D (i + 1) j := by
    rw [intervalDisplacement_cons D hij] at hsum
    have hd := hsum.sub hfirst
    convert hd using 1; ring
  have hlength : i + 2 < j := by
    by_contra hlen
    have heq : j = i + 2 := by omega
    subst j
    rw [show i + 2 = (i + 1) + 1 by omega, intervalDisplacement_singleton] at htail
    exact hoff p (i + 1) ⟨i, by omega, hpi⟩ (by omega) (hgap (i + 1) (by omega) (by omega)) htail
  apply havoid i j hjn.le
  exact ⟨hlength, hlocal, p, hpi, hgap (j - 1) (by omega) (by omega),
    i + 1, by omega, by omega, htail⟩

theorem block_nonzero_subintervals {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (n : ℕ) (hinterval : OccurrenceIntervals P 0 n)
    (hon : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ D i)
    (hoff : ∀ p i, (∃ j, j < n ∧ P p j) → i < n → ¬P p i → ¬(prime p : ℤ) ∣ D i)
    (hstep : ∀ i, i < n → D i ≠ 0)
    (hchange : ∀ i, i + 1 < n → ∃ p, P p i ∧ ¬P p (i + 1))
    (havoid : ∀ a b, b ≤ n → ¬ProhibitedInterval P D prime a b) :
    ∀ a b, a < b → b ≤ n → intervalDisplacement D a b ≠ 0 := by
  intro a b hab hbn hzero
  by_cases hshort : b = a + 1
  · subst b
    exact hstep a (by omega) (by simpa using hzero)
  have hab2 : a + 1 < b := by omega
  obtain ⟨p, hpa, hpnext⟩ := hchange a (by omega)
  have hplast : ¬P p (b - 1) := by
    intro hp
    exact hpnext (hinterval p a (a + 1) (b - 1) (Nat.zero_le _) (by omega)
      (by omega) (by omega) hpa hp)
  have htail : (prime p : ℤ) ∣ intervalDisplacement D (a + 1) b := by
    have hfirst := hon p a (by omega) hpa
    rw [intervalDisplacement_cons D hab] at hzero
    have heq : intervalDisplacement D (a + 1) b = -D a := by omega
    rw [heq]
    exact hfirst.neg_right
  by_cases htwo : b = a + 2
  · subst b
    rw [show a + 2 = (a + 1) + 1 by omega, intervalDisplacement_singleton] at htail
    exact hoff p (a + 1) ⟨a, by omega, hpa⟩ (by omega) hpnext htail
  apply havoid a b hbn
  refine ⟨by omega, ?_, p, hpa, hplast, a + 1, by omega, by omega, htail⟩
  intro q i j k hai hij hjk hkb hqi hqk
  exact hinterval q i j k (by omega) hij hjk (by omega) hqi hqk

end TwoPointCorrelations
end MWalksBlockGeometry

end DyadicChowlaOai007
