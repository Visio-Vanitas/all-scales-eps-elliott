import Conjectures.Erdos.EpsOai007TruncatedSiteWeight
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksDisjointCoordinates
namespace TwoPointCorrelations

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

noncomputable def outsideCoordinates (control pivot : ρ → α) : Finset α :=
  (controlCoordinates control ∪ controlCoordinates pivot)ᶜ

noncomputable def splitAssignment (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) : α → ℤ :=
  Function.extend control c (Function.extend pivot y base)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_control (control pivot : ρ → α) (base : α → ℤ)
    (hc : Function.Injective control) (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (control i) = c i := by
  exact hc.extend_apply _ _ _

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_pivot (control pivot : ρ → α) (base : α → ℤ)
    (hp : Function.Injective pivot) (hdisjoint : ∀ i j, pivot i ≠ control j)
    (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (pivot i) = y i := by
  unfold splitAssignment
  rw [Function.extend_apply' _ _ _ (by simpa only [not_exists] using fun j => (hdisjoint i j).symm)]
  exact hp.extend_apply _ _ _

omit [DecidableEq ρ] in
lemma splitAssignment_outside (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) {z : α} (hz : z ∈ outsideCoordinates control pivot) :
    splitAssignment control pivot base c y z = base z := by
  classical
  have hz' : z ∉ controlCoordinates control ∧ z ∉ controlCoordinates pivot := by
    simpa only [outsideCoordinates, mem_compl, mem_union, not_or] using hz
  have hc : ¬ ∃ i, control i = z := by simpa [controlCoordinates] using hz'.1
  have hp : ¬ ∃ i, pivot i = z := by simpa [controlCoordinates] using hz'.2
  simp only [splitAssignment, Function.extend_apply' _ _ _ hc,
    Function.extend_apply' _ _ _ hp]

omit [DecidableEq ρ] in
lemma sum_disjoint_coordinates (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (f : α → ℤ) :
    (∑ z, f z) = (∑ j, f (pivot j)) + (∑ j, f (control j)) +
      ∑ z ∈ outsideCoordinates control pivot, f z := by
  classical
  have hd : Disjoint (controlCoordinates control) (controlCoordinates pivot) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, heq⟩ := mem_image.mp hz'
    exact hdisjoint j i heq
  have hs := sum_add_sum_compl (controlCoordinates control ∪ controlCoordinates pivot) f
  rw [sum_union hd] at hs
  have hcontrol : (∑ z ∈ controlCoordinates control, f z) = ∑ j, f (control j) :=
    sum_image (fun _ _ _ _ hij => hc hij)
  have hpivot : (∑ z ∈ controlCoordinates pivot, f z) = ∑ j, f (pivot j) :=
    sum_image (fun _ _ _ _ hij => hp hij)
  rw [hcontrol, hpivot] at hs
  dsimp only [outsideCoordinates]
  linarith only [hs]

omit [DecidableEq ρ] in

theorem row_splitAssignment (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (base : α → ℤ) (c y : ρ → ℤ) (i : ρ) :
    (∑ z, w i z * splitAssignment control pivot base c y z) =
      ((fun i j => w i (pivot j)) *ᵥ y +
        (fun i j => w i (control j)) *ᵥ c +
        (fun i => ∑ z ∈ outsideCoordinates control pivot, w i z * base z)) i := by
  rw [sum_disjoint_coordinates control pivot hc hp hdisjoint]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
    splitAssignment_pivot control pivot base hp hdisjoint,
    splitAssignment_control control pivot base hc]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [splitAssignment_outside control pivot base c y hz]

theorem split_coordinate_prime_rank_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (base : α → ℤ) (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ρ => μ)
    ν.average (fun c => ν.probability (fun y => ∀ i, ((c i).val : ℤ) ∣
      ∑ z, w i z * splitAssignment control pivot base
        (fun j => ((c j).val : ℤ)) (fun j => ((y j).val : ℤ)) z)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  let f (c : ρ → P) : ρ → ℤ :=
    (fun i j => w i (control j)) *ᵥ (fun j => ((c j).val : ℤ)) +
      (fun i => ∑ z ∈ outsideCoordinates control pivot, w i z * base z)
  have h := random_prime_rank_bound P hP μ (fun i j => w i (pivot j)) hdet
    f M a ha hatom hsize
  dsimp only at h ⊢
  convert h using 1
  congr 1
  funext c
  congr 1
  funext y
  apply propext
  simp only [row_splitAssignment w control pivot hc hp hdisjoint, f, Pi.add_apply, add_assoc]

end TwoPointCorrelations
end MWalksDisjointCoordinates

section MBoundsCoordinateSampling
namespace TwoPointCorrelations

open Finset Matrix

namespace FiniteLaw

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A]

lemma independent_average_equiv (e : ι ≃ κ) (μ : FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (independent (fun _ : κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent (fun _ : κ => μ)).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent (fun _ : κ => μ)).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, μ.weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, μ.weight (x i)) * f (fun k => x (e.symm k))
      exact congrArg (fun r => r * f (fun k => x (e.symm k)))
        (e.symm.prod_comp (fun i => μ.weight (x i)))

lemma independent_average_sum (μ : FiniteLaw A) (f : (ι ⊕ κ → A) → ℝ) :
    (independent (fun _ : ι ⊕ κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x =>
        (independent (fun _ : κ => μ)).average (fun y => f (Sum.elim x y))) := by
  let E := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (independent (fun _ : ι ⊕ κ => μ)).weight (Sum.elim xy.1 xy.2) *
          f (Sum.elim xy.1 xy.2) :=
      (E.symm.sum_comp (fun x => (independent (fun _ : ι ⊕ κ => μ)).weight x * f x)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, independent, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

end FiniteLaw

variable {α ρ A : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

abbrev OutsideIndex (control pivot : ρ → α) := {z : α // z ∈ outsideCoordinates control pivot}

def coordinateIndex (control pivot : ρ → α) : ρ ⊕ (ρ ⊕ OutsideIndex control pivot) → α :=
  Sum.elim control (Sum.elim pivot Subtype.val)

omit [DecidableEq ρ] in
lemma coordinateIndex_bijective (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    Function.Bijective (coordinateIndex control pivot) := by
  classical
  have hout (z : OutsideIndex control pivot) :
      (∀ i, (z : α) ≠ control i) ∧ (∀ i, (z : α) ≠ pivot i) := by
    have hz : (z : α) ∉ controlCoordinates control ∧ (z : α) ∉ controlCoordinates pivot := by
      simpa only [outsideCoordinates, mem_compl, mem_union, not_or] using z.property
    constructor
    · intro i h
      exact hz.1 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
    · intro i h
      exact hz.2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
  constructor
  · intro x y hxy
    rcases x with i | (i | z) <;> rcases y with j | (j | z')
    · exact congrArg Sum.inl (hc hxy)
    · exact False.elim (hdisjoint j i hxy.symm)
    · exact False.elim ((hout z').1 i hxy.symm)
    · exact False.elim (hdisjoint i j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hp hxy)
    · exact False.elim ((hout z').2 i hxy.symm)
    · exact False.elim ((hout z).1 j hxy)
    · exact False.elim ((hout z).2 j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)
  · intro z
    by_cases hz : z ∈ controlCoordinates control
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ⟨Sum.inl i, rfl⟩
    · by_cases hz' : z ∈ controlCoordinates pivot
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hz'
        exact ⟨Sum.inr (Sum.inl i), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨z, by simp [outsideCoordinates, hz, hz']⟩), rfl⟩

noncomputable def coordinateEquiv (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    ρ ⊕ (ρ ⊕ OutsideIndex control pivot) ≃ α :=
  Equiv.ofBijective (coordinateIndex control pivot) (coordinateIndex_bijective control pivot hc hp hdisjoint)

noncomputable def coordinateAssignment (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) : α → A :=
  fun z => Sum.elim c (Sum.elim y base) ((coordinateEquiv control pivot hc hp hdisjoint).symm z)

omit [DecidableEq ρ] in
lemma coordinateAssignment_index (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A)
    (z : ρ ⊕ (ρ ⊕ OutsideIndex control pivot)) :
    coordinateAssignment control pivot hc hp hdisjoint base c y
      (coordinateIndex control pivot z) = Sum.elim c (Sum.elim y base) z := by
  exact congrArg (Sum.elim c (Sum.elim y base))
    ((coordinateEquiv control pivot hc hp hdisjoint).symm_apply_apply z)

theorem independent_average_three [Fintype A]
    (control pivot : ρ → α) (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (μ : FiniteLaw A) (f : (α → A) → ℝ) :
    (FiniteLaw.independent (fun _ : α => μ)).average f =
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) := by
  classical
  rw [FiniteLaw.independent_average_equiv (coordinateEquiv control pivot hc hp hdisjoint)]
  rw [FiniteLaw.independent_average_sum]
  simp_rw [FiniteLaw.independent_average_sum]
  change (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
    (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) = _
  calc
    _ = (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
        (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) := by
      apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
      funext c
      exact FiniteLaw.average_comm _ _ _
    _ = _ := FiniteLaw.average_comm _ _ _

omit [DecidableEq ρ] in

lemma coordinateAssignment_integer (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (value : A → ℤ)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) :
    (fun z => value (coordinateAssignment control pivot hc hp hdisjoint base c y z)) =
      splitAssignment control pivot
        (fun z => if hz : z ∈ outsideCoordinates control pivot then value (base ⟨z, hz⟩) else 0)
        (fun i => value (c i)) (fun i => value (y i)) := by
  classical
  funext z
  obtain ⟨j, rfl⟩ := (coordinateEquiv control pivot hc hp hdisjoint).surjective z
  change value (coordinateAssignment control pivot hc hp hdisjoint base c y
    (coordinateIndex control pivot j)) = _
  rw [coordinateAssignment_index]
  change _ = splitAssignment control pivot _ _ _ (coordinateIndex control pivot j)
  rcases j with i | (i | z)
  · change value (c i) = splitAssignment control pivot _ _ _ (control i)
    rw [splitAssignment_control control pivot _ hc]
  · change value (y i) = splitAssignment control pivot _ _ _ (pivot i)
    rw [splitAssignment_pivot control pivot _ hp hdisjoint]
  · change value (base z) = splitAssignment control pivot _ _ _ (z : α)
    rw [splitAssignment_outside control pivot _ _ _ z.property]
    simp only [dite_true, z.property]

end TwoPointCorrelations
end MBoundsCoordinateSampling

section MWalksReducedIncidenceWalk
namespace TwoPointCorrelations

open SimpleGraph

variable {V : Type*}

def NoImmediateReturn : List V → Prop
  | a :: b :: c :: rest => a ≠ c ∧ NoImmediateReturn (b :: c :: rest)
  | _ => True

theorem walk_reduced_iff_noImmediateReturn {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : List.IsChain (· ≠ ·) p.edges ↔ NoImmediateReturn p.support := by
  induction p with
  | nil => simp [NoImmediateReturn]
  | @cons a b c hab p ih =>
      cases p with
      | nil => simp [NoImmediateReturn]
      | @cons b d c hbd q =>
          have he : s(a, b) ≠ s(b, d) ↔ a ≠ d := by
            simp [hab.ne]
          simp only [Walk.edges_cons, List.isChain_cons_cons, Walk.support_cons] at ih ⊢
          rw [← Walk.cons_tail_support q] at ih ⊢
          exact and_congr he ih

theorem vertex_list_isPath {G : SimpleGraph V} (hG : G.IsAcyclic)
    (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj) (hreturn : NoImmediateReturn l) :
    (Walk.ofSupport l hne hchain).IsPath := by
  apply (hG.isPath_iff_isChain _).mpr
  apply (walk_reduced_iff_noImmediateReturn _).mpr
  simpa only [Walk.support_ofSupport] using hreturn

variable {K ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def incidenceVertices (i : ι) : List (V × ι) → List (ι ⊕ V)
  | [] => [.inl i]
  | (x, j) :: rest => .inl i :: .inr x :: incidenceVertices j rest

def IncidenceChain (anchor d : ι → V) (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest =>
      (∃ t : K, x = anchor i + t • d i) ∧
      (∃ t : K, x = anchor j + t • d j) ∧ IncidenceChain anchor d j rest

def IncidenceReduced (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest => i ≠ j ∧
      (∀ y k, rest.head? = some (y, k) → x ≠ y) ∧ IncidenceReduced j rest

omit [AddCommGroup V] in
lemma incidenceVertices_ne_nil (i : ι) (steps : List (V × ι)) :
    incidenceVertices i steps ≠ [] := by
  cases steps <;> simp [incidenceVertices]

theorem incidenceVertices_isChain (anchor d : ι → V) (i : ι) (steps : List (V × ι))
    (h : IncidenceChain (K := K) anchor d i steps) :
    (incidenceVertices i steps).IsChain (affineIncidenceGraph (K := K) anchor d).Adj := by
  induction steps generalizing i with
  | nil => exact .singleton _
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hi, hj, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => exact .cons_cons hi (.cons_cons hj (.singleton _))
      | cons step rest => exact .cons_cons hi (.cons_cons hj htail)

omit [AddCommGroup V] in
theorem incidenceVertices_noImmediateReturn (i : ι) (steps : List (V × ι))
    (h : IncidenceReduced i steps) : NoImmediateReturn (incidenceVertices i steps) := by
  induction steps generalizing i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hij, hpoint, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => simpa [incidenceVertices, NoImmediateReturn] using hij
      | cons step rest =>
          rcases step with ⟨y, k⟩
          have hxy : x ≠ y := hpoint y k rfl
          change (Sum.inl i : ι ⊕ V) ≠ Sum.inl j ∧
            (Sum.inr x : ι ⊕ V) ≠ Sum.inr y ∧ _
          exact ⟨fun h => hij (Sum.inl.inj h), fun h => hxy (Sum.inr.inj h), htail⟩

theorem incidence_vertices_simple (anchor d : ι → V) (hd : LinearIndependent K d)
    (i : ι) (steps : List (V × ι))
    (hc : IncidenceChain (K := K) anchor d i steps) (hr : IncidenceReduced i steps) :
    (Walk.ofSupport (incidenceVertices i steps) (incidenceVertices_ne_nil i steps)
      (incidenceVertices_isChain anchor d i steps hc)).IsPath :=
  vertex_list_isPath (affineIncidenceGraph_isAcyclic anchor d hd) _ _ _
    (incidenceVertices_noImmediateReturn i steps hr)

end TwoPointCorrelations
end MWalksReducedIncidenceWalk

section MWalksIncidenceDecoding
namespace TwoPointCorrelations

variable {ι V W : Type*}

theorem incidenceVertices_length (i : ι) (steps : List (V × ι)) :
    (incidenceVertices i steps).length = 2 * steps.length + 1 := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simp only [incidenceVertices, List.length_cons, ih]
      omega

theorem evenEntries_incidenceVertices (f : ι ⊕ V → W) (i : ι) (steps : List (V × ι)) :
    evenEntries ((incidenceVertices i steps).map f) =
      (i :: steps.map Prod.snd).map (fun j => f (.inl j)) := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simpa only [incidenceVertices, List.map_cons, evenEntries] using
        congrArg (fun l => f (.inl i) :: l) (ih j)

end TwoPointCorrelations
end MWalksIncidenceDecoding

section MBoundsQuotientRunPaths
namespace TwoPointCorrelations

open Finset SimpleGraph

variable {K α ι : Type*} [Field K] [Fintype α]

def QuotientRunData (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) :
    List (ℕ × ι) → Prop
  | [] => True
  | (b, j) :: rest =>
      a ≤ b ∧ (∀ t ∈ Ico a b, label t = regularLabel i) ∧
      (∑ t ∈ Ico a b, coefficient t) ≠ 0 ∧ i ≠ j ∧
      (∃ c : K, D.mkQ (formalDeparture label coefficient b) = anchor j +
        c • D.mkQ (Pi.basisFun K α (regularLabel j))) ∧
      QuotientRunData D anchor regularLabel label coefficient b j rest

noncomputable def quotientRunSteps (D : Submodule K (α → K)) (label : ℕ → α)
    (coefficient : ℕ → K) (steps : List (ℕ × ι)) : List (((α → K) ⧸ D) × ι) :=
  steps.map (fun p => (D.mkQ (formalDeparture label coefficient p.1), p.2))

theorem quotientRunData_incidenceChain (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    IncidenceChain (K := K) anchor (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))) i
      (quotientRunSteps D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨hab, hconst, _, _, hnext, hrest⟩
      refine ⟨?_, hnext, ih b j hnext hrest⟩
      exact affine_line_successor _ _ _ _ hstart _
        (quotient_departure_const_run D label coefficient a b hab (regularLabel i) hconst)

theorem quotientRunData_reduced (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hdir : ∀ j, D.mkQ (Pi.basisFun K α (regularLabel j)) ≠ 0)
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    IncidenceReduced i (quotientRunSteps D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨_, _, _, hij, _, hrest⟩
      refine ⟨hij, ?_, ih b j hrest⟩
      intro y k hhead
      cases rest with
      | nil => simp at hhead
      | cons step rest =>
          rcases step with ⟨c, l⟩
          simp only [List.map_cons, List.head?_cons, Option.some.injEq,
            Prod.mk.injEq] at hhead
          rcases hhead with ⟨rfl, rfl⟩
          rcases hrest with ⟨hbc, hconst, hnonzero, _, _, _⟩
          exact quotient_run_endpoints_ne D label coefficient b c hbc (regularLabel j)
            hconst (hdir j) hnonzero

theorem quotientRunData_simple (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    (Walk.ofSupport (incidenceVertices i (quotientRunSteps D label coefficient steps))
      (incidenceVertices_ne_nil _ _)
      (incidenceVertices_isChain anchor _ _ _
        (quotientRunData_incidenceChain D anchor regularLabel label coefficient a i steps hstart hdata))).IsPath := by
  exact incidence_vertices_simple anchor _ hind i _
    (quotientRunData_incidenceChain D anchor regularLabel label coefficient a i steps hstart hdata)
    (quotientRunData_reduced D anchor regularLabel label coefficient
      (fun j => hind.ne_zero j) a i steps hdata)

end TwoPointCorrelations
end MBoundsQuotientRunPaths

section MBoundsRunTransitionPaths
namespace TwoPointCorrelations

open Finset

variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]

def scanRunTransitions (runLabel : ℕ → ι) : ℕ → ℕ → ι → List (ℕ × ι)
  | _, 0, _ => []
  | n, len + 1, previous =>
      if runLabel n = previous then scanRunTransitions runLabel (n + 1) len previous
      else (n, runLabel n) :: scanRunTransitions runLabel (n + 1) len (runLabel n)

end TwoPointCorrelations
end MBoundsRunTransitionPaths

section MWalksIndexedRuns
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α]

def IndexedRunStep (label : ℕ → α) (a b : ℕ × α) : Prop :=
  a.1 < b.1 ∧ label a.1 = a.2 ∧ label b.1 = b.2 ∧ a.2 ≠ b.2 ∧
    ∀ t ∈ Ico a.1 b.1, label t = a.2

theorem scanRunTransitions_chain (label : ℕ → α) (a n len : ℕ) (i : α)
    (han : a < n) (hcurrent : label a = i)
    (hconst : ∀ t ∈ Ico a n, label t = i) :
    ((a, i) :: scanRunTransitions label n len i).IsChain (IndexedRunStep label) := by
  induction len generalizing a n i with
  | zero => exact .singleton _
  | succ len ih =>
      by_cases heq : label n = i
      · rw [scanRunTransitions, ite_eq_left heq]
        apply ih a (n + 1) i (by omega) hcurrent
        intro t ht
        rcases mem_Ico.mp ht with ⟨hat, htn⟩
        by_cases htn' : t < n
        · exact hconst t (mem_Ico.mpr ⟨hat, htn'⟩)
        · have he : t = n := by omega
          simpa only [he] using heq
      · rw [scanRunTransitions, ite_eq_right heq]
        apply List.IsChain.cons_cons
        · exact ⟨han, hcurrent, rfl, Ne.symm heq, hconst⟩
        · apply ih n (n + 1) (label n) (by omega) rfl
          intro t ht
          have he : t = n := by have := mem_Ico.mp ht; omega
          simp only [he]

theorem scanRunTransitions_mem (label : ℕ → α) (n len : ℕ) (previous : α)
    (p : ℕ × α) (hp : p ∈ scanRunTransitions label n len previous) :
    n ≤ p.1 ∧ p.1 < n + len ∧ label p.1 = p.2 := by
  induction len generalizing n previous with
  | zero => simp [scanRunTransitions] at hp
  | succ len ih =>
      by_cases heq : label n = previous
      · rw [scanRunTransitions, ite_eq_left heq] at hp
        obtain ⟨hl, hu, he⟩ := ih (n + 1) previous hp
        exact ⟨by omega, by omega, he⟩
      · rw [scanRunTransitions, ite_eq_right heq, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨le_rfl, by omega, rfl⟩
        · obtain ⟨hl, hu, he⟩ := ih (n + 1) (label n) hp
          exact ⟨by omega, by omega, he⟩

def indexedBlockRuns (label : ℕ → α) (start len : ℕ) : List (ℕ × α) :=
  match len with
  | 0 => []
  | len + 1 => (start, label start) :: scanRunTransitions label (start + 1) len (label start)

theorem indexedBlockRuns_chain (label : ℕ → α) (start len : ℕ) :
    (indexedBlockRuns label start len).IsChain (IndexedRunStep label) := by
  cases len with
  | zero => exact .nil
  | succ len =>
      apply scanRunTransitions_chain label start (start + 1) len (label start) (by omega) rfl
      intro t ht
      have he : t = start := by have := mem_Ico.mp ht; omega
      simp only [he]

theorem indexedBlockRuns_mem (label : ℕ → α) (start len : ℕ) (p : ℕ × α)
    (hp : p ∈ indexedBlockRuns label start len) :
    start ≤ p.1 ∧ p.1 < start + len ∧ label p.1 = p.2 := by
  cases len with
  | zero => simp [indexedBlockRuns] at hp
  | succ len =>
      simp only [indexedBlockRuns, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, by omega, rfl⟩
      · obtain ⟨hl, hu, he⟩ := scanRunTransitions_mem label (start + 1) len (label start) p hp
        exact ⟨by omega, by omega, he⟩

def blockLabelList (label : ℕ → α) (start len : ℕ) : List α :=
  (List.range len).map (fun j => label (start + j))

omit [DecidableEq α] in
lemma blockLabelList_succ (label : ℕ → α) (start len : ℕ) :
    blockLabelList label start (len + 1) = label start :: blockLabelList label (start + 1) len := by
  simp only [blockLabelList, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
    List.map_map, Function.comp_def]
  congr 2
  funext j
  congr 1
  omega

lemma scanRunTransitions_labels (label : ℕ → α) (n len : ℕ) (previous : α) :
    (scanRunTransitions label n len previous).map Prod.snd =
      columnRunHeads ((blockLabelList label n len).map some) (some previous) := by
  induction len generalizing n previous with
  | zero => rfl
  | succ len ih =>
      rw [blockLabelList_succ]
      by_cases heq : label n = previous
      · simp [scanRunTransitions, columnRunHeads, heq, ih]
      · have hne : previous ≠ label n := Ne.symm heq
        simp [scanRunTransitions, columnRunHeads, heq, hne, ih]

theorem indexedBlockRuns_labels (label : ℕ → α) (start len : ℕ) :
    (indexedBlockRuns label start len).map Prod.snd =
      columnRunHeads ((blockLabelList label start len).map some) none := by
  cases len with
  | zero => rfl
  | succ len =>
      simp only [indexedBlockRuns, List.map_cons, scanRunTransitions_labels,
        blockLabelList_succ, List.map_cons, columnRunHeads]
      simp

theorem indexedBlockRuns_partition (label : ℕ → α) (start len : ℕ) (omitted : α → Bool) :
    (partitionColumnRuns (fun p => omitted p.2) (indexedBlockRuns label start len)).map
        (Sum.map (List.map Prod.snd) Prod.snd) =
      partitionColumnRuns omitted (columnRunHeads ((blockLabelList label start len).map some) none) := by
  rw [← partitionColumnRuns_map, indexedBlockRuns_labels]

end TwoPointCorrelations
end MWalksIndexedRuns

section MBoundsPerfectBlockPositions
namespace TwoPointCorrelations

variable {α : Type*}

theorem subdivideColumnChunks_regular_origin (s : ℕ) (chunks : List (List α ⊕ α))
    (block : List α) (hb : Sum.inl block ∈ subdivideColumnChunks s chunks) :
    ∃ large, Sum.inl large ∈ chunks ∧ block ∈ shortBlocks s large := by
  obtain ⟨piece, hp, hb⟩ := List.mem_flatMap.mp hb
  cases piece with
  | inl large =>
      simp only [Sum.elim_inl, List.mem_map, Sum.inl.injEq] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      exact ⟨large, hp, hl⟩
  | inr a => simp at hb

theorem initialColumnChunks_regular_origin (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ initialColumnChunks entries) :
    ∃ raw, Sum.inl raw ∈ partitionColumnRuns (fun a : α × Bool => !a.2) entries ∧
      block = raw.map Prod.fst := by
  obtain ⟨piece, hp, he⟩ := List.mem_map.mp hb
  cases piece with
  | inl raw =>
      simp only [Sum.map_inl, Sum.inl.injEq] at he
      exact ⟨raw, hp, he.symm⟩
  | inr a => simp at he

theorem shortPerfectColumnChunks_regular_positions (s : ℕ) (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ shortPerfectColumnChunks s entries) :
    block.IsInfix (entries.map Prod.fst) ∧ ∀ a ∈ block, (a, true) ∈ entries := by
  obtain ⟨large, hl, hsub⟩ := subdivideColumnChunks_regular_origin s
    (initialColumnChunks entries) block hb
  obtain ⟨raw, hr, rfl⟩ := initialColumnChunks_regular_origin entries large hl
  have hi := partitionColumnRuns_regular_infix (fun a : α × Bool => !a.2) entries raw hr
  have hs := shortBlocks_infix s (raw.map Prod.fst) block hsub
  refine ⟨hs.trans (hi.map Prod.fst), ?_⟩
  intro a ha
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (hs.subset ha)
  have hpreg := (partitionColumnRuns_regular_entries (fun a : α × Bool => !a.2) entries raw hr).2 p hp
  have hmem := hi.subset hp
  rcases p with ⟨b, perfect⟩
  cases perfect <;> simp_all

theorem blockLabelList_take (label : ℕ → α) (start total len : ℕ) (h : len ≤ total) :
    (blockLabelList label start total).take len = blockLabelList label start len := by
  induction len generalizing start total with
  | zero => simp [blockLabelList]
  | succ len ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [blockLabelList_succ, blockLabelList_succ, List.take_succ_cons, ih]
          omega

theorem blockLabelList_drop_take (label : ℕ → α) (start total a len : ℕ)
    (h : a + len ≤ total) :
    ((blockLabelList label start total).drop a).take len = blockLabelList label (start + a) len := by
  induction a generalizing start total with
  | zero => simpa using blockLabelList_take label start total len (by simpa using h)
  | succ a ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [blockLabelList_succ, List.drop_succ_cons, ih (start + 1) total (by omega)]
          congr 1
          omega

theorem subword_blockLabelList_positions (label : ℕ → α) (start total : ℕ)
    (block : List α) (hb : block.IsInfix (blockLabelList label start total)) :
    ∃ a, a + block.length ≤ total ∧ block = blockLabelList label (start + a) block.length := by
  obtain ⟨before, after, he⟩ := hb
  have hlen : before.length + block.length ≤ total := by
    have ht := congrArg List.length he
    simp only [List.length_append, blockLabelList, List.length_map, List.length_range] at ht
    omega
  refine ⟨before.length, hlen, ?_⟩
  rw [← blockLabelList_drop_take label start total before.length block.length hlen, ← he]
  simp

theorem shortPerfectColumnChunks_regular_size (s : ℕ) (hs : 0 < s)
    (entries : List (α × Bool)) (block : List α)
    (hb : Sum.inl block ∈ shortPerfectColumnChunks s entries) : block.length ≤ s := by
  obtain ⟨large, _, hsub⟩ := subdivideColumnChunks_regular_origin s
    (initialColumnChunks entries) block hb
  exact shortBlocks_size s hs large block hsub

theorem shortPerfectColumnChunks_position_intervals (N s : ℕ) (perfect : ℕ → Bool)
    (block : List ℕ)
    (hb : Sum.inl block ∈ shortPerfectColumnChunks s
      ((List.range N).map (fun i => (i, perfect i)))) :
    ∃ start, start + block.length ≤ N ∧
      block = (List.range block.length).map (fun i => start + i) ∧
      ∀ i ∈ block, perfect i = true := by
  obtain ⟨hinfix, hperfect⟩ := shortPerfectColumnChunks_regular_positions s _ block hb
  have hi : block.IsInfix (blockLabelList id 0 N) := by
    simpa [blockLabelList, List.map_map, Function.comp_def] using hinfix
  obtain ⟨start, hbound, hblock⟩ := subword_blockLabelList_positions id 0 N block hi
  refine ⟨start, hbound, ?_, ?_⟩
  · simpa [blockLabelList] using hblock
  · intro i hi
    obtain ⟨j, _, heq⟩ := List.mem_map.mp (hperfect i hi)
    have hji : j = i := congrArg Prod.fst heq
    simpa only [hji] using congrArg Prod.snd heq

end TwoPointCorrelations
end MBoundsPerfectBlockPositions

section MBoundsPerfectIntervalFamily
namespace TwoPointCorrelations

def intervalPositions (b : ℕ × ℕ) : List ℕ :=
  (List.range b.2).map (fun j => b.1 + j)

private theorem choose_interval_family (N : ℕ) (perfect : ℕ → Bool)
    (blocks : List (List ℕ))
    (hblocks : ∀ block ∈ blocks, ∃ start, start + block.length ≤ N ∧
      block = intervalPositions (start, block.length) ∧ ∀ i ∈ block, perfect i = true) :
    ∃ intervals : List (ℕ × ℕ), intervals.map intervalPositions = blocks ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ intervalPositions b, perfect i = true := by
  induction blocks with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons block blocks ih =>
      obtain ⟨start, hbound, heq, hp⟩ := hblocks block List.mem_cons_self
      obtain ⟨intervals, hi, hv⟩ := ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      refine ⟨(start, block.length) :: intervals, ?_, ?_⟩
      · simpa only [List.map_cons, hi] using congrArg (fun tail => tail :: blocks) heq.symm
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hbound, by simpa only [← heq] using hp⟩
        · exact hv b hb

variable {α : Type*}

theorem perfectChunkLength_eq_sum (chunks : List (List α ⊕ α)) :
    perfectChunkLength chunks =
      ((chunks.filterMap (Sum.elim some (fun _ => none))).map List.length).sum := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk with
      | inl block =>
          simpa [perfectChunkLength, List.filterMap_cons, Sum.elim] using
            congrArg (fun n => block.length + n) ih
      | inr a =>
          simpa [perfectChunkLength, List.filterMap_cons, Sum.elim] using ih

theorem shortPerfectColumnChunks_interval_family (N s : ℕ) (perfect : ℕ → Bool) :
    ∃ intervals : List (ℕ × ℕ),
      intervals.map intervalPositions =
        ((shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))).filterMap
          (Sum.elim some (fun _ => none))) ∧
      intervals.length = perfectChunkCount
        (shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))) ∧
      (intervals.map Prod.snd).sum ≤ N ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ intervalPositions b, perfect i = true := by
  let chunks := shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))
  obtain ⟨intervals, he, hv⟩ := choose_interval_family N perfect
    (chunks.filterMap (Sum.elim some (fun _ => none))) (by
      intro block hb
      obtain ⟨piece, hp, heq⟩ := List.mem_filterMap.mp hb
      cases piece with
      | inl b =>
          cases heq
          exact shortPerfectColumnChunks_position_intervals N s perfect block hp
      | inr a => simp at heq)
  refine ⟨intervals, he, ?_, ?_, hv⟩
  · have h := congrArg List.length he
    simpa only [List.length_map, perfectChunkCount] using h
  · have hlen : (intervals.map Prod.snd).sum = perfectChunkLength chunks := by
      rw [perfectChunkLength_eq_sum, ← he, List.map_map]
      simp only [intervalPositions, List.length_map, List.length_range, Function.comp_def]
    rw [hlen]
    have h := perfectChunkLength_le_entries chunks
    rw [show columnChunkEntries chunks = (List.range N).map (fun i => (i, perfect i)) from
      shortPerfectColumnChunks_entries s _] at h
    simpa only [List.length_map, List.length_range] using h

end TwoPointCorrelations
end MBoundsPerfectIntervalFamily

section MBoundsShortColumnBlocks
namespace TwoPointCorrelations

variable {α : Type*} {n : ℕ}

def columnNatLabel (label : Fin n → α) (hn : 0 < n) (t : ℕ) : α :=
  if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩

def columnNatPerfect (perfect : Finset (Fin n)) (t : ℕ) : Bool :=
  if ht : t < n then decide ((⟨t, ht⟩ : Fin n) ∈ perfect) else false

theorem columnNatLabel_fin (label : Fin n → α) (hn : 0 < n) (i : Fin n) :
    columnNatLabel label hn i.val = label i := by
  simp only [columnNatLabel, dite_eq_left i.isLt, Fin.eta]

theorem columnNatPerfect_fin (perfect : Finset (Fin n)) (i : Fin n) :
    columnNatPerfect perfect i.val = decide (i ∈ perfect) := by
  simp [columnNatPerfect, i.isLt]

theorem range_map_eq_ofFn {β : Type*} (f : ℕ → β) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  simpa using (List.ofFn_getElem_eq_map (List.range n) f).symm

def shortColumnChunks (label : Fin n → α) (hn : 0 < n) (perfect : Finset (Fin n)) (s : ℕ) :
    List (List α ⊕ α) :=
  (shortPerfectColumnChunks s ((List.range n).map (fun t => (t, columnNatPerfect perfect t)))).map
    (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))

theorem shortColumnChunks_entries (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) :
    columnChunkEntries (shortColumnChunks label hn perfect s) =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)) := by
  rw [shortColumnChunks, columnChunkEntries_map, shortPerfectColumnChunks_entries]
  simp only [Function.comp_def, range_map_eq_ofFn, columnNatLabel_fin,
    columnNatPerfect_fin, columnPositionEntries, List.map_ofFn]

theorem shortColumnChunks_blocks (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) (hs : 0 < s) :
    ∃ blocks : List (ℕ × ℕ),
      (shortColumnChunks label hn perfect s).filterMap (Sum.elim some (fun _ => none)) =
        blocks.map (fun b => blockLabelList (columnNatLabel label hn) b.1 b.2) ∧
      (blocks.map Prod.snd).sum ≤ n ∧
      blocks.length ≤ n / s + ((columnPositionEntries perfect).filter (fun p => !p.2)).length + 1 ∧
      ∀ b ∈ blocks, b.1 + b.2 ≤ n ∧ b.2 ≤ s ∧
        ∀ t ∈ intervalPositions b, columnNatPerfect perfect t = true := by
  let entries := (List.range n).map (fun t => (t, columnNatPerfect perfect t))
  let chunks := shortPerfectColumnChunks s entries
  obtain ⟨blocks, hblocks, hcount, hsum, hvalid⟩ :=
    shortPerfectColumnChunks_interval_family n s (columnNatPerfect perfect)
  refine ⟨blocks, ?_, hsum, ?_, ?_⟩
  · change (chunks.map (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))).filterMap _ = _
    rw [mapped_pieces_regular, ← hblocks, List.map_map]
    simp only [intervalPositions, blockLabelList, List.map_map, Function.comp_def]
  · have hc := shortPerfectColumnChunks_count s entries
    rw [← hcount] at hc
    have hflags : (entries.filter (fun p => !p.2)).length =
        ((columnPositionEntries perfect).filter (fun p => !p.2)).length := by
      have he : entries = (columnPositionEntries perfect).map (fun p => (p.1.val, p.2)) := by
        simp only [entries, range_map_eq_ofFn, columnNatPerfect_fin, columnPositionEntries, List.map_ofFn, Function.comp_def]
      rw [he, List.filter_map, List.length_map]
      rfl
    have he : entries.length = n := by simp only [entries, List.length_map, List.length_range]
    simpa only [he, hflags] using hc
  · intro b hb
    refine ⟨(hvalid b hb).1, ?_, (hvalid b hb).2⟩
    have hm : intervalPositions b ∈ chunks.filterMap (Sum.elim some (fun _ => none)) := by
      rw [← hblocks]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨piece, hp, he⟩ := List.mem_filterMap.mp hm
    have hi : Sum.inl (intervalPositions b) ∈ chunks := by
      cases piece with
      | inl block => cases he; exact hp
      | inr a => simp at he
    have hl := shortPerfectColumnChunks_regular_size s hs entries (intervalPositions b) hi
    simpa only [intervalPositions, List.length_map, List.length_range] using hl

end TwoPointCorrelations
end MBoundsShortColumnBlocks

section MWalksRetainedDivisorMass
namespace TwoPointCorrelations

open Finset
open scoped Classical

def retainedPrimeDivisors (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)

end TwoPointCorrelations
end MWalksRetainedDivisorMass

section MBoundsPaddingLiteralBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def selectedCoordinates (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)

noncomputable def paddingSelectedDivisor (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ selectedCoordinates Q b, p.val

end TwoPointCorrelations
end MBoundsPaddingLiteralBins

section MBoundsPaddingDivisorEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingAvailablePrimes (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (selectedCoordinates Q a).image Subtype.val

lemma paddingAvailablePrimes_subset (Q : Finset ℕ) (a : Q → Bool) :
    paddingAvailablePrimes Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property

lemma mem_paddingAvailablePrimes (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ paddingAvailablePrimes Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩

lemma paddingSelectedDivisor_eq_prod (Q : Finset ℕ) (b : Q → Bool) :
    paddingSelectedDivisor Q b = ∏ p ∈ paddingAvailablePrimes Q b, p := by
  rw [paddingAvailablePrimes, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq

lemma paddingSelectedDivisor_primeFactors (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (paddingSelectedDivisor Q b).primeFactors = paddingAvailablePrimes Q b := by
  rw [paddingSelectedDivisor_eq_prod, Nat.primeFactors_prod]
  exact fun p hp => hQ p (paddingAvailablePrimes_subset Q b hp)

lemma padding_supported_iff_primeFactors_subset (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (a b : Q → Bool) :
    PaddingSelectionSupported Q a b ↔
      (paddingSelectedDivisor Q b).primeFactors ⊆ paddingAvailablePrimes Q a := by
  rw [paddingSelectedDivisor_primeFactors Q hQ b]
  constructor
  · intro h p hp
    have hpQ := paddingAvailablePrimes_subset Q b hp
    exact (mem_paddingAvailablePrimes Q a ⟨p, hpQ⟩).mpr
      (h ⟨p, hpQ⟩ ((mem_paddingAvailablePrimes Q b ⟨p, hpQ⟩).mp hp))
  · intro h p hp
    exact (mem_paddingAvailablePrimes Q a p).mp
      (h ((mem_paddingAvailablePrimes Q b p).mpr hp))

lemma exists_paddingSelection (Q : Finset ℕ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q) :
    ∃ b : Q → Bool, paddingSelectedDivisor Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : paddingAvailablePrimes Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [selectedCoordinates, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (mem_paddingAvailablePrimes Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [paddingSelectedDivisor_eq_prod, hb]⟩

end TwoPointCorrelations
end MBoundsPaddingDivisorEncoding

section MBoundsPaddingIntegerBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma paddingSelectedDivisor_dvd_iff (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) (n : ℤ) :
    (paddingSelectedDivisor Q b : ℤ) ∣ n ↔
      ∀ p : Q, b p = true → (p.val : ℤ) ∣ n := by
  rw [paddingSelectedDivisor, Nat.cast_prod]
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q : Q => (q.val : ℤ))
      (mem_filter.mpr ⟨mem_univ p, hp⟩)).trans h
  · intro h
    apply prod_dvd_of_coprime
    · intro p _ q _ hpq
      apply Nat.Coprime.cast
      apply (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      exact fun he => hpq (Subtype.ext he)
    · intro p hp
      exact h p (mem_filter.mp hp).2

lemma padding_literal_support_iff_dvd (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q) :
    q.primeFactors ⊆ paddingAvailablePrimes Q (fun p => decide ((p.val : ℤ) ∣ n)) ↔
      (q : ℤ) ∣ n := by
  obtain ⟨b, rfl⟩ := exists_paddingSelection Q q hq
  rw [← padding_supported_iff_primeFactors_subset Q hQ,
    paddingSelectedDivisor_dvd_iff Q hQ b n]
  simp only [PaddingSelectionSupported, decide_eq_true_eq]

lemma paddingAvailablePrimes_integer (Q : Finset ℕ) (n : ℤ) :
    paddingAvailablePrimes Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := paddingAvailablePrimes_subset Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (mem_paddingAvailablePrimes Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (mem_paddingAvailablePrimes Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)

end TwoPointCorrelations
end MBoundsPaddingIntegerBins

section MBoundsReciprocalPaddingLaw
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.independent_average_coordinate {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.independent μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.independent_average_product μ (fun j x => if j = i then f x else 1)
  have he (j : ι) : (μ j).average (fun x => if j = i then f x else 1) =
      if j = i then (μ i).average f else 1 := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using hh

end TwoPointCorrelations
end MBoundsReciprocalPaddingLaw

section MWalksSelectedPairRank
namespace TwoPointCorrelations

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem selected_label_pairs_independent (label : ι → α) (offset : ι → α → ℝ)
    (S : Finset (EqualLabelPairs label))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors label offset) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => offset p.val.val.2.1 - offset p.val.val.2.2)
      (fun p : S => Pi.basisFun ℝ α p.val.val.1)) := by
  apply pairFamily_sum_independent
  convert hind using 1
  funext z
  rcases z with ⟨p, j⟩
  fin_cases j <;> simp [pairFamily, labelPairVectors]

end TwoPointCorrelations
end MWalksSelectedPairRank

section MBoundsCoordinateEmbedding
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {α β ρ : Type*} [Fintype α] [Fintype β]

lemma extendByZero_basis (e : α → β) (he : Function.Injective e) (a : α) :
    Function.ExtendByZero.linearMap ℝ ℝ e (Pi.basisFun ℝ α a) = Pi.basisFun ℝ β (e a) := by
  classical
  ext b
  by_cases hb : ∃ c, e c = b
  · obtain ⟨c, rfl⟩ := hb
    change Function.extend e (Pi.basisFun ℝ α a) 0 (e c) = _
    rw [he.extend_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, he.eq_iff]
  · change Function.extend e (Pi.basisFun ℝ α a) 0 b = _
    rw [Function.extend_apply' _ _ _ hb]
    have hne : b ≠ e a := fun h => hb ⟨a, h.symm⟩
    simp [Pi.basisFun_apply, hne]

omit [Fintype α] [Fintype β] in
lemma extendByZero_injective (e : α → β) (he : Function.Injective e) :
    Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (e a)
  simpa only [Function.ExtendByZero.linearMap_apply, he.extend_apply] using h

lemma formalDeparture_extend (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) :
    Function.ExtendByZero.linearMap ℝ ℝ e (formalDeparture label coefficient n) =
      formalDeparture (e ∘ label) coefficient n := by
  unfold formalDeparture
  simp only [map_sum, map_smul, extendByZero_basis e he, Function.comp_apply]

theorem selected_rank_rename_iff (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (left right : ρ → ℕ) (control : ρ → α) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i)))) := by
  let E := Function.ExtendByZero.linearMap ℝ ℝ e
  have hfamily : (E ∘ Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) = Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i))) := by
    funext i
    rcases i with i | i
    · exact (map_sub E _ _).trans (congrArg₂ (· - ·)
        (formalDeparture_extend e he label coefficient (left i))
        (formalDeparture_extend e he label coefficient (right i)))
    · exact extendByZero_basis e he (control i)
  constructor
  · intro h
    rw [← hfamily]
    exact h.map' E (LinearMap.ker_eq_bot.mpr (extendByZero_injective e he))
  · intro h
    rw [← hfamily] at h
    exact LinearIndependent.of_comp E h

end TwoPointCorrelations
end MBoundsCoordinateEmbedding

section MWalksWeightedWordCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def weightedStateCircuit {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    AC0Circuit m :=
  AC0Circuit.conjunction (fun i : Fin 3 =>
    ![activeStateVectorCircuit qindex S, AC0Circuit.assignmentTerm pindex bits, c] i)

lemma weightedStateCircuit_eval {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (x : BooleanCube m) :
    (weightedStateCircuit qindex pindex S bits c).eval x = true ↔
      (∀ r, activeState (fun i => x (qindex r i)) = S r) ∧
      (fun i => x (pindex i)) = bits ∧ c.eval x = true := by
  simp only [weightedStateCircuit, AC0Circuit.conjunction_eval, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    activeStateVectorCircuit_eval, AC0Circuit.assignmentTerm_eval_true]
  simp

lemma weightedStateCircuit_depth {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hc : c.depth ≤ 19) :
    (weightedStateCircuit qindex pindex S bits c).depth ≤ 20 := by
  apply AC0Circuit.conjunction_depth (d := 19)
  intro i
  fin_cases i
  · exact (activeStateVectorCircuit_depth qindex S).trans (by norm_num)
  · simp [AC0Circuit.assignmentTerm_depth]
  · exact hc

lemma weightedStateCircuit_size {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    (weightedStateCircuit qindex pindex S bits c).size =
      3 + R * (1 + n) + t + c.size := by
  simp [weightedStateCircuit, AC0Circuit.conjunction_size, Fin.sum_univ_succ,
    activeStateVectorCircuit_size, AC0Circuit.assignmentTerm_size]
  omega

theorem weightedWord_scalar_expansion {R n t m : ℕ} (M : ℕ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (c : AC0Circuit m) (x : BooleanCube m) :
    (if (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
      then f (fun r => activeState (fun i => x (qindex r i))) (fun i => x (pindex i))
      else 0) =
    ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      f (fun r => (b.1 r).val) b.2 *
        (weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c).indicator x := by
  by_cases hx : (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
  · let b₀ : (Fin R → boundedActiveStates n M) × BooleanCube t :=
      (fun r => ⟨activeState (fun i => x (qindex r i)), mem_boundedActiveStates.mpr (hx.1 r)⟩,
        fun i => x (pindex i))
    rw [ite_eq_left hx, sum_eq_single b₀]
    · have he := (weightedStateCircuit_eval qindex pindex
        (fun r => (b₀.1 r).val) b₀.2 c x).mpr ⟨fun _ => rfl, rfl, hx.2⟩
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (weightedStateCircuit qindex pindex
          (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
        intro he
        obtain ⟨hS, hp, _⟩ := (weightedStateCircuit_eval qindex pindex _ _ c x).mp he
        apply hb
        apply Prod.ext
        · funext r
          exact Subtype.ext (hS r).symm
        · exact hp.symm
      simp [AC0Circuit.indicator, he]
    · simp
  · rw [ite_eq_right hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (weightedStateCircuit qindex pindex
        (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
      intro he
      obtain ⟨hS, _, hc⟩ := (weightedStateCircuit_eval qindex pindex _ _ c x).mp he
      apply hx
      refine ⟨?_, hc⟩
      intro r
      rw [hS r]
      exact mem_boundedActiveStates.mp (b.1 r).property
    simp [AC0Circuit.indicator, he]

lemma weightedWord_coefficient_mass {R n t M : ℕ}
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ C) :
    (∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * (2 : ℝ) ^ t * C := by
  calc
    _ ≤ ∑ _b : (Fin R → boundedActiveStates n M) × BooleanCube t, C :=
      sum_le_sum (fun b _ => hf b)
    _ = ((boundedActiveStates n M).card : ℝ) ^ R * (2 : ℝ) ^ t * C := by
      simp [BooleanCube, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast boundedActiveStates_card n M) R)
        (by positivity)) hC

end TwoPointCorrelations
end MWalksWeightedWordCircuit

section MWalksWeightedWordBudget
namespace TwoPointCorrelations

lemma weightedWord_coefficient_budget {R n t M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2)
    (hf : ∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) :
    (∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤ Real.exp (L ^ 5) := by
  have hLp : 0 ≤ L := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht' : (2 : ℝ) ^ t ≤ Real.exp (L ^ 2) := by
    calc
      _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) htwo t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr ht
  apply (weightedWord_coefficient_mass f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 2) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (active_state_family_cost L n M R hL hn hM hR) ht'
          (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (2 * L ^ 4 + L ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num)
      have h45 : 3 * L ^ 4 ≤ L ^ 5 := by
        calc
          _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hLp _)
          _ = _ := by ring
      linarith

lemma weightedStateCircuit_size_budget {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((weightedStateCircuit qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [weightedStateCircuit_size]
  push_cast
  have hLp : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr hLp
  have hE8 : (8 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hR' : (R : ℝ) * (1 + n) ≤ Real.exp (3 * L) := by
    calc
      _ ≤ (4 * L) * (2 * Real.exp L) :=
        mul_le_mul hR (by linarith) (by positivity) (by positivity)
      _ ≤ 8 * (Real.exp L * Real.exp L) := by nlinarith [Real.exp_pos L]
      _ ≤ Real.exp L * (Real.exp L * Real.exp L) :=
        mul_le_mul_of_nonneg_right hE8 (by positivity)
      _ = Real.exp (3 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL3 : 3 * L ≤ L ^ 3 := by nlinarith
  have hE3 : Real.exp (3 * L) ≤ Real.exp (L ^ 3) := Real.exp_le_exp.mpr hL3
  have ht' : (t : ℝ) ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ L ^ 2 := ht
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ Real.exp (L ^ 3) := by linarith [Real.add_one_le_exp (L ^ 3)]
  have hE4 : (4 : ℝ) ≤ Real.exp (L ^ 3) := by
    linarith [Real.add_one_le_exp (L ^ 3)]
  have h36 : 2 * L ^ 3 ≤ L ^ 6 := by
    have h3 : 2 ≤ L ^ 3 := by nlinarith
    nlinarith [sq_nonneg (L ^ 3 - 1)]
  calc
    _ ≤ 4 * Real.exp (L ^ 3) := by linarith [hR'.trans hE3]
    _ ≤ Real.exp (L ^ 3) * Real.exp (L ^ 3) :=
      mul_le_mul_of_nonneg_right hE4 (by positivity)
    _ = Real.exp (2 * L ^ 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr h36

end TwoPointCorrelations
end MWalksWeightedWordBudget

section MWalksWeightedWordComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_weighted_word_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.eventually_scalar_residue_comparison 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test circuits coeff
    (fun b => weightedStateCircuit_depth qindex pindex _ _ c hc)
    (fun b => weightedStateCircuit_size_budget L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using weightedWord_coefficient_budget L f hL hn hM hR ht hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => residueCircuitInputs s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (residueCircuitInputs s coord test z) = true
        then f (fun r => activeState (fun i => residueCircuitInputs s coord test z (qindex r i)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t, coeff b *
        eventIndicator (residueCircuitEvent s coord test (circuits b)) z :=
    weightedWord_scalar_expansion M qindex pindex f c (residueCircuitInputs s coord test z)
  dsimp only
  simpa only [← hexpand] using hb

end TwoPointCorrelations
end MWalksWeightedWordComparison

section MBoundsAffineWeightedWordComparison
namespace TwoPointCorrelations

open Finset Filter

theorem BravermanDepth22Input.eventually_affine_weighted_word_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a l N : ℕ, (∀ i, l.Coprime (s i)) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + l * x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hbase⟩ := hBr.eventually_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbase] with L hbase
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a l N hl hN
  let affineTest := fun i (z : ZMod (s (coord i))) =>
    test i ((a : ZMod (s (coord i))) + (l : ZMod (s (coord i))) * z)
  let F := fun z : ∀ j, ZMod (s j) =>
    let bits := residueCircuitInputs s coord test z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  let G := fun z : ∀ j, ZMod (s j) =>
    let bits := residueCircuitInputs s coord affineTest z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  have hbits (z : ∀ j, ZMod (s j)) : residueCircuitInputs s coord affineTest z =
      residueCircuitInputs s coord test (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := rfl
  have hG (z : ∀ j, ZMod (s j)) : G z =
      F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := by
    dsimp only [G, F]
    rw [hbits]
  have hb := hbase m s hm hmexp hcop hs R n t Ninput M hn hM hR ht
    coord affineTest qindex pindex f c hf hc hsize 0 N hN
  change |uniformAverage (fun x : Fin N => G (fun j => ((0 : ℕ) : ZMod (s j)) + x.val)) -
    uniformAverage G| ≤ Real.exp (-(L ^ 9)) at hb
  have hGfun : G = fun z => F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := funext hG
  rw [hGfun] at hb
  rw [uniformAverage_residue_affine s a l hl F] at hb
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_add] using hb

end TwoPointCorrelations
end MBoundsAffineWeightedWordComparison

section MWalksWitnessCover
namespace TwoPointCorrelations

open Finset

variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

def DependsOn (support : Finset ι) (F : (ι → A) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ support, x i = y i) → F x = F y

noncomputable def witnessIntersection (I : W → (ι → A) → Bool) (S : Finset W)
    (x : ι → A) : ℝ := ∏ w ∈ S, if I w x then 1 else 0

noncomputable def witnessAvoidance (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)

def witnessSupport (support : W → Finset ι) (S : Finset W) : Finset ι :=
  S.biUnion support

omit [DecidableEq W] in
lemma mixedDifference_sum (a : ι → A) (F : W → (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => ∑ w : W, F w y) x = ∑ w : W, mixedDifference a (F w) x := by
  unfold mixedDifference
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mixedDifference_const_mul (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => c * F y) x = c * mixedDifference a F x := by
  unfold mixedDifference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma mixedDifference_eq_zero_of_ignores (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (i : ι) (hF : ∀ u v, (∀ j, j ≠ i → u j = v j) → F u = F v) :
    mixedDifference a F x = 0 := by
  have hterm (S : Finset ι) (hiS : i ∉ S) :
      (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x) +
        (-1 : ℝ) ^ (insert i S)ᶜ.card * F (forceCoordinates (insert i S) a x) = 0 := by
    have hvalues : F (forceCoordinates S a x) = F (forceCoordinates (insert i S) a x) := by
      apply hF
      intro j hji
      simp [forceCoordinates_apply, hji]
    have hcard : Sᶜ.card = (insert i S)ᶜ.card + 1 := by
      rw [← insert_compl_insert hiS, card_insert_of_notMem (by simp)]
    rw [hcard, pow_succ, hvalues]
    ring
  unfold mixedDifference
  have hpowerset : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by ext; simp
  rw [← hpowerset, ← insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  exact hterm S (fun hi => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hi)).1 rfl)

omit [Fintype ι] [DecidableEq ι] in
lemma witnessAvoidance_expansion (I : W → (ι → A) → Bool) (x : ι → A) :
    witnessAvoidance I x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * witnessIntersection I S x := by
  unfold witnessAvoidance witnessIntersection
  have h := Finset.prod_sub (fun _ : W => (1 : ℝ)) (fun w => if I w x then 1 else 0) Finset.univ
  simpa using h

omit [Fintype ι] [Fintype W] [DecidableEq W] in
lemma witnessIntersection_ignores (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (S : Finset W) (i : ι)
    (hi : i ∉ witnessSupport support S) (x y : ι → A)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    witnessIntersection I S x = witnessIntersection I S y := by
  unfold witnessIntersection
  apply Finset.prod_congr rfl
  intro w hw
  have hIw : I w x = I w y := hdepends w x y (by
    intro j hj
    apply hxy j
    intro hji
    exact hi (Finset.mem_biUnion.mpr ⟨w, hw, hji ▸ hj⟩))
  rw [hIw]

theorem mixedDifference_common_cover (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0) :
    ∃ S : Finset W, witnessSupport support S = Finset.univ ∧
      ∃ H : Finset ι, ∀ w ∈ S, I w (forceCoordinates H a x) = true := by
  have hexp : mixedDifference a (witnessAvoidance I) x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * mixedDifference a (witnessIntersection I S) x := by
    have hf : witnessAvoidance I =
        (fun y => ∑ S : Finset W, (-1 : ℝ) ^ S.card * witnessIntersection I S y) :=
      funext (witnessAvoidance_expansion I)
    rw [hf, mixedDifference_sum]
    simp_rw [mixedDifference_const_mul]
  have hterm : ∃ S : Finset W, mixedDifference a (witnessIntersection I S) x ≠ 0 := by
    by_contra! hall
    apply hnonzero
    rw [hexp]
    simp only [hall, mul_zero, Finset.sum_const_zero]
  obtain ⟨S, hS⟩ := hterm
  have hcover : witnessSupport support S = Finset.univ := by
    by_contra hc
    have hex : ∃ i, i ∉ witnessSupport support S := by
      by_contra! hn
      exact hc (Finset.eq_univ_of_forall hn)
    obtain ⟨i, hi⟩ := hex
    exact hS (mixedDifference_eq_zero_of_ignores a (witnessIntersection I S) x i
      (witnessIntersection_ignores support I hdepends S i hi))
  obtain ⟨H, hH⟩ := exists_forced_value_ne_zero a (witnessIntersection I S) x hS
  refine ⟨S, hcover, H, ?_⟩
  intro w hw
  by_contra hIw
  have hz : witnessIntersection I S (forceCoordinates H a x) = 0 := by
    unfold witnessIntersection
    apply Finset.prod_eq_zero hw
    simp [Bool.eq_false_iff.mpr hIw]
  exact hH hz

theorem exists_private_subcover (support : W → Finset ι) (S : Finset W)
    (hS : witnessSupport support S = Finset.univ) (B : ℕ)
    (hB : ∀ w ∈ S, (support w).card ≤ B) :
    ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧
      Fintype.card ι ≤ R.card * B ∧
      ∀ w ∈ R, ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
  classical
  have hex : ∃ n : ℕ, ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧ R.card = n :=
    ⟨S.card, S, Finset.Subset.refl S, hS, rfl⟩
  obtain ⟨R, hRS, hcover, hcard⟩ := Nat.find_spec hex
  have hminimal (R' : Finset W) (hR' : R' ⊆ S) (hc : witnessSupport support R' = Finset.univ) :
      R.card ≤ R'.card := by
    have h := Nat.find_min' hex ⟨R', hR', hc, rfl⟩
    omega
  refine ⟨R, hRS, hcover, ?_, ?_⟩
  · calc
      Fintype.card ι = (witnessSupport support R).card := by rw [hcover, Finset.card_univ]
      _ ≤ ∑ w ∈ R, (support w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ R, B := Finset.sum_le_sum (fun w hw => hB w (hRS hw))
      _ = R.card * B := by simp
  · intro w hw
    by_contra hn
    push Not at hn
    have hdeleted : witnessSupport support (R.erase w) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hi : i ∈ witnessSupport support R := by rw [hcover]; exact Finset.mem_univ _
      obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
      by_cases hvw : v = w
      · subst v
        obtain ⟨v, hvR, hvw, hiv⟩ := hn i hiv
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hvR⟩, hiv⟩
      · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hv⟩, hiv⟩
    have hmin := hminimal (R.erase w) (Finset.erase_subset _ _ |>.trans hRS) hdeleted
    have hlt := Finset.card_erase_lt_of_mem hw
    omega

theorem mixedDifference_private_witnesses (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (witnessAvoidance I) x ≠ 0)
    (B T : ℕ) (hB : ∀ w, (support w).card ≤ B) (hT : T * B < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (forceCoordinates H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, mark w ∈ support w ∧ ∀ v ∈ R, v ≠ w → mark w ∉ support v := by
  classical
  obtain ⟨S, hS, H, hH⟩ := mixedDifference_common_cover support I hdepends a x hnonzero
  obtain ⟨Q, hQS, hcover, hcount, hprivate⟩ := exists_private_subcover support S hS B
    (fun w _ => hB w)
  have hTQ : T ≤ Q.card := by nlinarith
  obtain ⟨R, hRQ, hRcard⟩ := Finset.exists_subset_card_eq hTQ
  have hp (w : R) : ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
    obtain ⟨i, hi, hnot⟩ := hprivate w (hRQ w.property)
    exact ⟨i, hi, fun v hv hne => hnot v (hRQ hv) hne⟩
  choose mark hmark using hp
  refine ⟨R, hRcard, H, (fun w hw => hH w (hQS (hRQ hw))), mark, ?_, hmark⟩
  intro u v huv
  by_contra hne
  have hmem : mark u ∈ support v := by rw [huv]; exact (hmark v).1
  exact (hmark u).2 v v.property (fun heq => hne (Subtype.ext heq.symm)) hmem

end TwoPointCorrelations
end MWalksWitnessCover

section MWalksWitnessSystemCodes
namespace TwoPointCorrelations

open Finset

abbrev WitnessRelationSlot (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)

structure WitnessSystemData (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → WitnessRelationSlot n N ι

noncomputable def witnessSystemCode {n N : ℕ} {ι : Type*} (d : WitnessSystemData n N ι) :
    Fin 4 × (Fin n → Option (WitnessRelationSlot n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)

lemma witnessSystemCode_injective (n N : ℕ) (ι : Type*) :
    Function.Injective (@witnessSystemCode n N ι) := by
  classical
  rintro ⟨mode, chosen, slot⟩ ⟨mode', chosen', slot'⟩ heq
  have hmode : mode = mode' := congrArg Prod.fst heq
  have hfun := congrArg Prod.snd heq
  have hchosen : chosen = chosen' := by
    ext i
    have hi := congrFun hfun i
    by_cases h : i ∈ chosen
    · by_cases h' : i ∈ chosen'
      · exact iff_of_true h h'
      · exfalso
        simp [witnessSystemCode, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [witnessSystemCode, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [witnessSystemCode, i.property] using hi

instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (WitnessSystemData n N ι) :=
  Finite.of_injective _ (witnessSystemCode_injective n N ι)

noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (WitnessSystemData n N ι) := Fintype.ofFinite _

lemma card_witnessRelationSlot (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (WitnessRelationSlot n N ι) = Fintype.card ι ^ 2 * n * (N + 1) ^ 4 := by
  simp only [WitnessRelationSlot, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_witnessSystemData_le (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (WitnessSystemData n N ι) ≤
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
  have hc := Fintype.card_le_of_injective (@witnessSystemCode n N ι)
    (witnessSystemCode_injective n N ι)
  have heq : Fintype.card (Fin 4 × (Fin n → Option (WitnessRelationSlot n N ι))) =
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, card_witnessRelationSlot, Nat.add_comm]
  rw [heq] at hc
  exact hc

end TwoPointCorrelations
end MWalksWitnessSystemCodes

section MWalksWitnessCodeBounds
namespace TwoPointCorrelations

lemma card_witnessSystemData_exp (n N : ℕ) (ι : Type*) [Fintype ι]
    (hlabels : Fintype.card ι ≤ N + 1) (hn : n ≤ N + 1) :
    (Fintype.card (WitnessSystemData n N ι) : ℝ) ≤
      Real.exp (Real.log 4 + (n : ℝ) * (Real.log 2 + 7 * Real.log (N + 1))) := by
  have hpoly : Fintype.card ι ^ 2 * n * (N + 1) ^ 4 ≤ (N + 1) ^ 7 := by
    calc
      _ ≤ (N + 1) ^ 2 * (N + 1) * (N + 1) ^ 4 := by gcongr
      _ = _ := by ring
  have h1 : 1 ≤ (N + 1) ^ 7 := one_le_pow₀ (by omega)
  have hcount := card_witnessSystemData_le n N ι
  have hmajor : Fintype.card (WitnessSystemData n N ι) ≤
      4 * (2 * (N + 1) ^ 7) ^ n := by
    apply hcount.trans
    gcongr
    omega
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have h7 : Real.exp (7 * Real.log ((N : ℝ) + 1)) = ((N : ℝ) + 1) ^ (7 : ℕ) := by
    simpa only [Nat.cast_ofNat, Real.exp_log hpos] using
      (Real.exp_nat_mul (Real.log ((N : ℝ) + 1)) 7)
  calc
    _ ≤ (4 : ℝ) * (2 * ((N : ℝ) + 1) ^ (7 : ℕ)) ^ n := by exact_mod_cast hmajor
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_nat_mul,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), h7]

theorem card_witnessSystemData_scale (n N : ℕ) (ι : Type*) [Fintype ι]
    (L : ℝ) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hlabels : Fintype.card ι ≤ N + 1) (hnN : n ≤ N + 1)
    (hn : (n : ℝ) ≤ 4 * L) (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessSystemData n N ι) : ℝ) ≤
      Real.exp (63 * L * (Real.log L) ^ 2) := by
  have hlog4 : Real.log 4 ≤ 3 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using ht
  have hm := mul_le_mul_of_nonneg_left
    (show Real.log 2 + 7 * Real.log ((N : ℝ) + 1) ≤ 15 * Real.log L by linarith)
    (show (0 : ℝ) ≤ n by positivity)
  have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ 15 * Real.log L by linarith)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 60 * L by positivity)
  have hsq : 1 ≤ L * (Real.log L) ^ 2 := by nlinarith [sq_nonneg (Real.log L)]
  apply (card_witnessSystemData_exp n N ι hlabels hnN).trans
  apply Real.exp_le_exp.mpr
  nlinarith

end TwoPointCorrelations
end MWalksWitnessCodeBounds

section MWalksWordSegments
namespace TwoPointCorrelations

open Finset

def wordStepDisplacement (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0

@[simp] lemma wordStepDisplacement_nil (h i : ℕ) : wordStepDisplacement h [] i = 0 := by
  simp [wordStepDisplacement]

@[simp] lemma wordStepDisplacement_cons_zero (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    wordStepDisplacement h (a :: w) 0 = a.displacement h := rfl

@[simp] lemma wordStepDisplacement_cons_succ (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    wordStepDisplacement h (a :: w) (i + 1) = wordStepDisplacement h w i := rfl

lemma wordDisplacement_take (h : ℕ) (w : List SignedStep) (n : ℕ) :
    wordDisplacement h (w.take n) = ∑ i ∈ range n, wordStepDisplacement h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp
      | cons a w =>
          rw [List.take_succ_cons, wordDisplacement_cons, Finset.sum_range_succ']
          simp only [wordStepDisplacement_cons_zero, wordStepDisplacement_cons_succ, ih]
          ring

def wordSlice (w : List SignedStep) (a b : ℕ) : List SignedStep := (w.drop a).take (b - a)

lemma wordSlice_length (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    (wordSlice w a b).length = b - a := by
  simp only [wordSlice, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

lemma wordSlice_split (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ wordSlice w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  simpa only [List.take_take, Nat.min_eq_left hab, List.drop_take, wordSlice] using h

lemma wordSlice_infix (w : List SignedStep) (a b : ℕ) : wordSlice w a b <:+: w := by
  refine ⟨w.take a, (w.drop a).drop (b - a), ?_⟩
  change (w.take a ++ (w.drop a).take (b - a)) ++ (w.drop a).drop (b - a) = w
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

lemma wordSlice_displacement (h : ℕ) (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    wordDisplacement h (wordSlice w a b) = intervalDisplacement (wordStepDisplacement h w) a b := by
  have hs := congrArg (wordDisplacement h) (wordSlice_split w hab)
  rw [wordDisplacement_append, wordDisplacement_take, wordDisplacement_take] at hs
  rw [intervalDisplacement_eq_sub _ hab]
  omega

lemma wordSlice_drop (w : List SignedStep) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (wordSlice w a b).drop (c - a) = wordSlice w c b := by
  simp only [wordSlice, List.drop_take, List.drop_drop]
  rw [show b - a - (c - a) = b - c by omega,
    show a + (c - a) = c by omega]

lemma tuplePrimeAt_slice (w : List SignedStep) (a b p i : ℕ) (hi : i < b - a) :
    TuplePrimeAt (wordSlice w a b) p i ↔ TuplePrimeAt w p (a + i) := by
  unfold TuplePrimeAt wordSlice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

lemma TuplePrimeAt.index_lt {w : List SignedStep} {p i : ℕ} (hp : TuplePrimeAt w p i) :
    i < w.length := by
  obtain ⟨_, a, ha, _⟩ := hp
  exact (List.getElem?_eq_some_iff.mp ha).1

lemma prohibitedInterval_forward_wordSlice (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) {a b : ℕ}
    (hb : b ≤ w.length)
    (hpro : ProhibitedInterval (TuplePrimeAt w) (wordStepDisplacement h w) id a b) :
    ForwardProhibited h s supply (wordSlice w a b) := by
  rcases hpro with ⟨hlenab, hinterval, p, hfirst, hlast, c, hac, hcb, hdiv⟩
  have hab : a ≤ b := by omega
  have hlength := wordSlice_length w hab hb
  refine ⟨by omega, by omega, ?_, (hchain.drop a).take (b - a), ?_, p, ?_, ?_,
    c - a, by omega, by omega, ?_⟩
  · intro t ht
    exact hsupply t ((wordSlice_infix w a b).subset ht)
  · intro q i j k hij hjk hk hqi hqk
    have hi : i < b - a := by omega
    have hj : j < b - a := by omega
    have hk' : k < b - a := by omega
    apply (tuplePrimeAt_slice w a b q j hj).mpr
    apply hinterval q (a + i) (a + j) (a + k) (by omega) (by omega) (by omega) (by omega)
    · exact (tuplePrimeAt_slice w a b q i hi).mp hqi
    · exact (tuplePrimeAt_slice w a b q k hk').mp hqk
  · simpa only [Nat.add_zero] using (tuplePrimeAt_slice w a b p 0 (by omega)).mpr hfirst
  · intro hp
    have hp' := (tuplePrimeAt_slice w a b p ((wordSlice w a b).length - 1) (by omega)).mp hp
    have heq : a + ((wordSlice w a b).length - 1) = b - 1 := by omega
    exact hlast (heq ▸ hp')
  · rw [wordSlice_drop w hac.le (by omega), wordSlice_displacement h w (by omega)]
    exact hdiv

theorem PositiveWord.avoids_prohibitedIntervals {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hlen : w.length ≤ s) (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ a b, b ≤ w.length → ¬ProhibitedInterval (TuplePrimeAt w) (wordStepDisplacement h w) id a b := by
  intro a b hb hpro
  have hword := prohibitedInterval_forward_wordSlice h s supply w hlen hsupply hchain hb hpro
  exact hw.not_prohibited_orientedInfix hsurvive (Or.inl (wordSlice_infix w a b)) hword

end TwoPointCorrelations
end MWalksWordSegments

end DyadicChowlaOai007
