import Conjectures.Erdos.EpsOai007WordwiseTrace.WeightedCounts

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksManyUnlitNumericalWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def largeUnlitCatalog {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) :
    Finset (Σ _w : Fin R → SignedStep, Finset (Fin R × Fin J)) :=
  F.sigma (fun w => (nonsingletonSlots (label w)).powerset.filter
    (fun U => L ^ (1 / 50 : ℝ) < (U.card : ℝ)))

noncomputable def designationExtra {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) : ℕ :=
  ∑ a ∈ nonsingletonLabels label,
    extraReciprocalExponent (litOccurrences label (designationLit U) a).card
      (unlitOccurrences label (designationLit U) a).card

lemma twice_designationExtra {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) :
    U.card ≤ 2 * designationExtra label U :=
  designation_card_le_twice_extra label U hU

theorem eventually_many_unlit_numerical_words (C Couter Csingle : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Couter) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J T S : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ outer → outer ≤ Real.exp (Couter * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ a ∈ largeUnlitCatalog F label L,
        (crudeTraceWeight R S (fun i => (a.1 i).padding) L outer *
          ∏ p ∈ wordDivisorPrimeSupport (List.ofFn a.1), (p : ℝ)⁻¹) *
            (H⁻¹) ^ designationExtra (label a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  let K := Couter + Csingle + 408 + 14 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_many_unlit_finsets K hK] with L hL hlog hdecay
  intro R J T S ι _ _ P Q F label outer H hR hRscale hS hextpos hext hslots hT hRpoly
    hP hQ hactual ht hq htP hqQ hd hpad hH
  let weight (w : Fin R → SignedStep) :=
    crudeTraceWeight R S (fun i => (w i).padding) L outer *
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹
  have hw (w : Fin R → SignedStep) : 0 ≤ weight w := by
    exact mul_nonneg
      (crudeTraceWeight_nonneg R S _ L outer (by linarith) hextpos) (by positivity)
  apply hdecay _ (largeUnlitCatalog F label L) (fun a => designationExtra (label a.1) a.2)
    H (fun a => weight a.1) (fun a _ => hw a.1) ?_ ?_ hH
  · apply (designation_catalog_weight F _ weight hw).trans
    have hbound := crude_trace_catalog_exp_bound R T (S + R * J) P Q F L C Couter Csingle
      outer hR hL hlog hRscale hC hCe hS hext hslots hT hRpoly hP hQ
      hactual ht hq htP hqQ hd hpad
    convert hbound using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp [weight, crudeTraceWeight]
    simp only [Fintype.card_prod, Fintype.card_fin, pow_add]
    ring
  · intro a ha
    have ha' := (mem_sigma.mp ha).2
    obtain ⟨hU, hlarge⟩ := mem_filter.mp ha'
    have hsub := mem_powerset.mp hU
    have he := twice_designationExtra (label a.1) a.2 hsub
    have he' : (a.2.card : ℝ) ≤ 2 * designationExtra (label a.1) a.2 := by exact_mod_cast he
    exact hlarge.le.trans he'

end TwoPointCorrelations
end MWalksManyUnlitNumericalWords

section MWalksProhibitedDensity
namespace TwoPointCorrelations

open Finset
open scoped Classical

structure ProhibitedPrimeFamily (h J M : ℕ) where
  P : Finset ℕ
  Q : Finset ℕ
  pairs : Finset (ℕ × ℕ)
  primeP : ∀ p ∈ P, p.Prime
  primeQ : ∀ p ∈ Q, p.Prime
  disjoint : Disjoint P Q
  excluded : ∀ p ∈ P, ¬p ∣ h
  tuple_squarefree : ∀ dq ∈ pairs, Squarefree dq.1
  padding_squarefree : ∀ dq ∈ pairs, Squarefree dq.2
  tuple_card : ∀ dq ∈ pairs, dq.1.primeFactors.card = J
  padding_card : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M
  tuple_pool : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P
  padding_pool : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q

namespace ProhibitedPrimeFamily

variable {h J M : ℕ} (F : ProhibitedPrimeFamily h J M)

lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp

lemma whole_squarefree (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)

lemma support_subset (s : ℕ) (c : ProhibitedCatalog F.pairs h s) :
    wordDivisorPrimeSupport (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hdq := c.property.1.2.2.1 a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hpa
  rcases hpa with hpa | hpa
  · exact mem_union_right _ (F.padding_pool _ hdq hpa)
  · exact mem_union_left _ (F.tuple_pool _ hdq hpa)

noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => uniformResidueLaw B p.val (F.prime p).pos (hB _ p.property))

end ProhibitedPrimeFamily

open Filter

end TwoPointCorrelations
end MWalksProhibitedDensity

section MBoundsPrimeResidueLift
namespace TwoPointCorrelations.ProhibitedPrimeFamily

open Finset
open scoped Classical

theorem exists_residue_origin {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : ℤ, ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply exists_common_integer_residue (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))

noncomputable def residueOrigin {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℤ :=
  (data.exists_residue_origin x).choose

lemma residueOrigin_spec {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (data.residueOrigin x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.exists_residue_origin x).choose_spec p

lemma residueOrigin_divisibility {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : ℤ) :
    (p.val : ℤ) ∣ data.residueOrigin x + offset ↔
      (p.val : ℤ) ∣ (x p).val + offset := by
  exact (residue_offset_divisibility _ _ _ (data.residueOrigin_spec x p)).trans
    (residue_offset_divisibility ((x p).val : ZMod p.val) ((x p).val : ℤ) offset
      (by simp)).symm

noncomputable def residueValue {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (f : ℤ → ℝ) (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ := f (data.residueOrigin x)

theorem residueValue_independent_tuple {h J M B : ℕ} {τ : Type*} [Fintype τ]
    (data : ProhibitedPrimeFamily h J M) (label : τ → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue f x = data.residueValue f y := by
  apply hf
  intro q hq
  let p : ↥(data.P ∪ data.Q) := ⟨q, mem_union_right _ hq⟩
  have hp : p ∉ univ.image label := by
    intro hp
    exact disjoint_left.mp data.disjoint (hlabel p hp) hq
  rw [data.residueOrigin_spec x p, data.residueOrigin_spec y p, hxy p hp]

end TwoPointCorrelations.ProhibitedPrimeFamily
end MBoundsPrimeResidueLift

section MBoundsResidueLawUniform
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniformResidue_product_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (F : (∀ i, ZMod (p i)) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => F (fun i => (x i).val)) = uniformAverage F := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  rw [μ.average_fibers (fun x i => ((x i).val : ZMod (p i))) F]
  have hprob (y : ∀ i, ZMod (p i)) :
      μ.probability (fun x => (fun i => ((x i).val : ZMod (p i))) = y) =
        ∏ i, (p i : ℝ)⁻¹ := by
    have he : (fun x : ι → Fin B => (fun i => ((x i).val : ZMod (p i))) = y) =
        (fun x => ∀ i, ((x i).val : ZMod (p i)) = y i) := by
      funext x
      exact propext funext_iff
    rw [he]
    dsimp only [μ]
    rw [FiniteLaw.independent_probability_all
      (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
      (fun i (x : Fin B) => (x.val : ZMod (p i)) = y i)]
    apply prod_congr rfl
    intro i _
    exact uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i) (y i)
  simp only [hprob, uniformAverage, Fintype.card_pi, ZMod.card, Nat.cast_prod,
    div_eq_mul_inv, ← prod_inv_distrib, ← mul_sum]
  ring

end TwoPointCorrelations
end MBoundsResidueLawUniform

section MBoundsResidueRestriction
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma independent_average_reindex {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : ι ≃ κ) (μ : κ → FiniteLaw A) (f : (κ → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i => μ (e i))).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent μ).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent μ).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, (μ k).weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, (μ (e i)).weight (x i)) * f (fun k => x (e.symm k))
      congr 1
      simpa only [e.apply_symm_apply] using
        e.symm.prod_comp (fun i => (μ (e i)).weight (x i))

lemma independent_average_restrict {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype A]
    (μ : ι → FiniteLaw A) (S : Finset ι) (f : (S → A) → ℝ) :
    (independent μ).average (fun x => f (fun i : S => x i)) =
      (independent (fun i : S => μ i)).average f := by
  rw [independent_average_split μ S]
  simp only [joinCoordinates_mem, average_const]

end FiniteLaw

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsResidueRestriction

section MBoundsPrimeCoordinates
namespace TwoPointCorrelations

open Finset
open scoped Classical

local instance canonicalPrime_neZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨(primeResidueModuli_prime _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩

lemma ProhibitedPrimeFamily.residue_average_canonical {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ i, ZMod (primeResidueModuli (data.P ∪ data.Q) i)) → ℝ) :
    (data.residueLaw B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      uniformAverage F := by
  unfold ProhibitedPrimeFamily.residueLaw
  rw [FiniteLaw.independent_average_reindex (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact uniformResidue_product_average B (primeResidueModuli (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F

lemma ProhibitedPrimeFamily.canonical_origin {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    (fun i => (data.residueOrigin x : ZMod (primeResidueModuli (data.P ∪ data.Q) i))) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (primeResidueModuli (data.P ∪ data.Q) i))) := by
  funext i
  exact data.residueOrigin_spec x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)

end TwoPointCorrelations
end MBoundsPrimeCoordinates

section MWalksProhibitedWordCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def prohibitedWordKeepCircuit (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    AC0Circuit n :=
  AC0Circuit.conjunction (fun r => ((prohibitedCircuit pairs h s).negate).relabel (index r))

lemma prohibitedWordKeepCircuit_eval (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (site : Fin R → ℤ) (x : BooleanCube n)
    (hx : ∀ r i, x (index r i) = prohibitedInputAt pairs h s (site r) i) :
    (prohibitedWordKeepCircuit pairs h s index).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ pairs) (site r) := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_eval]
  apply forall_congr'
  intro r
  rw [AC0Circuit.relabel_eval, AC0Circuit.negate_eval]
  have hb : (fun i => x (index r i)) = prohibitedInputAt pairs h s (site r) := funext (hx r)
  rw [hb, ne_eq, prohibitedCircuit_correct pairs h s (site r) hsq]

lemma prohibitedWordKeepCircuit_depth (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth (d := 2)
  intro r
  exact (AC0Circuit.relabel_depth _ _).trans
    ((AC0Circuit.negate_depth _).le.trans (prohibitedCircuit_depth pairs h s))

lemma prohibitedWordKeepCircuit_size (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).size ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r : Fin R, (prohibitedCircuit pairs h s).size := by
      apply sum_le_sum
      intro r _
      exact (AC0Circuit.relabel_size _ _).trans (AC0Circuit.negate_size _).le
    _ = _ := by simp

lemma prohibitedWordKeepCircuit_size_budget (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (L : ℝ) (hL : 110 ≤ L) (hR : (R : ℝ) ≤ 4 * L) (hs : (s : ℝ) ≤ L)
    (hM : (M : ℝ) ≤ L ^ 2) (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hb := prohibitedCircuit_size_quadratic pairs h s M L hL hs hM hpairs hcap
  have hn : (0 : ℝ) ≤ (prohibitedCircuit pairs h s).size := Nat.cast_nonneg _
  have hraw : ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
    exact_mod_cast prohibitedWordKeepCircuit_size pairs h s index
  have hE : (1 : ℝ) ≤ Real.exp (104 * L ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h5 : (5 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLp : 0 ≤ L := by linarith
  calc
    _ ≤ 1 + 4 * L * Real.exp (104 * L ^ 2) := by
      apply hraw.trans
      gcongr
    _ ≤ 5 * Real.exp L * Real.exp (104 * L ^ 2) := by nlinarith [Real.exp_pos L]
    _ ≤ Real.exp L * Real.exp L * Real.exp (104 * L ^ 2) := by gcongr
    _ = Real.exp (104 * L ^ 2 + 2 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (105 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 105 by linarith) (sq_nonneg L)]

lemma ProhibitedPrimeFamily.prohibited_input_mem {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : ProhibitedInputs data.pairs h s) : i.2.2.val ∈ data.P ∪ data.Q := by
  apply data.support_subset s i.1
  apply mem_biUnion.mpr
  refine ⟨(decodeStepWord i.1.val).get i.2.1, ?_, i.2.2.property⟩
  exact List.mem_toFinset.mpr (List.get_mem _ _)

noncomputable def ProhibitedPrimeFamily.prohibitedLiteral {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    ↥(data.P ∪ data.Q) × ℤ :=
  let v := (prohibitedInputIndex data.pairs h s).symm i
  (⟨v.2.2.val, data.prohibited_input_mem s v⟩,
    wordDisplacement h ((decodeStepWord v.1.val).take v.2.1.val))

end TwoPointCorrelations
end MWalksProhibitedWordCircuit

section MWalksTupleColumnWords
namespace TwoPointCorrelations

open Finset
open scoped Classical

private def cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma cyclicIndex_val {R : ℕ} (hR : 0 < R) (t : Fin R) :
    cyclicIndex R hR t.val = t := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt t.isLt

def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val

def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)

noncomputable def tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val

lemma tupleColumnPattern_label {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).label i.val = w j i := by
  simp only [tupleColumnPattern, cyclicIndex_val]

lemma columnTuple_split {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) (j : Fin J) :
    (w j i).val * (∏ l ∈ univ.erase j, (w l i).val) = columnTuple w i := by
  exact mul_prod_erase univ (fun l => (w l i).val) (mem_univ j)

lemma tupleColumnPattern_step {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).step Subtype.val i.val =
      ⟨forward i, columnTuple w i, padding i⟩ := by
  simp only [ColumnWordPattern.step, tupleColumnPattern, cyclicIndex_val, columnTuple_split]

lemma tupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    (tupleColumnPattern w hR forward padding j).word Subtype.val =
      columnTupleWord w forward padding := by
  unfold ColumnWordPattern.word columnTupleWord
  congr 1
  funext i
  exact tupleColumnPattern_step w hR forward padding j i

lemma tupleColumnPattern_not_dvd_other {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (hprime : ∀ l, ∀ p ∈ P l, p.Prime) (hdisjoint : ∀ l, l ≠ j → Disjoint (P j) (P l)) :
    ∀ p : P j, ∀ t < R,
      ¬p.val ∣ (tupleColumnPattern w hR forward padding j).otherColumns t := by
  intro p t _ hdiv
  have hp := hprime j p.val p.property
  change p.val ∣ ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val at hdiv
  have hex := (hp.prime.dvd_finsetProd_iff (S := univ.erase j) (fun l => (w l (cyclicIndex R hR t)).val)).mp hdiv
  obtain ⟨l, hl, hpl⟩ := hex
  have hlne := (mem_erase.mp hl).1
  have hq : (w l (cyclicIndex R hR t)).val = p.val :=
    ((Nat.prime_dvd_prime_iff_eq hp (hprime l _ (w l _).property)).mp hpl).symm
  exact (disjoint_left.mp (hdisjoint l hlne)) p.property (hq ▸ (w l _).property)

end TwoPointCorrelations
end MWalksTupleColumnWords

section MBoundsActualPaddingProduct
namespace TwoPointCorrelations

open Finset

theorem paddingWordWeight_eq_prod_sites (Q : Finset ℕ)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) (site : Fin (m + 1) → ℤ)
    (hzero : site 0 = n)
    (hstep : ∀ t : Fin m, site t.succ = next (i + t.val) (site t.castSucc) (q t).val) :
    paddingWordWeight Q weight next i n q =
      ∏ t : Fin m, weight (i + t.val) (site t.castSucc) (q t).val := by
  induction m generalizing i n with
  | zero => simp [paddingWordWeight]
  | succ m ih =>
      rw [paddingWordWeight, Fin.prod_univ_succ]
      have hz : site (Fin.succ 0) = next i n (q 0).val := by
        simpa only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero] using hstep 0
      have hs : ∀ t : Fin m, (fun u : Fin (m + 1) => site u.succ) t.succ =
          next (i + 1 + t.val) ((fun u : Fin (m + 1) => site u.succ) t.castSucc)
            ((Fin.tail q) t).val := by
        intro t
        simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
          Fin.succ_castSucc, Fin.tail] using hstep t.succ
      rw [ih (i + 1) _ (Fin.tail q) (fun u => site u.succ) hz hs]
      simp only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero]
      congr 1
      apply prod_congr rfl
      intro t _
      simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
        Fin.succ_castSucc, Fin.tail]

lemma wordDisplacement_take_succ (h : ℕ) (word : List SignedStep) (t : ℕ) :
    wordDisplacement h (word.take (t + 1)) =
      wordDisplacement h (word.take t) + wordStepDisplacement h word t := by
  simp only [wordDisplacement_take, sum_range_succ]

theorem paddingWordWeight_eq_departure_product {Q : Finset ℕ} {m : ℕ}
    (h : ℕ) (step : Fin m → SignedStep) (q : Fin m → Q)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ) (n : ℤ)
    (hnext : ∀ t : Fin m, ∀ z, next t.val z (q t).val = z + (step t).displacement h) :
    paddingWordWeight Q weight next 0 n q =
      ∏ t : Fin m, weight t.val
        (n + wordDisplacement h ((List.ofFn step).take t.val)) (q t).val := by
  let site (t : Fin (m + 1)) := n + wordDisplacement h ((List.ofFn step).take t.val)
  have hz : site 0 = n := by simp [site]
  have hs (t : Fin m) : site t.succ = next (0 + t.val) (site t.castSucc) (q t).val := by
    rw [Nat.zero_add, hnext]
    simp only [site, Fin.val_succ, Fin.val_castSucc, wordDisplacement_take_succ]
    have ht : wordStepDisplacement h (List.ofFn step) t.val = (step t).displacement h := by
      simp only [wordStepDisplacement, List.getElem?_ofFn, t.isLt, dite_true, Fin.eta,
        Option.map_some, Option.getD_some]
    rw [ht, add_assoc]
  simpa only [Nat.zero_add, site, Fin.val_castSucc] using
    paddingWordWeight_eq_prod_sites Q weight next 0 n q site hz hs

theorem retainedColumnPaddingWeight_eq_departure_product {J k : ℕ}
    {P : Fin J → Finset ℕ} (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (h : ℕ) (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P)
    (forward : Fin (2 * k) → Bool) (q : Fin (2 * k) → Q)
    (hnext : ∀ i : Fin (2 * k), ∀ z, next w i.val z (q i).val =
      z + (SignedStep.mk (forward i) (columnTuple w i) (q i).val).displacement h) :
    retainedColumnPaddingWeight Q u eligible g L K extra next n w q =
      ∏ i : Fin (2 * k), retainedPaddingAtom Q u (eligible w i.val) g L K (extra w i.val)
        (n + wordDisplacement h ((columnTupleWord w forward (fun i => (q i).val)).take i.val))
        (q i).val := by
  exact paddingWordWeight_eq_departure_product h
    (fun i => SignedStep.mk (forward i) (columnTuple w i) (q i).val) q
    (fun i z r => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) z r)
    (next w) n hnext

end TwoPointCorrelations
end MBoundsActualPaddingProduct

section MWalksClosedWordPadding
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def retainedEdgeDeparture (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (t : SignedStep) (n : ℤ) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (n + t.displacement h)
  then L * u t.padding / (g n) ^ 2 else 0

lemma retainedEdgeDeparture_nonneg (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    0 ≤ retainedEdgeDeparture Q u eligible g L K extra h t n := by
  unfold retainedEdgeDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (hu _)) (sq_nonneg _)
  · exact le_rfl

lemma retainedEdgeDeparture_le_atom (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    retainedEdgeDeparture Q u eligible g L K extra h t n ≤
      retainedPaddingAtom Q u (eligible t) g L K (extra t) n t.padding := by
  unfold retainedEdgeDeparture
  split_ifs with ht
  · have hs : eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
        integerEdgeKeep Q u (eligible t) g L K (extra t) n :=
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    simp only [retainedPaddingAtom, ite_eq_left hs, le_refl]
  · exact retainedPaddingAtom_nonneg Q u (eligible t) g L K (extra t) n t.padding hL (hu _)

theorem closed_signed_word_factorization (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (center : SignedStep → ℤ → ℝ)
    (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ) (n : ℤ) (word : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : ℕ)) = center t z)
    (hclosed : wordDisplacement h word = 0) :
    scalarWalkProduct h (fun t x =>
      signedIntegerWeight Q u (eligible t) g (center t) L K (extra t) h t x) n word =
      scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n word *
        scalarWalkProduct h center n word := by
  rw [signedIntegerWeight_closed_normalize Q u eligible g center L K extra h n word
    hg hperiod hclosed]
  rw [← scalarWalkProduct_mul]
  apply scalarWalkProduct_congr
  intro t x
  unfold retainedEdgeDeparture
  split_ifs <;> ring

lemma scalarWalkProduct_nonneg (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hw : ∀ t n, 0 ≤ weight t n) (n : ℤ) (word : List SignedStep) :
    0 ≤ scalarWalkProduct h weight n word := by
  induction word generalizing n with
  | nil => exact zero_le_one
  | cons t word ih => exact mul_nonneg (hw t n) (ih _)

theorem scalarWalkProduct_ofFn {m : ℕ} (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (step : Fin m → SignedStep) (n : ℤ) :
    scalarWalkProduct h weight n (List.ofFn step) =
      ∏ i : Fin m, weight (step i) (n + wordDisplacement h ((List.ofFn step).take i.val)) := by
  induction m generalizing n with
  | zero => simp [scalarWalkProduct]
  | succ m ih =>
      rw [List.ofFn_succ, scalarWalkProduct, ih, Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.take_zero, wordDisplacement_nil, add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      simp only [Fin.val_succ, List.take_succ_cons, wordDisplacement_cons, add_assoc]

end TwoPointCorrelations
end MWalksClosedWordPadding

section MWalksTupleColumnCover
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def ColumnLowRank {α : Type*} [Fintype α] [DecidableEq α]
    (w : ColumnWordPattern α) (hn : 0 < w.length) (h : ℕ)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)

theorem tuple_column_array_cover {J R : ℕ} (P : Fin J → Finset ℕ)
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {h s r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hlit : ∀ i ∈ perfect, ((padding i : ℤ) * columnTuple w i) ∣
      x + wordDisplacement h ((columnTupleWord w forward padding).take i.val))
    (heligible : ∀ a ∈ columnTupleWord w forward padding, supply a.tuple a.padding)
    (hq : ∀ a ∈ columnTupleWord w forward padding, 0 < a.padding)
    (hsq : ∀ a ∈ columnTupleWord w forward padding, Squarefree a.tuple)
    (hcard : ∀ a ∈ columnTupleWord w forward padding, a.tuple.primeFactors.card = J)
    (hleft : ((columnTupleWord w forward padding).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ((columnTupleWord w forward padding).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (columnTupleWord w forward padding) p j →
      ¬p ∣ h ∧ ∀ a ∈ columnTupleWord w forward padding, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (columnTupleWord w forward padding) y →
      ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hRL : (R : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ j, ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r) :
    ∃ code : BudgetColumnArrayCode J (2 * R) L,
      ∀ j i l, decodeBudgetColumnArray (show R ≤ 2 * R by omega) code j i l =
        decide (w j i = w j l) := by
  have hcol : ∀ j, ∃ code : BudgetColumnCode (2 * R) L,
      decodeBudgetColumnPattern (show R ≤ 2 * R by omega) code =
        fun i l => decide (w j i = w j l) := by
    intro j
    let c := tupleColumnPattern w hR forward padding j
    have he : c.word Subtype.val = columnTupleWord w forward padding :=
      tupleColumnPattern_word w hR forward padding j
    have hv : Function.Injective (Subtype.val : P j → ℕ) := Subtype.val_injective
    have hp : ∀ p : P j, p.val.Prime := fun p => hprime j _ p.property
    have ho := tupleColumnPattern_not_dvd_other w hR forward padding j hprime (hdisjoint j)
    have ht : ∀ i ∈ perfect, (c.step Subtype.val i.val).divisor ∣
        x + wordDisplacement h ((c.word Subtype.val).take i.val) := by
      intro i hi
      rw [he, tupleColumnPattern_step]
      exact hlit i hi
    obtain ⟨code, hc⟩ := c.numerical_column_in_universe hR Subtype.val hv hp ho hh hs
      perfect cut ht (by simpa only [he] using heligible)
      (by simpa only [he] using hq) (by simpa only [he] using hsq)
      (by simpa only [he] using hcard) (by simpa only [he] using hleft)
      (by simpa only [he] using hright) (by simpa only [he] using hsupport)
      (by simpa only [he] using hsurvive) L hL hRL hsL hrL hI (hno j)
    refine ⟨code, hc.trans ?_⟩
    funext i l
    exact congrArg₂ (fun a b : P j => decide (a = b))
      (tupleColumnPattern_label w hR forward padding j i)
      (tupleColumnPattern_label w hR forward padding j l)
  obtain ⟨code, hc⟩ := budget_column_array_cover (show R ≤ 2 * R by omega)
    (fun j i l => decide (w j i = w j l)) hcol
  exact ⟨code, fun j i l => congrFun (congrFun (congrFun hc j) i) l⟩

end TwoPointCorrelations
end MWalksTupleColumnCover

section MWalksTupleColumnResampling
namespace TwoPointCorrelations

open Finset
open scoped Classical

private def wordPosition (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma wordPosition_val {R : ℕ} (hR : 0 < R) (i : Fin R) :
    wordPosition R hR i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

noncomputable def resampledTupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    ColumnWordPattern (patternClasses (w j)) where
  length := R
  label t := patternCoordinate (w j) (wordPosition R hR t)
  forward t := forward (wordPosition R hR t)
  padding t := padding (wordPosition R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (wordPosition R hR t)).val

lemma resampledTupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (x : patternClasses (w j) → P j) :
    (resampledTupleColumnPattern w hR forward padding j).word (fun c => (x c).val) =
      columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding := by
  change List.ofFn (fun i : Fin R =>
    (resampledTupleColumnPattern w hR forward padding j).step (fun c => (x c).val) i.val) =
      List.ofFn (fun i : Fin R =>
        (⟨forward i, columnTuple (Function.update w j (patternResample (w j) x)) i, padding i⟩ : SignedStep))
  congr 1
  funext i
  simp only [ColumnWordPattern.step, resampledTupleColumnPattern, wordPosition_val]
  congr 1
  rw [← columnTuple_split _ i j]
  congr 1
  · simp [patternResample]
  · apply prod_congr rfl
    intro l hl
    simp only [Function.update_of_ne (mem_erase.mp hl).1]

theorem tuple_column_high_rank_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j))
    (hl : ∀ i, left i ≤ R) (hr : ∀ i, right i ≤ R)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (left i)))
    (hrit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (right i))) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hresample := same_pattern_resampled_sum (w j) F
    (fun p : P j => (p.val : ℝ)⁻¹) (fun p => by positivity)
    (fun v => if v ∈ F then 1 else 0) (fun v => by split_ifs <;> positivity) hpattern
  have hrank := (resampledTupleColumnPattern w hR forward padding j).reciprocal_high_rank_bound
    h Q D B H (P j) hP hV hH hlo hbound
    (fun t _ => hq (wordPosition R hR t))
    (fun t _ => hd (wordPosition R hR t)) left right control hl hr hind base
    (fun x => patternResample (w j) x ∈ F)
    (by intro x hx i; rw [resampledTupleColumnPattern_word]; exact hlit x hx i)
    (by intro x hx i; rw [resampledTupleColumnPattern_word]; exact hrit x hx i)
  have hcard : Fintype.card (patternClasses (w j)) = (univ.image (w j)).card :=
    Fintype.card_coe _
  rw [hcard] at hrank
  calc
    _ ≤ ∑ x : patternClasses (w j) → P j,
        if patternResample (w j) x ∈ F then ∏ c, ((x c).val : ℝ)⁻¹ else 0 := by
      simpa [mul_ite] using hresample
    _ ≤ _ := by
      convert hrank using 1
      · apply sum_congr rfl
        intro x _
        split_ifs <;> rfl
      · rfl

end TwoPointCorrelations
end MWalksTupleColumnResampling

section MBoundsObservedColumnRank
namespace TwoPointCorrelations

open scoped Classical

lemma resampledTupleColumnPattern_label_map {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    Subtype.val ∘ (resampledTupleColumnPattern w hR forward padding j).label =
      (tupleColumnPattern w hR forward padding j).label := rfl

lemma resampledTupleColumnPattern_coefficient {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ) :
    (resampledTupleColumnPattern w hR forward padding j).coefficient h =
      (tupleColumnPattern w hR forward padding j).coefficient h := rfl

theorem tuple_column_observed_rank_iff {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j)) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (P j) (control i).val)) := by
  have he := selected_rank_rename_iff
    (Subtype.val : patternClasses (w j) → P j) Subtype.val_injective
    (resampledTupleColumnPattern w hR forward padding j).label
    (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
    left right control
  simpa only [resampledTupleColumnPattern_label_map,
    resampledTupleColumnPattern_coefficient] using he

end TwoPointCorrelations
end MBoundsObservedColumnRank

section MWalksTupleOccurrences
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma tupleSlotLabel_occurrences {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (j : Fin J) (p : P j) :
    (labelOccurrences (tupleSlotLabel w) ⟨j, p⟩).card = (labelOccurrences (w j) p).card := by
  have he : labelOccurrences (tupleSlotLabel w) ⟨j, p⟩ =
      (labelOccurrences (w j) p).image (fun i => (i, j)) := by
    ext t
    rcases t with ⟨i, l⟩
    by_cases hl : l = j
    · subst l
      simp [labelOccurrences, tupleSlotLabel]
    · have hn : tupleSlotLabel w (i, l) ≠ ⟨j, p⟩ := by
        intro h
        exact hl (congrArg Sigma.fst h)
      simp [labelOccurrences, hn, Ne.symm hl]
  rw [he, card_image_of_injective]
  exact fun a b h => congrArg Prod.fst h

lemma tupleSlotLabel_singletons {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    (singletonLabels (tupleSlotLabel w)).card = columnSingletonCount w := by
  simp only [singletonLabels, card_filter, Fintype.sum_sigma,
    tupleSlotLabel_occurrences, columnSingletonCount]

end TwoPointCorrelations
end MWalksTupleOccurrences

section MWalksTuplePerfectRows
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) : Finset (Fin R) :=
  ((singletonSlots label ∪ U).image Prod.fst)ᶜ

theorem perfectRows_lit {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J))
    (i : Fin R) (hi : i ∈ perfectRows label U) (j : Fin J) :
    (i, j) ∈ nonsingletonSlots label \ U := by
  have hnot : (i, j) ∉ singletonSlots label ∪ U := by
    intro h
    exact (mem_compl.mp hi) (mem_image.mpr ⟨(i, j), h, rfl⟩)
  have hs : label (i, j) ∉ singletonLabels label := by
    intro h
    exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hp : 0 < (labelOccurrences label (label (i, j))).card :=
    card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [singletonLabels, nonsingletonLabels, mem_filter, mem_univ, true_and] at hs ⊢
    omega
  · exact fun hu => hnot (mem_union_right _ hu)

theorem perfectRows_imperfect_le {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    imperfectColumnCount ((perfectRows label U).erase cut) ≤
      (singletonLabels label).card + U.card + 1 := by
  apply (imperfectColumnCount_erase_le _ _).trans
  apply Nat.add_le_add_right
  rw [imperfectColumnCount_eq_card_compl, perfectRows, compl_compl]
  exact (card_image_le.trans (card_union_le _ _)).trans_eq
    (congrArg (· + U.card) (singleton_slot_count label))

theorem tuple_perfectRows_imperfect_le {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    imperfectColumnCount ((perfectRows (tupleSlotLabel w) U).erase cut) ≤
      columnSingletonCount w + U.card + 1 := by
  simpa only [tupleSlotLabel_singletons] using
    perfectRows_imperfect_le (tupleSlotLabel w) U cut

theorem eventually_tuple_perfectRows_budget :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (J R : ℕ) (P : Fin J → Finset ℕ)
      (w : ColumnPrimeAssignment J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R),
      (columnSingletonCount w : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (U.card : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (imperfectColumnCount ((perfectRows (tupleSlotLabel w) U).erase cut) : ℝ) ≤
        2 * L ^ (1 / 4 : ℝ) := by
  filter_upwards [eventually_imperfect_with_cut_bound] with L hL
  intro J R P w U cut hS hU
  exact hL _ _ _ (tuple_perfectRows_imperfect_le w U cut) hS hU

end TwoPointCorrelations
end MWalksTuplePerfectRows

section MBoundsAmbientLitOrigin
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem ambient_lit_common_origin {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfectRows label U, ∀ j, (p (label (i, j)) : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := lit_consistency_common_origin B p hprime hinj hpB
    (nonsingletonSlots label \ U) label (fun t => offset t.1) base hL
  exact ⟨n, fun i hi j => hn (i, j) (perfectRows_lit label U i hi j)⟩

theorem ambient_tuple_lit_origin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : perfect ⊆ perfectRows label U)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfect, ∀ j, ((w j i).val : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := ambient_lit_common_origin B p hprime hinj hpB label U offset base hL
  refine ⟨n, ?_⟩
  intro i hi j
  simpa only [hlabel] using hn i (hperfect hi) j

end TwoPointCorrelations
end MBoundsAmbientLitOrigin

section MWalksTupleLitOrigins
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem ambient_tuple_lit_origins {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (F : Finset α)
    (w : α → ColumnPrimeAssignment J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : α → Fin R × Fin J → ι)
    (hlabel : ∀ a ∈ F, ∀ i j, p (label a (i, j)) = (w a j i).val)
    (U : Finset (Fin R × Fin J)) (offset : α → Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : ∀ a ∈ F, perfect ⊆ perfectRows (label a) U)
    (hL : ∀ a ∈ F, LitConsistent (nonsingletonSlots (label a) \ U) (label a)
      (fun t => forcedResidue B (p (label a t)) (hprime _).pos (hpB _) (offset a t.1))) :
    ∃ origin : α → ℤ, ∀ a ∈ F, ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ origin a + offset a i := by
  have he (a : α) : ∃ n : ℤ, a ∈ F → ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ n + offset a i := by
    by_cases ha : a ∈ F
    · obtain ⟨n, hn⟩ := ambient_tuple_lit_origin (w a) B p hprime hinj hpB (label a)
        (hlabel a ha) U (offset a) base perfect (hperfect a ha) (hL a ha)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose origin horigin using he
  exact ⟨origin, horigin⟩

end TwoPointCorrelations
end MWalksTupleLitOrigins

section MWalksTuplePrimeArithmetic
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma selectedPrimeValues_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj

lemma columnTuple_primeFactors {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact familyTuple_primeFactors (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (selectedPrimeValues_injective (fun j => w j i) hdisjoint)

lemma columnTuple_squarefree {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (selectedPrimeValues_injective (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree

theorem primeTuple_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun x : (j : Fin J) → P j => ∏ j, (x j).val) := by
  intro x y he
  change (∏ j, (x j).val) = (∏ j, (y j).val) at he
  funext j
  apply Subtype.ext
  have hp := hprime j _ (x j).property
  have hd : (x j).val ∣ ∏ l, (y l).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun l => (x l).val) (mem_univ j)
  obtain ⟨l, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun l => (y l).val)).mp hd
  have hv : (x j).val = (y l).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime l _ (y l).property)).mp hdiv
  have hjl : j = l := by
    by_contra hne
    exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne)))
      (x j).property (hv.symm ▸ (y l).property)
  subst l
  exact hv

end TwoPointCorrelations
end MWalksTuplePrimeArithmetic

section MWalksTupleRankWitness
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ColumnWordPattern.finite_departure {α : Type*} [Fintype α]
    (w : ColumnWordPattern α) (hn : 0 < w.length) (h n : ℕ) (hn' : n ≤ w.length) :
    formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) n =
      formalDeparture w.label (fun t => (w.coefficient h t : ℝ)) n := by
  unfold formalDeparture
  apply sum_congr rfl
  intro t ht
  have htl : t < w.length := (mem_range.mp ht).trans_le hn'
  simp only [columnNatLabel, dite_eq_left htl]

theorem tuple_selected_pairs_observed {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (tupleColumnPattern w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => (tupleColumnPattern w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (tupleColumnPattern w hR forward padding j).label i.val) hR)
        (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.1.val.val -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.2.val.val)
      (fun p : S => Pi.basisFun ℝ (patternClasses (w j))
        (patternCoordinate (w j) p.val.val.2.1.val))) := by
  apply (tuple_column_observed_rank_iff w hR forward padding j h
    (fun p : S => p.val.val.2.1.val.val) (fun p : S => p.val.val.2.2.val.val)
    (fun p : S => patternCoordinate (w j) p.val.val.2.1.val)).mpr
  have hs := selected_label_pairs_independent _ _ S hind
  convert hs using 1
  funext z
  rcases z with p | p
  · simp only [Sum.elim_inl]
    exact congrArg₂ (· - ·)
      (ColumnWordPattern.finite_departure (tupleColumnPattern w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.1.val.isLt)).symm
      (ColumnWordPattern.finite_departure (tupleColumnPattern w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.2.val.isLt)).symm
  · simp only [Sum.elim_inr]
    congr 1
    exact (tupleColumnPattern_label w hR forward padding j p.val.val.2.1.val).symm.trans
      p.val.property.1

theorem tuple_selected_pairs_reciprocal_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (tupleColumnPattern w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => (tupleColumnPattern w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (tupleColumnPattern w hR forward padding j).label i.val) hR)
        (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (patternCoordinate (w j) i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ S.card) := by
  have hs := tuple_selected_pairs_observed w hR forward padding j h perfect cut S hind
  have hb := tuple_column_high_rank_sum (ρ := S) w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd
    (fun p => p.val.val.2.1.val.val) (fun p => p.val.val.2.2.val.val)
    (fun p => patternCoordinate (w j) p.val.val.2.1.val)
    (fun p => Nat.le_of_lt p.val.val.2.1.val.isLt)
    (fun p => Nat.le_of_lt p.val.val.2.2.val.isLt) hs base
    (fun x hx p => hlit x hx _ (mem_erase.mp p.val.val.2.1.property).2) ?_
  · simpa only [Fintype.card_coe] using hb
  · intro x hx p
    have hew : w j p.val.val.2.1.val = w j p.val.val.2.2.val :=
      (tupleColumnPattern_label w hR forward padding j _).symm.trans
        ((p.val.property.1.trans p.val.property.2.symm).trans
          (tupleColumnPattern_label w hR forward padding j _))
    have hec : patternCoordinate (w j) p.val.val.2.1.val =
        patternCoordinate (w j) p.val.val.2.2.val := Subtype.ext hew
    rw [hec]
    exact hlit x hx _ (mem_erase.mp p.val.val.2.2.property).2

theorem tuple_not_low_rank_reciprocal_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R) (r : ℕ)
    (hrank : ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (patternCoordinate (w j) i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  simp only [ColumnLowRank, not_forall, not_not] at hrank
  obtain ⟨S, hS, hind⟩ := hrank
  have hb := tuple_selected_pairs_reciprocal_sum w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd perfect cut S hind base hlit
  cases hS
  exact hb

end TwoPointCorrelations
end MWalksTupleRankWitness

section MWalksTupleRankCoordinate
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem tuple_rank_coordinate_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (w : ColumnPrimeAssignment J R P)
    (j : Fin J)
    (hpattern : ∀ v ∈ F, ∀ a b, v j a = v j b ↔ w j a = w j b)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hVU : primeHarmonicMass (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ v ∈ F, ∀ i ∈ perfect, ((v j i).val : ℤ) ∣ base v +
      wordDisplacement h ((columnTupleWord v forward padding).take i.val)) :
    (∑ v ∈ (F.filter (fun v => outsideCoordinate j v = outsideCoordinate j w)).image
        (fun v => v j), ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      U ^ R * Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let G := (F.filter (fun z => outsideCoordinate j z = outsideCoordinate j w)).image (fun z => z j)
  have hupdate (v : Fin R → P j) (hv : v ∈ G) : Function.update w j v ∈ F := by
    obtain ⟨z, hz, hzv⟩ := mem_image.mp hv
    have he := update_eq_of_outside_eq j w z (mem_filter.mp hz).2.symm
    rw [hzv] at he
    rw [he]
    exact (mem_filter.mp hz).1
  have hp : ∀ v ∈ G, ∀ a b, v a = v b ↔ w j a = w j b := by
    intro v hv a b
    have ht := hpattern (Function.update w j v) (hupdate v hv) a b
    simpa only [Function.update_self] using ht
  have htest : ∀ y, patternResample (w j) y ∈ G → ∀ i ∈ perfect,
      ((y (patternCoordinate (w j) i)).val : ℤ) ∣
        base (Function.update w j (patternResample (w j) y)) +
          wordDisplacement h
            ((columnTupleWord (Function.update w j (patternResample (w j) y)) forward padding).take i.val) := by
    intro y hy i hi
    have hl := hlit _ (hupdate _ hy) i hi
    simpa only [Function.update_self, patternResample] using hl
  have hb := tuple_not_low_rank_reciprocal_sum w hR forward padding j G hp
    h Q D B H hP hV hH hlo hbound hq hd perfect cut r hrank
    (fun y => base (Function.update w j (patternResample (w j) y))) htest
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ hV.le hVU _).trans
    (pow_le_pow_right₀ hU (by
      simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := w j))))

end TwoPointCorrelations
end MWalksTupleRankCoordinate

section MWalksTupleRankFiberSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem same_column_patterns_high_rank_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P)) (template : ColumnPrimeAssignment J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hVU : primeHarmonicMass (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      wordDisplacement h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      (U ^ R * Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ∏ l : {l : Fin J // l ≠ j},
        primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card := by
  let weight (l : Fin J) (v : Fin R → P l) : ℝ :=
    ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hw : ∀ l v, 0 ≤ weight l v := by intros; dsimp [weight]; positivity
  have hfiber : ∀ x ∈ F.image (outsideCoordinate j),
      (∑ v ∈ (F.filter (fun w => outsideCoordinate j w = x)).image (fun w => w j),
        weight j v) ≤ U ^ R * saving := by
    intro x hx
    obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
    exact tuple_rank_coordinate_sum P F w j
      (fun v hv a b => (hpattern v hv j a b).trans (hpattern w hwF j a b).symm)
      hR forward padding h Q D B H r U hU hP hV hVU hH hlo hbound hq
      (hd w hwF) perfect cut (hrank w hwF) base hlit
  have hout := same_family_patterns_reciprocal_sum (fun l : {l : Fin J // l ≠ j} => P l.val)
    (F.image (outsideCoordinate j)) (outsideCoordinate j template) (by
      intro x hx l a b
      obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
      exact hpattern w hwF l.val a b)
  have hb := coordinate_fiber_sum_bound F j weight hw (U ^ R * saving) hfiber
  change (∑ w ∈ F, columnReciprocalWeight w) ≤
    (U ^ R * saving) * ∑ x ∈ F.image (outsideCoordinate j),
      ∏ l : {l : Fin J // l ≠ j}, ∏ p ∈ univ.image (x l), (p.val : ℝ)⁻¹ at hb
  have hn : 0 ≤ U ^ R * saving :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  exact hb.trans (mul_le_mul_of_nonneg_left hout hn)

end TwoPointCorrelations
end MWalksTupleRankFiberSum

section MWalksHighRankFixedPadding
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma outside_column_mass_bound {J R : ℕ} (P : Fin J → Finset ℕ)
    (template : ColumnPrimeAssignment J R P) (j : Fin J) (U s : ℝ)
    (hU : 1 ≤ U) (hs : 0 ≤ s) (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) :
    (U ^ R * s) * (∏ l : {l : Fin J // l ≠ j},
      primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card) ≤
        U ^ (R * J) * s := by
  have hp : (∏ l : {l : Fin J // l ≠ j},
      primeHarmonicMass (P l.val) ^ (univ.image (template l.val)).card) ≤
      ∏ _l : {l : Fin J // l ≠ j}, U ^ R := by
    apply prod_le_prod₀
    · intro l _
      exact pow_nonneg (by unfold primeHarmonicMass; positivity) _
    · intro l _
      exact (pow_le_pow_left₀ (by unfold primeHarmonicMass; positivity) (hmass l.val) _).trans
        (pow_le_pow_right₀ hU (by
          simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := template l.val))))
  calc
    _ ≤ (U ^ R * s) * ∏ _l : {l : Fin J // l ≠ j}, U ^ R :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg (by linarith) _) hs)
    _ = (∏ _l : Fin J, U ^ R) * s := by
      rw [← prod_subtype (univ.erase j) (by simp) (fun _ => U ^ R)]
      rw [← mul_prod_erase univ (fun _ : Fin J => U ^ R) (mem_univ j)]
      ring
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

theorem high_rank_fixed_padding_sum {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P))
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      wordDisplacement h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let fiber (c : CrudeColumnPatternCode J R) := F.filter (fun w =>
    ∀ l i k, decodeCrudeColumnPattern c l i k = decide (w l i = w l k))
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hsum : (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∑ c, ∑ w ∈ fiber c, columnReciprocalWeight w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c : CrudeColumnPatternCode J R,
          if ∀ l i k, decodeCrudeColumnPattern c l i k = decide (w l i = w l k)
            then columnReciprocalWeight w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := crude_column_pattern_cover w
        have hs := single_le_sum (s := (univ : Finset (CrudeColumnPatternCode J R)))
          (f := fun d => if ∀ l i k, decodeCrudeColumnPattern d l i k = decide (w l i = w l k)
            then columnReciprocalWeight w else 0)
          (fun d _ => ite_nonneg (columnReciprocalWeight_nonneg _) le_rfl) (mem_univ c)
        simpa only [ite_eq_left hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : CrudeColumnPatternCode J R) :
      (∑ w ∈ fiber c, columnReciprocalWeight w) ≤ U ^ (R * J) * saving := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ l i k, w l i = w l k ↔ v l i = v l k := by
        intro w hw l i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 l i k).symm.trans
          ((mem_filter.mp hv).2 l i k))
      have hb := same_column_patterns_high_rank_sum P (fiber c) v hp hR forward padding j
        h Q D B H r U hU hP hV (hmass j) hH hlo hbound hq
        (fun w hw => hd w (mem_filter.mp hw).1) perfect cut
        (fun w hw => hrank w (mem_filter.mp hw).1) base
        (fun w hw => hlit w (mem_filter.mp hw).1)
      exact hb.trans (outside_column_mass_bound P v j U saving hU (Real.sqrt_nonneg _) hmass)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  apply hsum.trans
  calc
    _ ≤ ∑ _c : CrudeColumnPatternCode J R, U ^ (R * J) * saving :=
      sum_le_sum (fun c _ => hfiber c)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end TwoPointCorrelations
end MWalksHighRankFixedPadding

section MWalksHighRankPaddingSum
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma weighted_pair_second_fiber_sum_le {I Q : Type*} [DecidableEq I] [DecidableEq Q]
    (F : Finset (I × Q)) (b : Q → ℝ) (c : I → ℝ) (K : ℝ)
    (hb : ∀ q, 0 ≤ b q)
    (hfiber : ∀ q ∈ F.image Prod.snd,
      (∑ i ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, c i) ≤ K) :
    (∑ a ∈ F, c a.1 * b a.2) ≤ K * ∑ q ∈ F.image Prod.snd, b q := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.snd ha)
    (fun a : I × Q => c a.1 * b a.2), mul_sum]
  apply sum_le_sum
  intro q hq
  let S := F.filter (fun a => a.2 = q)
  have hinj : Set.InjOn (Prod.fst : I × Q → I) S := by
    intro a ha d hd he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
  calc
    _ = (∑ i ∈ S.image Prod.fst, c i) * b q := by
      rw [sum_mul, sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ K * b q := mul_le_mul_of_nonneg_right (hfiber q hq) (hb q)

theorem high_rank_column_padding_sum {J R : ℕ} (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
    (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
    (hR : 0 < R) (forward : Fin R → Bool) (j : Fin J)
    (h Q D B H r M : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < primeHarmonicMass (P j))
    (hmass : ∀ l, primeHarmonicMass (P l) ≤ U) (hQmass : primeHarmonicMass Qp ≤ U)
    (hH : 0 < H) (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ a ∈ F, ∀ i, a.2 i ≤ Q)
    (hd : ∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D)
    (hsq : ∀ a ∈ F, ∀ i, Squarefree (a.2 i))
    (hpool : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp)
    (hcount : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ a ∈ F,
      ¬ColumnLowRank (tupleColumnPattern a.1 hR forward a.2 j) hR h perfect cut r)
    (base : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
    (hlit : ∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
      wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) :
    (∑ a ∈ F, columnReciprocalWeight a.1 *
      ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤
      ((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M)) := by
  let K := (Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J) *
    Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
      (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfiber (q : Fin R → ℕ) (hqF : q ∈ F.image Prod.snd) :
      (∑ w ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, columnReciprocalWeight w) ≤ K := by
    let G := (F.filter (fun a => a.2 = q)).image Prod.fst
    have hmem (w : ColumnPrimeAssignment J R P) (hw : w ∈ G) : (w, q) ∈ F := by
      obtain ⟨a, ha, haw⟩ := mem_image.mp hw
      have he : a = (w, q) := Prod.ext haw (mem_filter.mp ha).2
      exact he ▸ (mem_filter.mp ha).1
    obtain ⟨a, ha, haq⟩ := mem_image.mp hqF
    have hq' : ∀ i, q i ≤ Q := by simpa only [haq] using hq a ha
    exact high_rank_fixed_padding_sum P G hR forward q j h Q D B H r U hU
      hP hV hmass hH hlo hbound hq'
      (fun w hw => hd (w, q) (hmem w hw)) perfect cut
      (fun w hw => hrank (w, q) (hmem w hw)) (fun w => base w q)
      (fun w hw => hlit (w, q) (hmem w hw))
  have hpad := padding_catalog_reciprocal_sum R M Qp (F.image Prod.snd) U hU hQmass
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hsq a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hpool a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hcount a ha)
  have hb := weighted_pair_second_fiber_sum_le F
    (fun q => ∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹)
    columnReciprocalWeight K (fun _ => by positivity) hfiber
  exact hb.trans (mul_le_mul_of_nonneg_left hpad hK)

end TwoPointCorrelations
end MWalksHighRankPaddingSum

section MWalksHighRankCatalogCost
namespace TwoPointCorrelations

open Finset

theorem column_padding_catalog_cost_exp_bound (J R M : ℕ) (L Cj Cm U : ℝ)
    (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hJ : (J : ℝ) ≤ Cj * Real.log L) (hM : (M : ℝ) ≤ Cm * Real.log L)
    (hT : ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ (2 : ℕ)) :
    ((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * U ^ (R * J)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
        U ^ (R * M)) ≤
      Real.exp ((3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2) := by
  have hc := crude_column_pattern_count_bound J R L Cj hL hJ hRpoly
  have hp : U ^ (R * J) ≤ Real.exp (2 * Cj * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ (2 : ℕ)) ^ (R * J) := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) := by
        rw [Real.exp_nat_mul]
        congr 1
        rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
          Real.exp_add, Real.exp_log hL]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hJ
          (show 0 ≤ 2 * R * Real.log L by positivity)
        push_cast
        nlinarith
  have hslots : ((R * M : ℕ) : ℝ) ≤ Cm * R * Real.log L := by
    have hm := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    push_cast
    nlinarith
  have hpad := crude_numerical_cost_exp_bound R (R * M) 2 L Cm U hR hL hlog
    hslots hT hRpoly hU hUP
  calc
    _ ≤ (Real.exp (2 * Cj * R * (Real.log L) ^ 2) *
        Real.exp (2 * Cj * R * (Real.log L) ^ 2)) *
        Real.exp ((3 + 5 * Cm + 2 * Cm) * R * (Real.log L) ^ 2) := by
      exact mul_le_mul (mul_le_mul hc hp (by positivity) (Real.exp_pos _).le)
        hpad (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MWalksHighRankCatalogCost

section MWalksHighRankActualDecay
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_actual_high_rank_decay (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D B H : ℕ) (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (base : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
      (weight : ColumnPrimeAssignment J R P × (Fin R → ℕ) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass Qp ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ p ∈ P j, p.Prime) → (∀ p ∈ P j, H ≤ p) → (∀ p ∈ P j, p ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
        wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, weight a ≤ W) →
      (∑ a ∈ F, weight a * columnReciprocalWeight a.1 *
        ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  let K := Cw + 2 * (3 + 7 * Cm + 4 * Cj) + 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_rank_floor_bounds, eventually_column_minor_size_exp h,
    eventually_rank_log_budget 105 (by norm_num),
    eventually_high_rank_total K hK] with L hL hlog hr hminor hlogminor hdecay
  intro J R M Q D B H P Qp F forward j perfect cut base weight W
    hR hRL hJ hM hT hRp hmass hQmass hV hprime hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hweight
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  let r := ⌊L ^ (1 / 50 : ℝ)⌋₊
  let saving := Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  let cost := W * (((Fintype.card (CrudeColumnPatternCode J R) : ℝ) * (L ^ (2 : ℕ)) ^ (R * J)) *
    ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
      (L ^ (2 : ℕ)) ^ (R * M)))
  have hc : cost ≤ Real.exp (K * L * (Real.log L) ^ 2) := by
    have hb := column_padding_catalog_cost_exp_bound J R M L Cj Cm (L ^ (2 : ℕ))
      hR hLp hlog hJ hM hT hRp hU le_rfl
    have hb' : (3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2 ≤
        2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hRL
        (show 0 ≤ (3 + 7 * Cm + 4 * Cj) * (Real.log L) ^ 2 by positivity)
      nlinarith
    calc
      cost ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2) := by
        exact mul_le_mul hWexp (hb.trans (Real.exp_le_exp.mpr hb')) (by positivity) (by positivity)
      _ = Real.exp ((K - 2) * L * (Real.log L) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [K]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log L)])
  have hraw := high_rank_column_padding_sum P Qp F (by omega) forward j h Q D B H r M
    (L ^ (2 : ℕ)) hU hprime (zero_lt_one.trans_le hV) hmass hQmass hHN hlo hB
    hq hd hsq hpool hcount perfect cut hrank base hlit
  have htotal : (∑ a ∈ F, weight a * columnReciprocalWeight a.1 *
      ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) ≤ cost * saving := by
    calc
      _ ≤ W * (∑ a ∈ F, columnReciprocalWeight a.1 *
          ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹) := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        have ha' := mul_le_mul_of_nonneg_right (hweight a ha)
          (mul_nonneg (columnReciprocalWeight_nonneg a.1) (by positivity :
            0 ≤ ∏ p ∈ paddingPrimeSupport a.2, (p : ℝ)⁻¹))
        simpa only [mul_assoc] using ha'
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hraw hW
        convert hb using 1; dsimp [cost, saving]; ring
  have hm := hlogminor _ (hminor R Q D B hRL hQ hD hBexp)
  have hm' : 1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ) ≤
      Real.exp (K * Real.log L) := hm.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hK2 (by linarith)))
  exact hdecay r (2 * R * (h * Q * D) * B) (primeHarmonicMass (P j)) H cost _
    hr.1 hr.2 hV hH hm' (by dsimp [cost]; positivity) hc htotal

end TwoPointCorrelations
end MWalksHighRankActualDecay

section MWalksTupleWordPrimeSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) : Finset ℕ :=
  univ.biUnion (fun j => (univ.image (w j)).image Subtype.val)

lemma mem_tuplePrimeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (p : ℕ) :
    p ∈ tuplePrimeSupport w ↔ ∃ j i, (w j i).val = p := by
  simp only [tuplePrimeSupport, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨j, i, rfl⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, w j i, ⟨i, rfl⟩, rfl⟩

lemma tuplePrimeSupport_reciprocal {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∏ p ∈ tuplePrimeSupport w, (p : ℝ)⁻¹) = columnReciprocalWeight w := by
  unfold tuplePrimeSupport columnReciprocalWeight
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro j _
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  · intro j _ l _ hjl
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, hab⟩ := mem_image.mp hq
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hjl)) a.property (hab ▸ b.property)

lemma tupleWord_primeSupport {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0) :
    wordDivisorPrimeSupport (columnTupleWord w forward q) =
      tuplePrimeSupport w ∪ paddingPrimeSupport q := by
  ext p
  have ht (i : Fin R) : columnTuple w i ≠ 0 :=
    (columnTuple_squarefree w i hprime hdisjoint).ne_zero
  simp only [wordDivisorPrimeSupport, columnTupleWord, mem_biUnion, List.mem_toFinset,
    List.mem_ofFn, mem_union, mem_tuplePrimeSupport, paddingPrimeSupport, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr ⟨i, hp⟩
    · rw [columnTuple_primeFactors w i hprime hdisjoint] at hp
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      exact Or.inl ⟨j, i, hj⟩
  · rintro (⟨j, i, rfl⟩ | ⟨i, hp⟩)
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      apply Or.inr
      rw [columnTuple_primeFactors w i hprime hdisjoint]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl hp

lemma tupleWord_reciprocal {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0)
    (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q)) :
    columnReciprocalWeight w * (∏ p ∈ paddingPrimeSupport q, (p : ℝ)⁻¹) =
      ∏ p ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (p : ℝ)⁻¹ := by
  rw [tupleWord_primeSupport w forward q hprime hdisjoint hq, prod_union hsep,
    tuplePrimeSupport_reciprocal w hdisjoint]

theorem columnTupleWord_injective {J R : ℕ} {P : Fin J → Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun a : ColumnPrimeAssignment J R P × (Fin R → ℕ) =>
      columnTupleWord a.1 forward a.2) := by
  intro a b hab
  have hsteps := List.ofFn_injective hab
  apply Prod.ext
  · funext j i
    have htuple := congrArg SignedStep.tuple (congrFun hsteps i)
    have hvalues := primeTuple_injective hprime hdisjoint htuple
    exact congrFun hvalues j
  · funext i
    exact congrArg SignedStep.padding (congrFun hsteps i)

end TwoPointCorrelations
end MWalksTupleWordPrimeSupport

section MBoundsTraceCatalogMaps
namespace TwoPointCorrelations

open Finset
open scoped Classical

def columnNatCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    ColumnPrimeAssignment J R P × (Fin R → ℕ) :=
  (a.1, fun i => (a.2 i).val)

lemma columnNatCode_injective {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (ColumnPrimeAssignment J R P) (Fin R → ℕ)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (ColumnPrimeAssignment J R P) (Fin R → ℕ)) hab) i)

def columnStepCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    Fin R → SignedStep :=
  fun i => ⟨forward i, columnTuple a.1 i, (a.2 i).val⟩

lemma columnStepCode_word {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : ColumnPrimeAssignment J R P × (Fin R → Q)) :
    List.ofFn (columnStepCode forward a) =
      columnTupleWord a.1 forward (fun i => (a.2 i).val) := rfl

lemma columnStepCode_injective {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (columnStepCode (P := P) (Q := Q) forward) := by
  intro a b hab
  apply columnNatCode_injective
  apply columnTupleWord_injective forward hprime hdisjoint
  exact congrArg List.ofFn hab

lemma largeUnlitCatalog_sum {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) (hL : 0 ≤ L)
    (term : (Fin R → SignedStep) → Finset (Fin R × Fin J) → ℝ) :
    (∑ a ∈ largeUnlitCatalog F label L, term a.1 a.2) =
      ∑ w ∈ F, ∑ U ∈ (nonsingletonSlots (label w)).powerset.filter
        (fun U => ⌊L ^ (1 / 50 : ℝ)⌋₊ < U.card), term w U := by
  rw [largeUnlitCatalog, sum_sigma]
  apply sum_congr rfl
  intro w _
  apply sum_congr
  · ext U
    simp only [mem_filter, Nat.floor_lt (Real.rpow_nonneg hL _)]
  · intro U _
    rfl

end TwoPointCorrelations
end MBoundsTraceCatalogMaps

end DyadicChowlaOai007
