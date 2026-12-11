import Conjectures.Erdos.EpsOai007WordwiseTrace.ForestEncoding

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0.
The accepted Goldbach DyadicChowlaOai007H1BaseBridge development supplied these proofs.
-/

namespace DyadicChowlaOai007

section MWalksProhibitedCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace AC0Circuit

noncomputable def finiteDNF {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : AC0Circuit n :=
  .orGate (fun j : Fin (Fintype.card W) =>
    .andGate (fun k : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) =>
      .literal (input _ ((Fintype.equivFin _).symm k)) true))

lemma finiteDNF_eval {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) (x : BooleanCube n) :
    (finiteDNF T input).eval x = true ↔ ∃ w, ∀ t, x (input w t) = true := by
  simp only [finiteDNF, eval, ite_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(Fintype.equivFin W).symm j, ?_⟩
    intro t
    simpa only [Equiv.symm_apply_apply] using hj ((Fintype.equivFin _ ) t)
  · rintro ⟨w, hw⟩
    obtain ⟨j, rfl⟩ := (Fintype.equivFin W).symm.surjective w
    exact ⟨j, fun k => hw ((Fintype.equivFin _).symm k)⟩

lemma finiteDNF_depth {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : (finiteDNF T input).depth ≤ 2 := by
  simp only [finiteDNF, depth]
  have h : (univ.sup fun j : Fin (Fintype.card W) =>
      1 + univ.sup (fun _ : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) => (0 : ℕ))) ≤ 1 := by
    apply Finset.sup_le
    intro j _
    simp
  omega

lemma finiteDNF_size {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) :
    (finiteDNF T input).size = 1 + ∑ w, (1 + Fintype.card (T w)) := by
  simp only [finiteDNF, size, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  simpa only [Nat.cast_id] using
    (Fintype.equivFin W).symm.sum_comp (fun w => 1 + Fintype.card (T w))

end AC0Circuit

abbrev StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs

def decodeStep {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩

abbrev BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)

def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))

lemma decodeStepWord_length {pairs : Finset (ℕ × ℕ)} {s : ℕ}
    (c : BoundedStepWords pairs s) : (decodeStepWord c).length = c.1.val := by
  simp [decodeStepWord]

lemma stepWord_covered (pairs : Finset (ℕ × ℕ)) (s : ℕ) (w : List SignedStep)
    (hlen : w.length ≤ s) (hpairs : ∀ a ∈ w, (a.tuple, a.padding) ∈ pairs) :
    ∃ c : BoundedStepWords pairs s, decodeStepWord c = w := by
  let f : Fin w.length → StepAlphabet pairs := fun i =>
    ⟨(w.get i).forward, ⟨((w.get i).tuple, (w.get i).padding), hpairs _ (List.get_mem _ _)⟩⟩
  refine ⟨⟨⟨w.length, by omega⟩, f⟩, ?_⟩
  change List.ofFn (fun i : Fin w.length => decodeStep (f i)) = w
  have he : (fun i : Fin w.length => decodeStep (f i)) = w.get := by
    funext i
    cases hw : w.get i
    simp only [f, decodeStep, hw]
  rw [he, List.ofFn_get]

abbrev ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : BoundedStepWords pairs s //
    MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}

abbrev ProhibitedWordTests {pairs : Finset (ℕ × ℕ)} {h s : ℕ}
    (c : ProhibitedCatalog pairs h s) :=
  (i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}

abbrev ProhibitedInputs (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  (c : ProhibitedCatalog pairs h s) × ProhibitedWordTests c

noncomputable def prohibitedInputIndex (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    ProhibitedInputs pairs h s ≃ Fin (Fintype.card (ProhibitedInputs pairs h s)) :=
  Fintype.equivFin _

noncomputable def prohibitedCircuit (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    AC0Circuit (Fintype.card (ProhibitedInputs pairs h s)) :=
  AC0Circuit.finiteDNF ProhibitedWordTests (fun c t => prohibitedInputIndex pairs h s ⟨c, t⟩)

noncomputable def prohibitedInputAt (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ) :
    BooleanCube (Fintype.card (ProhibitedInputs pairs h s)) := fun j =>
  let t := (prohibitedInputIndex pairs h s).symm j
  decide ((t.2.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord t.1.val).take t.2.1.val))

lemma prohibitedInputAt_index (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (c : ProhibitedCatalog pairs h s) (t : ProhibitedWordTests c) :
    prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) =
      decide ((t.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord c.val).take t.1.val)) := by
  exact congrArg (fun u : ProhibitedInputs pairs h s =>
    decide ((u.2.2.val : ℤ) ∣ n + wordDisplacement h ((decodeStepWord u.1.val).take u.2.1.val)))
      ((prohibitedInputIndex pairs h s).symm_apply_apply ⟨c, t⟩)

lemma squarefree_divisor_iff (d : ℕ) (hd : Squarefree d) (n : ℤ) :
    (d : ℤ) ∣ n ↔ ∀ p ∈ d.primeFactors, (p : ℤ) ∣ n := by
  constructor
  · intro hn p hp
    have hp' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    exact hp'.trans hn
  · intro hn
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr hpq).cast (R := ℤ)
    · exact hn

lemma positiveWord_iff_prime_tests (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + wordDisplacement h (w.take i.val) := by
  rw [positiveWord_iff_departures]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    squarefree_divisor_iff _ (hsq _ (List.get_mem _ _)) (n + wordDisplacement h (w.take i.val))

theorem prohibitedCircuit_correct (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1)) :
    (prohibitedCircuit pairs h s).eval (prohibitedInputAt pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  rw [prohibitedCircuit, AC0Circuit.finiteDNF_eval]
  have hprime (c : ProhibitedCatalog pairs h s) :
      (∀ t : ProhibitedWordTests c,
        prohibitedInputAt pairs h s n (prohibitedInputIndex pairs h s ⟨c, t⟩) = true) ↔
        PositiveWord h n (decodeStepWord c.val) := by
    have hc : ∀ a ∈ decodeStepWord c.val, Squarefree (a.padding * a.tuple) := by
      intro a ha
      exact hsq _ (c.property.1.2.2.1 a ha)
    rw [positiveWord_iff_prime_tests h n _ hc]
    simp only [prohibitedInputAt_index, decide_eq_true_eq]
    constructor
    · intro ht i p hp
      exact ht ⟨i, ⟨p, hp⟩⟩
    · intro ht t
      exact ht t.1 t.2.val t.2.property
  simp_rw [hprime]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := stepWord_covered pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw

theorem prohibitedCircuit_depth (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (prohibitedCircuit pairs h s).depth ≤ 2 := AC0Circuit.finiteDNF_depth _ _

theorem prohibitedCircuit_size (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (prohibitedCircuit pairs h s).size =
      1 + ∑ c : ProhibitedCatalog pairs h s, (1 + Fintype.card (ProhibitedWordTests c)) :=
  AC0Circuit.finiteDNF_size _ _

theorem card_boundedStepWords_le (pairs : Finset (ℕ × ℕ)) (s : ℕ) :
    Fintype.card (BoundedStepWords pairs s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s := by
  rw [show Fintype.card (BoundedStepWords pairs s) =
    ∑ m : Fin (s + 1), (2 * pairs.card) ^ m.val by
      simp only [BoundedStepWords, Fintype.card_sigma, Fintype.card_fun,
        StepAlphabet, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]]
  calc
    _ ≤ ∑ _m : Fin (s + 1), (max 1 (2 * pairs.card)) ^ s := by
      apply sum_le_sum
      intro m _
      exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (by omega))
    _ = _ := by simp [Nat.mul_comm]

theorem card_prohibitedWordTests_le {pairs : Finset (ℕ × ℕ)} {h s M : ℕ}
    (c : ProhibitedCatalog pairs h s)
    (hM : ∀ a ∈ decodeStepWord c.val, (a.padding * a.tuple).primeFactors.card ≤ M) :
    Fintype.card (ProhibitedWordTests c) ≤ s * M := by
  change Fintype.card ((i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (decodeStepWord c.val).length, M := by
      apply sum_le_sum
      intro i _
      simpa only [Fintype.card_coe] using hM _ (List.get_mem _ _)
    _ = (decodeStepWord c.val).length * M := by simp
    _ ≤ s * M := Nat.mul_le_mul_right M (by
      rw [decodeStepWord_length]
      exact Nat.le_of_lt_succ c.val.1.isLt)

theorem prohibitedCircuit_size_le (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    (hM : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    (prohibitedCircuit pairs h s).size ≤
      1 + ((s + 1) * (max 1 (2 * pairs.card)) ^ s) * (1 + s * M) := by
  have htests (c : ProhibitedCatalog pairs h s) : Fintype.card (ProhibitedWordTests c) ≤ s * M :=
    card_prohibitedWordTests_le c (fun a ha => hM _ (c.property.1.2.2.1 a ha))
  have hcatalog : Fintype.card (ProhibitedCatalog pairs h s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      (card_boundedStepWords_le pairs s)
  rw [prohibitedCircuit_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _c : ProhibitedCatalog pairs h s, (1 + s * M) :=
      sum_le_sum (fun c _ => Nat.add_le_add_left (htests c) 1)
    _ = Fintype.card (ProhibitedCatalog pairs h s) * (1 + s * M) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcatalog

end TwoPointCorrelations
end MWalksProhibitedCircuit

section MBoundsPositiveWordProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_mono_of_imp {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [ite_eq_left he, ite_eq_left (h x he), le_refl]
  · simp only [ite_eq_right he]
    split_ifs <;> norm_num

theorem uniformResidueLaw_mod_eq (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (uniformResidueLaw B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (uniformResidueLaw B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [uniformResidueLaw_weight B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [uniformResidueLaw_weight B p hp hpB x hxp, ite_eq_right hxr,
          mul_zero, ite_eq_right hx]
      · simp only [uniformResidueLaw, ite_eq_right hxp, zero_mul, ite_eq_right hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp

def wordDivisorPrimeSupport (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)

lemma mem_wordDivisorPrimeSupport (w : List SignedStep) (p : ℕ) :
    p ∈ wordDivisorPrimeSupport w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get

def ResiduePositiveWord {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))

theorem residuePositiveWord_iff {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ wordDivisorPrimeSupport w, ∃ i, p i = q) :
    ResiduePositiveWord p h w r ↔ PositiveWord h n w := by
  rw [positiveWord_iff_prime_tests h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ wordDivisorPrimeSupport w :=
      (mem_wordDivisorPrimeSupport w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (residue_offset_divisibility (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (residue_offset_divisibility (r i) n _ (hn i)).mp (hn' k (p i) hi)

end TwoPointCorrelations
end MBoundsPositiveWordProbability

section MBoundsFiniteSupportAverage
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem FiniteLaw.average_abs_le_support {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (f : A → ℝ) (E : A → Prop) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (hsupport : ∀ x, f x ≠ 0 → E x) :
    μ.average (fun x => |f x|) ≤ C * μ.probability E := by
  calc
    _ ≤ μ.average (fun x => (if E x then 1 else 0) * C) := by
      apply μ.average_mono
      intro x
      by_cases hx : E x
      · simpa only [ite_eq_left hx, one_mul] using hf x
      · have hz : f x = 0 := by by_contra hn; exact hx (hsupport x hn)
        simp only [hz, abs_zero, ite_eq_right hx, zero_mul, le_refl]
    _ = C * μ.probability E := by rw [μ.average_mul_const]; exact mul_comm _ _

end TwoPointCorrelations
end MBoundsFiniteSupportAverage

section MBoundsPaddingResidueEvent
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingPrimeSupport {R : ℕ} (q : Fin R → ℕ) : Finset ℕ :=
  univ.biUnion (fun i => (q i).primeFactors)

end TwoPointCorrelations
end MBoundsPaddingResidueEvent

section MBoundsResidueWordDependence
namespace TwoPointCorrelations

open Finset
open scoped Classical

def AttachedResiduePositiveWord {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))

lemma divisor_prime_in_word_support (w : List SignedStep) (p : ℕ) (hp : p.Prime)
    (hsq : ∀ t ∈ w, Squarefree t.tuple) (hpad : ∀ t ∈ w, ¬p ∣ t.padding)
    (k : Fin w.length) (hk : p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
    p ∈ wordPrimeSupport w := by
  have ht : w.get k ∈ w := List.get_mem w k
  have hd := (Nat.mem_primeFactors.mp hk).2.1
  have hdt : p ∣ (w.get k).tuple := (hp.dvd_mul.mp hd).resolve_left (hpad _ ht)
  exact (mem_wordPrimeSupport p w).mpr
    ⟨w.get k, ht, Nat.mem_primeFactors.mpr ⟨hp, hdt, (hsq _ ht).ne_zero⟩⟩

lemma attached_residue_test_depends {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι → ℕ) (h B : ℕ) (w : List SignedStep) (attachment : ℤ)
    (hsq : ∀ t ∈ w, Squarefree t.tuple)
    (hprime : ∀ i ∈ S, (p i).Prime) (hpad : ∀ i ∈ S, ∀ t ∈ w, ¬p i ∣ t.padding)
    (outside : {i // i ∉ S} → Fin B) :
    DependsOn (wordCoordinateSupport (fun i : S => p i) w)
      (fun z : S → Fin B => decide (AttachedResiduePositiveWord p h w attachment B
        (joinCoordinates S z outside))) := by
  intro z z' hzz
  apply decide_eq_decide.mpr
  have he (k : Fin w.length) (i : ι)
      (hi : p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
      joinCoordinates S z outside i = joinCoordinates S z' outside i := by
    by_cases his : i ∈ S
    · have hpw := divisor_prime_in_word_support w (p i) (hprime i his) hsq (hpad i his) k hi
      have hz := hzz ⟨i, his⟩ (mem_filter.mpr ⟨mem_univ _, hpw⟩)
      simpa only [joinCoordinates, his, dite_true] using hz
    · simp only [joinCoordinates, his, dite_false]
  constructor
  · intro hz k i hi
    rw [← he k i hi]
    exact hz k i hi
  · intro hz k i hi
    rw [he k i hi]
    exact hz k i hi

end TwoPointCorrelations
end MBoundsResidueWordDependence

section MWalksAttachedResidueLift
namespace TwoPointCorrelations

open scoped Classical

theorem attached_residue_words_common_origin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : ι → Fin B) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ)
    (hsq : ∀ j t, t ∈ word j → Squarefree (t.padding * t.tuple))
    (hcover : ∀ j q, q ∈ wordDivisorPrimeSupport (word j) → ∃ i, p i = q)
    (htest : ∀ j, AttachedResiduePositiveWord p h (word j) (attachment j) B x) :
    ∃ origin : ℤ, ∀ j, PositiveWord h (origin + attachment j) (word j) := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i))
  obtain ⟨origin, horigin⟩ := exists_common_integer_residue p hcop r
  refine ⟨origin, ?_⟩
  intro j
  let rj (i : ι) : ZMod (p i) := r i + (attachment j : ZMod (p i))
  have hj : ∀ i, ((origin + attachment j : ℤ) : ZMod (p i)) = rj i := by
    intro i
    simp only [Int.cast_add, horigin, rj]
  apply (residuePositiveWord_iff p h (word j) rj (origin + attachment j)
    hj (hsq j) (hcover j)).mp
  intro k i hi
  have ht := htest j k i hi
  change r i = -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i)) at ht
  rw [Int.cast_add] at ht
  change r i + (attachment j : ZMod (p i)) = _
  rw [ht]
  ring

end TwoPointCorrelations
end MWalksAttachedResidueLift

section MWalksProhibitedCircuitBounds
namespace TwoPointCorrelations

theorem prohibitedCircuit_size_quadratic (pairs : Finset (ℕ × ℕ)) (h s M : ℕ) (L : ℝ)
    (hL : 110 ≤ L) (hs : (s : ℝ) ≤ L) (hM : (M : ℝ) ≤ L ^ (2 : ℕ))
    (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedCircuit pairs h s).size : ℝ) ≤ Real.exp (104 * L ^ (2 : ℕ)) := by
  have hL0 : 0 ≤ L := by linarith
  have hEL : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hmax : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ≤ Real.exp (102 * L) := by
    push_cast
    apply max_le
    · have he : 1 ≤ Real.exp (102 * L) := by linarith [Real.add_one_le_exp (102 * L)]
      exact he
    · calc
        2 * (pairs.card : ℝ) ≤ Real.exp L * Real.exp (101 * L) :=
          mul_le_mul hEL hpairs (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmain : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s ≤ Real.exp (102 * L ^ (2 : ℕ)) := by
    calc
      _ ≤ (Real.exp (102 * L)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _
      _ = Real.exp (102 * L * s) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 102 * L by positivity)]
  have hfirst : (s : ℝ) + 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hlast : 1 + (s : ℝ) * M ≤ Real.exp (4 * L) := by
    have hcube : L ^ (3 : ℕ) ≤ Real.exp (3 * L) := by
      have hp := pow_le_pow_left₀ hL0 hLexp 3
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hp
    have hEL3 : 1 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
    calc
      _ ≤ 1 + L ^ (3 : ℕ) := by
        have hm := mul_le_mul hs hM (Nat.cast_nonneg _) hL0
        nlinarith
      _ ≤ 1 + Real.exp (3 * L) := by linarith
      _ ≤ Real.exp L * Real.exp (3 * L) := by nlinarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hraw := prohibitedCircuit_size_le pairs h s M hcap
  have hraw' : ((prohibitedCircuit pairs h s).size : ℝ) ≤
      1 + ((s : ℝ) + 1) * ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s * (1 + (s : ℝ) * M) := by
    exact_mod_cast hraw
  have h103 : 102 * L ^ (2 : ℕ) + 5 * L ≤ 103 * L ^ (2 : ℕ) := by nlinarith
  have hEL2 : 2 ≤ Real.exp (L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (L ^ (2 : ℕ)), sq_nonneg (L - 1)]
  have hE103 : 1 ≤ Real.exp (103 * L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (103 * L ^ (2 : ℕ)), sq_nonneg L]
  calc
    _ ≤ 1 + Real.exp L * Real.exp (102 * L ^ (2 : ℕ)) * Real.exp (4 * L) := by
      apply hraw'.trans
      gcongr
    _ = 1 + Real.exp (102 * L ^ (2 : ℕ) + 5 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 + Real.exp (103 * L ^ (2 : ℕ)) := add_le_add_right (Real.exp_le_exp.mpr h103) 1
    _ ≤ Real.exp (L ^ (2 : ℕ)) * Real.exp (103 * L ^ (2 : ℕ)) := by nlinarith
    _ = Real.exp (104 * L ^ (2 : ℕ)) := by rw [← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MWalksProhibitedCircuitBounds

section MWalksRankDecay
namespace TwoPointCorrelations

open Filter

lemma sqrt_pow_le_exp (β u : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hbound : β ≤ Real.exp u) :
    Real.sqrt (β ^ r) ≤ Real.exp (u * r / 2) := by
  calc
    _ ≤ Real.sqrt ((Real.exp u) ^ r) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hβ hbound r)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_half]; congr 1; ring

lemma reciprocal_rank_base_le (V H T D : ℝ) (M : ℕ)
    (hV : 1 ≤ V) (hH : Real.exp T ≤ H)
    (hM : 1 + (Nat.log 2 M : ℝ) ≤ Real.exp D) :
    (V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ)) ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos T).trans_le hH
  have hVH : Real.exp T ≤ V * H := by
    exact hH.trans (by nlinarith)
  have hi : (V * H)⁻¹ ≤ Real.exp (-T) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos T) hVH
  calc
    _ ≤ Real.exp (-T) * Real.exp D :=
      mul_le_mul hi hM (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma natLog_le_linear (M : ℕ) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hM : (M : ℝ) ≤ Real.exp (A * L)) :
    (Nat.log 2 M : ℝ) ≤ A * L / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hzero : M = 0
  · simp only [hzero, Nat.log_zero_right, Nat.cast_zero]
    positivity
  have hMp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hlog := Real.log_le_log hMp hM
  rw [Real.log_exp] at hlog
  apply (Real.natLog_le_logb M 2).trans
  exact div_le_div_of_nonneg_right hlog hlog2.le

lemma eventually_rank_log_budget (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ Real.exp (A * L) →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (2 * Real.log L) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (1 + A / Real.log 2)] with L hL hlarge
  intro M hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := natLog_le_linear M A L hA (by linarith) hM
  have heq : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
      Real.exp_log (by linarith : 0 < L)]
    ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ L by linarith)
  have hA' : 0 ≤ A / Real.log 2 := div_nonneg hA hlog2.le
  have hlog' : (Nat.log 2 M : ℝ) ≤ (A / Real.log 2) * L := by
    convert hlog using 1; ring
  nlinarith

lemma eventually_column_minor_size_exp (h : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ R Q D B : ℕ,
      (R : ℝ) ≤ 2 * L → (Q : ℝ) ≤ Real.exp (100 * L + 1) →
      (D : ℝ) ≤ Real.exp (2 * L) → (B : ℝ) ≤ Real.exp L →
      ((2 * R * (h * Q * D) * B : ℕ) : ℝ) ≤ Real.exp (105 * L) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * h * Real.exp 1)] with L hL hlarge
  intro R Q D B hR hQ hD hB
  have hconst : 4 * h * Real.exp 1 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  have hlinear : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 2 * (2 * L) * ((h : ℝ) * Real.exp (100 * L + 1) * Real.exp (2 * L)) * Real.exp L := by
      push_cast
      gcongr
    _ = (4 * h * Real.exp 1) * L *
        (Real.exp (100 * L) * Real.exp (2 * L) * Real.exp L) := by
      rw [Real.exp_add]
      ring
    _ = (4 * h * Real.exp 1) * L * Real.exp (103 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp L * Real.exp (103 * L) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma eventually_crude_cost_small (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (3 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 8 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hscaled : C * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (3 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (C + 1) * (((1 / 8 : ℝ) / (C + 1)) * L ^ (3 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [(show C + 1 ≠ 0 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hscaled hLp.le
  have hp : L ^ (203 / 200 : ℝ) = L ^ (3 / 200 : ℝ) * L := by
    calc
      _ = L ^ ((3 / 200 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]
  rw [hp]
  nlinarith

lemma eventually_rank_floor_bounds :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 50 : ℝ) / 2 ≤ (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ∧
        (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 50 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hr
  have hpos : 0 ≤ L ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hfloor := Nat.lt_floor_add_one (L ^ (1 / 50 : ℝ))
  constructor
  · linarith
  · exact (Nat.floor_le hpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 50 : ℝ) ≤ 1 by norm_num))

theorem eventually_high_rank_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_crude_cost_small (2 * C) (by positivity)] with L hL hlog hsmall
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (show 0 ≤ L ^ (199 / 200 : ℝ) by positivity)
  have hpositive := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ C * Real.log L by positivity)
  have hlog : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hover := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C * L by positivity)
  have hpositive' : C * Real.log L * r ≤ C * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ C * Real.log L * L := hpositive
      _ = C * L * Real.log L := by ring
      _ ≤ _ := hover
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.exp ((C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) :=
      mul_le_mul_of_nonneg_left (sqrt_pow_le_exp _ _ r (by positivity) le_rfl) (by positivity)
    _ = Real.exp (C * L * (Real.log L) ^ 2 +
        (C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_mul_div, hp] at hnegative
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]

theorem eventually_high_rank_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r M : ℕ) (V H cost total : ℝ),
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      1 ≤ V → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) →
      total ≤ Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_high_rank_decay C hC] with L hL
  intro r M V H cost total hrlo hrhi hV hH hM hcost hcost' htotal
  have hbase := reciprocal_rank_base_le V H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) M hV hH hM
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hs : Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) ≤
      Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hbase r)
  apply htotal.trans
  calc
    _ ≤ cost * Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_left hs hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_right hcost' (Real.sqrt_nonneg _)
    _ ≤ _ := hL r hrlo hrhi

end TwoPointCorrelations
end MWalksRankDecay

section MBoundsSingletonDecay
namespace TwoPointCorrelations

open Filter

lemma eventually_singleton_floor_bounds :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
        ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 12 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 32)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hpow
  have hf := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
  have hd : ⌊L ^ (1 / 12 : ℝ)⌋₊ < 8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 + 1) := by
    have he := Nat.mod_add_div ⌊L ^ (1 / 12 : ℝ)⌋₊ 8
    have hm := Nat.mod_lt ⌊L ^ (1 / 12 : ℝ)⌋₊ (show 0 < 8 by decide)
    omega
  have hd' : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) <
      8 * ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast hd
  constructor
  · linarith
  · apply (show ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤
        (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) by exact_mod_cast Nat.div_le_self _ 8).trans
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 12 : ℝ) ≤ 1 by norm_num)

theorem eventually_singleton_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  have h8 := (tendsto_rpow_atTop (show 0 < (19 / 300 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 8)
  have h64 := (tendsto_rpow_atTop (show 0 < (17 / 600 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 64)
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_crude_cost_small (2 * C) (by positivity), h8, h64] with L hL hlog hcost h8 h64
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have heq1 : L ^ (203 / 200 : ℝ) * L ^ (19 / 300 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq2 : L ^ (21 / 20 : ℝ) * L ^ (17 / 600 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq3 : L ^ (1 / 12 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hp1 := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hLp.le (203 / 200 : ℝ))
  rw [heq1] at hp1
  have hp2 := mul_le_mul_of_nonneg_left h64 (Real.rpow_nonneg hLp.le (21 / 20 : ℝ))
  rw [heq2] at hp2
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  rw [div_mul_eq_mul_div, heq3] at hnegative
  have hpositive := mul_le_mul_of_nonneg_left hrhi
    (show 0 ≤ C * Real.log L by positivity)
  have hlog' : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hpos2 := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ C * L by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma progression_factor_le_exp (N : ℕ) (H T D : ℝ)
    (hH : Real.exp T ≤ H) (hN : 2 + Real.log N ≤ Real.exp D) :
    H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  calc
    _ = (2 + Real.log N) * H⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ Real.exp D * Real.exp (-T) := by
      apply mul_le_mul hN _ (inv_nonneg.mpr hHp.le) (by positivity)
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hH
    _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]

lemma eventually_singleton_progression_factor :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (H : ℝ), 1 ≤ N → (N : ℝ) ≤ Real.exp L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) ∧
        H⁻¹ + (1 + Real.log N) / H ≤ 1 := by
  have hs := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 2, hs] with L hL hs
  intro N H hN hNL hH
  have hLp : 0 < L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hs
  have hlogN : Real.log (N : ℝ) ≤ L := by
    have ht := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN) hNL
    simpa only [Real.log_exp] using ht
  have hnum : 2 + Real.log N ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    rw [he]
    nlinarith
  have hb := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ)) (2 * Real.log L) hH hnum
  refine ⟨hb, hb.trans ?_⟩
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith

theorem eventually_singleton_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r N : ℕ) (H cost total : ℝ),
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      2 + Real.log N ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹ + (1 + Real.log N) / H) ^ r →
      total ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_singleton_decay C hC] with L hL
  intro r N H cost total hrlo hrhi hH hN hcost hcost' htotal
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hnum : 0 ≤ 2 + Real.log N := by
    by_cases hzero : N = 0
    · simp [hzero]
    · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
      have hl := Real.log_nonneg hn
      linarith
  have hbase := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) hH hN
  have hnonneg : 0 ≤ H⁻¹ + (1 + Real.log N) / H := by
    rw [show H⁻¹ + (1 + Real.log N) / H = (2 + Real.log N) * H⁻¹ by
      rw [div_eq_mul_inv]; ring]
    positivity
  apply htotal.trans
  calc
    _ ≤ cost * (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hbase r) hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_right hcost' (by positivity)
    _ ≤ _ := hL r hrlo hrhi

end TwoPointCorrelations
end MBoundsSingletonDecay

section MWalksManyUnlitDecay
namespace TwoPointCorrelations

open Filter

theorem eventually_many_unlit_decay (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (E : ℕ) (H : ℝ),
      L ^ (1 / 50 : ℝ) ≤ 2 * E → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Real.exp (C * L * (Real.log L) ^ 2) * (H⁻¹) ^ E ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop 1, eventually_crude_cost_small C hC, hgap]
    with L hL hcost hgap
  intro E H hE hH
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hinv : H⁻¹ ≤ Real.exp (-L ^ (199 / 200 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hH
  have hextra := mul_le_mul_of_nonneg_right hE
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  have heq : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq] at hextra
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  have heq' : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq'] at hgap'
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (-L ^ (199 / 200 : ℝ))) ^ E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hHp.le) hinv E)
        (Real.exp_pos _).le
    _ = Real.exp (C * L * (Real.log L) ^ 2 - (E : ℝ) * L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]

end TwoPointCorrelations
end MWalksManyUnlitDecay

section MWalksRankSliceCost
namespace TwoPointCorrelations

open Filter

lemma rank_slice_cost_bound (L Cj : ℝ) (R J : ℕ) (hL : 1 ≤ L)
    (hlog : 1 ≤ Real.log L) (hCj : 0 ≤ Cj)
    (hR : (R : ℝ) ≤ 2 * L) (hJ : (J : ℝ) ≤ Cj * Real.log L) :
    (2 : ℝ) ^ (R * J) * 2 ^ R * J ≤
      Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJexp : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
  have hprod : ((R * J : ℕ) : ℝ) ≤ 2 * Cj * L * Real.log L := by
    push_cast
    exact (mul_le_mul hR hJ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl1 : (1 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * Cj * L by positivity)
  have h2 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 2 * L by positivity)
  have h3 : (J : ℝ) ≤ Cj * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ Cj * Real.log L := hJ
      _ ≤ Cj * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_left hl hCj
      _ ≤ _ := by nlinarith [mul_nonneg hCj (sq_nonneg (Real.log L))]
  calc
    _ ≤ (Real.exp 1) ^ (R * J) * (Real.exp 1) ^ R * Real.exp J :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _)
        (pow_le_pow_left₀ (by norm_num) htwo _) (by positivity) (by positivity))
        hJexp (by positivity) (by positivity)
    _ = Real.exp (((R * J : ℕ) : ℝ) + R + J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem eventually_rank_slice_decay (Cj : ℝ) (hCj : 0 ≤ Cj) :
    ∀ᶠ L : ℝ in atTop, ∀ R J : ℕ,
      (R : ℝ) ≤ 2 * L → (J : ℝ) ≤ Cj * Real.log L →
      ((2 : ℝ) ^ (R * J) * 2 ^ R * J) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 16)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_crude_cost_small (2 * (3 * Cj + 2)) (by positivity), hgap]
    with L hL hlog hcost hgap
  intro R J hR hJ
  have hLp : 0 < L := by linarith
  have hsmall : (3 * Cj + 2) * L * (Real.log L) ^ 2 ≤
      (1 / 16 : ℝ) * L ^ (203 / 200 : ℝ) := by nlinarith
  have hpower : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) =
      L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  rw [hpower] at hgap'
  calc
    _ ≤ Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_right (rank_slice_cost_bound L Cj R J hL hlog hCj hR hJ) (by positivity)
    _ = Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2 -
        (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end TwoPointCorrelations
end MWalksRankSliceCost

section MWalksRetainedWitnessProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def freshWitnessCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j))

def RetainedWitnessTests {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i))

theorem retained_witness_probability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
      (RetainedWitnessTests p S h B word attachment) ≤
      ∏ i ∈ freshWitnessCoordinates p S word, (p i : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (v.val : ZMod (p i)) =
          -((attachment j + wordDisplacement h ((word j).take k.val) : ℤ) : ZMod (p i))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.independent_probability_all]
  unfold freshWitnessCoordinates
  rw [prod_filter]
  apply prod_le_prod₀
  · intro i _
    exact FiniteLaw.probability_nonneg _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ wordDivisorPrimeSupport (word j)
    · rw [ite_eq_left hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (mem_wordDivisorPrimeSupport (word j) (p i)).mp hj
      exact ((uniformResidueLaw B (p i) (hp i) (hpB i)).probability_mono_of_imp
        (fun v hv => hv hi.1 j k hk)).trans_eq (uniformResidueLaw_mod_eq B (p i) (hp i) (hpB i) _)
    · rw [ite_eq_right hi]
      exact FiniteLaw.probability_le_one _ _

end TwoPointCorrelations
end MWalksRetainedWitnessProbability

section MWalksWitnessReciprocalUnion
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma reciprocal_union_split {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
    (∏ i ∈ M, weight i) * (∏ i ∈ W \ M, weight i) = ∏ i ∈ M ∪ W, weight i := by
  have hd : Disjoint M (W \ M) := by
    apply disjoint_left.mpr
    intro i hi hwi
    exact (mem_sdiff.mp hwi).2 hi
  rw [← prod_union hd]
  congr 1
  ext i
  simp only [mem_union, mem_sdiff]
  tauto

lemma freshWitnessCoordinates_eq_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    freshWitnessCoordinates p S word =
      (univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j))) \ S := by
  ext i
  simp only [freshWitnessCoordinates, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto

theorem main_witness_reciprocal_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
        (∏ i ∈ freshWitnessCoordinates p S word, (p i : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ wordDivisorPrimeSupport (word j)),
        (p i : ℝ)⁻¹ := by
  rw [freshWitnessCoordinates_eq_diff]
  exact reciprocal_union_split _ _ _

end TwoPointCorrelations
end MWalksWitnessReciprocalUnion

section MWalksWitnessScaleParameters
namespace TwoPointCorrelations

open Filter

lemma eventually_witness_cover_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s J S R : ℕ),
      (s : ℝ) ≤ L ^ (1 / 10 : ℝ) → (J : ℝ) ≤ C * Real.log L →
      L ^ (1 / 4 : ℝ) < S → (R : ℝ) ≤ 2 * L →
      ⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) < S ∧
      ((R + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ 4 * L := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1 / 15 : ℝ) by norm_num)).bound
    (show 0 < 1 / (2 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with L hL hslog
  intro s J S R hs hJ hS hR
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hslog
  have hslog' : Real.log L ≤ L ^ (1 / 15 : ℝ) / (2 * (C + 1)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hslog
  have hlogmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hslog'
  have hcoeff : C * Real.log L < L ^ (1 / 15 : ℝ) := by
    have hp := Real.rpow_pos_of_pos hLp (1 / 15 : ℝ)
    nlinarith
  have hT : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ L ^ (1 / 12 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hTs : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ L ^ (11 / 60 : ℝ) := by
    push_cast
    calc
      _ ≤ L ^ (1 / 12 : ℝ) * L ^ (1 / 10 : ℝ) :=
        mul_le_mul hT hs (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hLp]; norm_num
  have hcover : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) : ℕ) : ℝ) < S := by
    calc
      _ = ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ L ^ (11 / 60 : ℝ) * (C * Real.log L) :=
        mul_le_mul hTs hJ (by positivity) (by positivity)
      _ < L ^ (11 / 60 : ℝ) * L ^ (1 / 15 : ℝ) :=
        mul_lt_mul_of_pos_left hcoeff (Real.rpow_pos_of_pos hLp _)
      _ = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
      _ < S := hS
  refine ⟨by exact_mod_cast hcover, ?_⟩
  have hpow : L ^ (11 / 60 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (11 / 60 : ℝ) ≤ 1 by norm_num)
  push_cast at hTs ⊢
  linarith

end TwoPointCorrelations
end MWalksWitnessScaleParameters

section MBoundsTraceParameterBudget
namespace TwoPointCorrelations

open Filter

lemma eventually_trace_slot_budgets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k J M : ℕ,
      (k : ℝ) ≤ L → (J + M : ℕ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤
          (2 * C + 1) * L * Real.log L ∧
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ 2 ∧
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ 2 := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (4 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), hs] with L hL hlog hs
  intro k J M hk hJM
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log L),
    Real.norm_eq_abs, Real.rpow_one, abs_of_pos hLp] at hs
  have hs' : 4 * (C + 1) * Real.log L ≤ L := by
    have ht : Real.log L ≤ L / (4 * (C + 1)) := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs
    have ht' := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp ht
    nlinarith
  have hJ : (J : ℝ) ≤ C * Real.log L := by
    exact (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hf : (⌊L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg hLp.le _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hprod : (2 * k * J : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (by positivity) (by positivity)
  have hprod' : (2 * k * (J + M) : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast at hJM ⊢
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJM
      (by positivity) (by positivity)
  have hCL : C * Real.log L ≤ L / 4 := by nlinarith
  have hlogL : L ≤ L * Real.log L := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left hCL (show 0 ≤ 2 * L by positivity)
    nlinarith
  · push_cast
    nlinarith

lemma eventually_trace_witness_budgets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      L / 2 ≤ (⌊L⌋₊ : ℝ) ∧ (⌊L⌋₊ : ℝ) ≤ L ∧
      0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
      L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L ∧
      8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8) ≤ ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
      ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L ∧
      ((2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 4 * L ∧
      ∀ J S : ℕ, (J : ℝ) ≤ C * Real.log L → ⌊L ^ (1 / 4 : ℝ)⌋₊ < S →
        ⌊L ^ (1 / 12 : ℝ)⌋₊ * (⌊L ^ (1 / 10 : ℝ)⌋₊ * J) < S := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 2)
  have hn := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hs, hn,
    eventually_singleton_floor_bounds, eventually_witness_cover_budget C hC] with
    L hL hs hn hfloor hcover
  have hLp : 0 < L := by linarith
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLp.le
  have hklo : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one L
    linarith
  have hslo : L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 10 : ℝ))
    linarith
  have hspos : 0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ := by
    have ht : (0 : ℝ) < (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast ht
  have hnpos : 0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
    have hp : (0 : ℝ) < (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hnhi : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L := by
    have hp : L ^ (1 / 12 : ℝ) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
        (show (1 / 12 : ℝ) ≤ 1 by norm_num)
    have ht := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 12 : ℝ))
    linarith
  have hsbound := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 10 : ℝ))
  have hR : ((2 * ⌊L⌋₊ : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hD := (hcover ⌊L ^ (1 / 10 : ℝ)⌋₊ 0 (⌊L ^ (1 / 4 : ℝ)⌋₊ + 1)
    (2 * ⌊L⌋₊) hsbound (by simpa using mul_nonneg hC (Real.log_nonneg (by linarith)))
    (by simpa using Nat.lt_floor_add_one (L ^ (1 / 4 : ℝ))) hR).2
  refine ⟨hklo, hk, hspos, hslo, hnpos, hnhi, Nat.mul_div_le _ _,
    hfloor.1, hfloor.2, hD, ?_⟩
  intro J S hJ hS
  apply (hcover _ J S _ hsbound hJ _ hR).1
  exact (Nat.floor_lt (Real.rpow_nonneg hLp.le _)).mp hS

end TwoPointCorrelations
end MBoundsTraceParameterBudget

section MWalksWitnessRecordBudget
namespace TwoPointCorrelations

open Filter

def witnessRecordBudget (D J M n : ℕ) : ℕ := D * (J + M) + D + n

lemma witnessRecordBudget_slots (D J M n r : ℕ) (hr : r ≤ D) :
    r * (J + M) ≤ witnessRecordBudget D J M n := by
  exact (Nat.mul_le_mul_right (J + M) hr).trans (by unfold witnessRecordBudget; omega)

lemma eventually_witnessRecordBudget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ D J M n : ℕ,
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (n : ℝ) ≤ 4 * L → (witnessRecordBudget D J M n : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (16 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (64 : ℝ), hsmall] with L hL hlog
  intro D J M n hD hJM hn
  have hLp : 0 < L := by linarith
  have hlogpos : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hlogpos, Real.norm_eq_abs,
    Real.rpow_one, abs_of_pos hLp] at hlog
  have hbudget : C * Real.log L ≤ L / 16 := by
    have hh : 16 * (C + 1) * Real.log L ≤ L := by
      have ht := hlog
      rw [one_div, inv_mul_eq_div] at ht
      simpa only [mul_comm] using
        (le_div_iff₀ (show 0 < 16 * (C + 1) by positivity)).mp ht
    nlinarith
  have hslots : (D : ℝ) * ((J + M : ℕ) : ℝ) ≤ L ^ (2 : ℕ) / 4 := by
    have hj : ((J + M : ℕ) : ℝ) ≤ L / 16 := hJM.trans hbudget
    have hm := mul_le_mul hD hj (Nat.cast_nonneg _) (by positivity : 0 ≤ 4 * L)
    nlinarith
  unfold witnessRecordBudget
  push_cast
  push_cast at hslots
  nlinarith

end TwoPointCorrelations
end MWalksWitnessRecordBudget

section MWalksWitnessSystemDecoding
namespace TwoPointCorrelations

structure PackedPrimeRelation (ι : Type*) where
  Term : Type
  [termFintype : Fintype Term]
  monomial : Term → PrimeMonomial ι

instance {ι : Type*} (R : PackedPrimeRelation ι) : Fintype R.Term := R.termFintype

namespace WitnessSystemData

variable {n N : ℕ} {ι : Type*} [DecidableEq ι]

abbrev selected (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).1
abbrev control (d : WitnessSystemData n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev partner (d : WitnessSystemData n N ι) (i : d.chosen) : Fin n := (d.slot i).2.2.1
abbrev left (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
abbrev departure (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.1
abbrev partnerDeparture (d : WitnessSystemData n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.2

def relation (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (i : d.chosen) : PackedPrimeRelation ι :=
  if d.mode.val < 2 then {
    Term := Fin (word i).word.length
    termFintype := inferInstance
    monomial := (word i).intervalRelation h (d.left i) (d.right i) }
  else if d.mode.val = 2 then {
    Term := Fin main.word.length ⊕ (Fin (word i).word.length ⊕ Fin (word (d.partner i)).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word i) (word (d.partner i)) h
      (d.left i) (d.right i) (d.departure i) (d.partnerDeparture i) }
  else {
    Term := Fin main.word.length ⊕ (Fin (word (d.partner i)).word.length ⊕ Fin (word i).word.length)
    termFintype := inferInstance
    monomial := comparisonRelation main (word (d.partner i)) (word i) h
      (d.left i) (d.right i) (d.partnerDeparture i) (d.departure i) }

noncomputable abbrev chosenOrder (d : WitnessSystemData n N ι) : LinearOrder d.chosen :=
  if d.mode.val % 2 = 0 then inferInstance
  else (inferInstance : LinearOrder (OrderDual d.chosen))

def Triangular (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) : Prop :=
  (∀ i, d.control i ≠ d.selected i) ∧
    ∀ i j, @LT.lt d.chosen d.chosenOrder.toLT i j →
      d.selected j ∉ primeRelationSupport (d.relation main word h i).monomial ∧
        d.control i ≠ d.selected j

def Holds (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i, primeRelationEvent (d.relation main word h i).monomial (d.selected i) (d.control i) x

noncomputable def toSystem (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (ht : d.Triangular main word h) :
    OrderedPrimeSystem ι where
  Index := d.chosen
  indexFintype := inferInstance
  indexOrder := d.chosenOrder
  Term i := (d.relation main word h i).Term
  termFintype i := (d.relation main word h i).termFintype
  relation i := (d.relation main word h i).monomial
  selected := d.selected
  control := d.control
  control_ne := ht.1
  triangular := ht.2

@[simp] lemma toSystem_size (d : WitnessSystemData n N ι) (main : LabeledPrimeWord ι)
    (word : Fin n → LabeledPrimeWord ι) (h : ℕ) (ht : d.Triangular main word h) :
    (d.toSystem main word h ht).size = d.chosen.card := by
  exact Fintype.card_coe d.chosen

end WitnessSystemData

end TwoPointCorrelations
end MWalksWitnessSystemDecoding

section MWalksWitnessMetadata
namespace TwoPointCorrelations

open Finset

lemma internal_witness_metadata {n N h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (R : Finset (Fin n)) (reverse : Bool)
    (selected control : R → ι) (left right : R → ℕ)
    (hleft : ∀ i, left i ≤ N) (hright : ∀ i, right i ≤ N)
    (hcontrol : ∀ i, control i ≠ selected i)
    (htriangular : ∀ i j : R, (if reverse then j.val < i.val else i.val < j.val) →
      selected j ∉ primeRelationSupport ((word i).intervalRelation h (left i) (right i)) ∧
        control i ≠ selected j)
    (value : ι → ℕ)
    (hholds : ∀ i : R, primeRelationEvent ((word i).intervalRelation h (left i) (right i))
      (selected i) (control i) (fun z => (value z : ℤ))) :
    ∃ d : WitnessSystemData n N ι, d.chosen = R ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  let d : WitnessSystemData n N ι := {
    mode := if reverse then 1 else 0
    chosen := R
    slot := fun i => (selected i, control i, i.val,
      ⟨left i, Nat.lt_succ_of_le (hleft i)⟩, ⟨right i, Nat.lt_succ_of_le (hright i)⟩, 0, 0) }
  refine ⟨d, rfl, ?_, ?_⟩
  · cases reverse <;> exact ⟨hcontrol, htriangular⟩
  · cases reverse <;> exact hholds

theorem witness_system_metadata {n K h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (ForwardProhibited h s supply) (word i).word)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ (word i).word → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i).word p j →
      ¬p ∣ h ∧ ∀ t ∈ (word i).word, ¬p ∣ t.padding)
    (hmark : ∀ i, value (mark i) ∈ wordPrimeSupport (word i).word)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ wordPrimeSupport (word j).word)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + wordDisplacement h
      (main.word.take (attachment i))) (word i).word) :
    ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  classical
  obtain ⟨R, hRK, hcase⟩ := select_witness_relations (fun i => (word i).word)
    (fun i => value (mark i)) attachment position hsize hminimal hsq hcard hsupport hmark hprivate
  rcases hcase with hbefore | hafter | hearlier | hlater
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_before_labels (fun i => (word i).word)
      R hsq hbefore
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : R => word i) h value hinj hprime
        (fun i => hw i) (fun i => hsq i) active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R false selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · obtain ⟨active, _, hactive, hfresh⟩ := select_fresh_after_labels (fun i => (word i).word)
      R hsq hafter
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      select_internal_relations (fun i : OrderDual R => word (OrderDual.ofDual i).val) h value hinj hprime
        (fun i => hw (OrderDual.ofDual i).val) (fun i => hsq (OrderDual.ofDual i).val)
        active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := internal_witness_metadata main word R true selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · have hdata (i : R) := (hearlier i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hearlier i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_earlier_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 2
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2
  · have hdata (i : R) := (hlater i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hlater i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (mem_wordPrimeSupport_iff _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := select_later_comparison_relations main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : WitnessSystemData n N ι := {
      mode := 3
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2

end TwoPointCorrelations
end MWalksWitnessMetadata

section MWalksWitnessMetadataBounds
namespace TwoPointCorrelations

open Finset
open scoped Classical

private lemma nonnegative_cover_sum {A I : Type*} [Fintype A] [Fintype I]
    (weight : A → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (E : A → Prop) (F : I → A → Prop) (hcover : ∀ x, E x → ∃ i, F i x) :
    (∑ x, if E x then weight x else 0) ≤
      ∑ i, ∑ x, if F i x then weight x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · obtain ⟨i, hi⟩ := hcover x hx
    simp only [hx, ite_true]
    have hs := single_le_sum (f := fun i => if F i x then weight x else 0)
      (fun j _ => by split_ifs; exact hw x; exact le_rfl) (mem_univ i)
    simpa only [hi, ite_true] using hs
  · simp only [hx, ite_false]
    exact sum_nonneg (fun i _ => by split_ifs; exact hw x; exact le_rfl)

theorem witness_metadata_reciprocal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n N K h : ℕ) (main : LabeledPrimeWord ι) (word : Fin n → LabeledPrimeWord ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ primeHarmonicMass P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ x : ι → P, if ∃ d : WitnessSystemData n N ι,
      K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card (WitnessSystemData n N ι) : ℝ) * primeHarmonicMass P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let D := {d : WitnessSystemData n N ι // K ≤ d.chosen.card ∧ d.Triangular main word h}
  let system (d : D) : OrderedPrimeSystem ι := d.val.toSystem main word h d.property.2
  have hcover (x : ι → P)
      (hx : ∃ d : WitnessSystemData n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (integerPrimeAssignment Subtype.val x)) :
      ∃ d : D, (system d).Holds (integerPrimeAssignment Subtype.val x) := by
    obtain ⟨d, hd, ht, hh⟩ := hx
    exact ⟨⟨d, hd, ht⟩, hh⟩
  have hu := nonnegative_cover_sum (fun x : ι → P => ∏ z, ((x z).val : ℝ)⁻¹)
    (fun _ => by positivity) _
    (fun d : D => fun x : ι → P => (system d).Holds (integerPrimeAssignment Subtype.val x)) hcover
  have hs := singleton_family_bound system K
    (fun d => by simpa only [system, WitnessSystemData.toSystem_size] using d.property.1)
    P hP hV H B hH hB hlo hhi hdelta (fun _ => 1) (fun _ => by positivity)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  refine le_trans ?_ (hs.trans ?_)
  · convert hu using 1
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · have hc : Fintype.card D ≤ Fintype.card (WitnessSystemData n N ι) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith) _))
      (by positivity)

end TwoPointCorrelations
end MWalksWitnessMetadataBounds

section MWalksWordResampling
namespace TwoPointCorrelations

open Finset

namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

structure PatternEquiv (w v : LabeledPrimeWord ι) where
  index : Fin w.word.length ≃ Fin v.word.length
  index_val : ∀ i, (index i).val = i.val
  monomial : ∀ h i, v.monomial h (index i) = w.monomial h i

omit [DecidableEq ι] in
lemma PatternEquiv.interval {w v : LabeledPrimeWord ι} (e : PatternEquiv w v)
    (h a b : ℕ) (i : Fin w.word.length) :
    v.intervalRelation h a b (e.index i) = w.intervalRelation h a b i := by
  simp only [intervalRelation, e.index_val, e.monomial]

def resample (w : LabeledPrimeWord ι) (value : ι → ℕ) : LabeledPrimeWord ι where
  word := List.ofFn (fun i : Fin w.word.length =>
    ⟨(w.word[i.val]'i.isLt).forward, ∏ z ∈ w.labels i, value z,
      (w.word[i.val]'i.isLt).padding⟩)
  labels i := w.labels ⟨i.val, by simpa using i.isLt⟩

omit [DecidableEq ι] in
@[simp] lemma resample_length (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    (w.resample value).word.length = w.word.length := by
  simp [resample]

omit [DecidableEq ι] in
lemma resample_realizes (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    (w.resample value).Realizes value := by
  intro i
  simp [resample, List.getElem_ofFn]

def resamplePattern (w : LabeledPrimeWord ι) (value : ι → ℕ) :
    PatternEquiv w (w.resample value) where
  index := finCongr (w.resample_length value).symm
  index_val _ := rfl
  monomial h i := by
    simp only [monomial, resample, List.getElem_ofFn]
    rfl

end LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def comparisonIndexEquiv {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') :
    (Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) ≃
      (Fin main'.word.length ⊕ (Fin wi'.word.length ⊕ Fin wj'.word.length)) :=
  Equiv.sumCongr hm.index (Equiv.sumCongr hi.index hj.index)

lemma comparisonRelation_pattern {main wi wj main' wi' wj' : LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hi : LabeledPrimeWord.PatternEquiv wi wi')
    (hj : LabeledPrimeWord.PatternEquiv wj wj') (h a b r s : ℕ)
    (i : Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) :
    comparisonRelation main' wi' wj' h a b r s (comparisonIndexEquiv hm hi hj i) =
      comparisonRelation main wi wj h a b r s i := by
  rcases i with i | i | i
  · exact hm.interval h a b i
  · exact hi.interval h 0 r i
  · change PrimeMonomial.mk (-(wj'.intervalRelation h 0 s (hj.index i)).coefficient)
        (wj'.intervalRelation h 0 s (hj.index i)).labels = _
    rw [hj.interval h 0 s i]
    rfl

namespace WitnessSystemData

variable {n N : ℕ}

theorem relationPattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) (i : d.chosen) :
    (∃ e : (d.relation main word h i).Term ≃ (d.relation main' word' h i).Term,
      ∀ t, (d.relation main' word' h i).monomial (e t) = (d.relation main word h i).monomial t) := by
  rcases d with ⟨mode, chosen, slot⟩
  fin_cases mode
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨comparisonIndexEquiv hm (hw i) (hw (slot i).2.2.1),
      comparisonRelation_pattern hm (hw i) (hw (slot i).2.2.1) _ _ _ _ _⟩
  · exact ⟨comparisonIndexEquiv hm (hw (slot i).2.2.1) (hw i),
      comparisonRelation_pattern hm (hw (slot i).2.2.1) (hw i) _ _ _ _ _⟩

lemma holds_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) (x : ι → ℤ) :
    d.Holds main' word' h x ↔ d.Holds main word h x := by
  unfold Holds
  apply forall_congr'
  intro i
  obtain ⟨e, he⟩ := d.relationPattern hm hw h i
  exact primeRelationEvent_reindex e _ _ he _ _ _

lemma triangular_pattern (d : WitnessSystemData n N ι)
    {main main' : LabeledPrimeWord ι} {word word' : Fin n → LabeledPrimeWord ι}
    (hm : LabeledPrimeWord.PatternEquiv main main')
    (hw : ∀ i, LabeledPrimeWord.PatternEquiv (word i) (word' i)) (h : ℕ) :
    d.Triangular main' word' h ↔ d.Triangular main word h := by
  have hs (i : d.chosen) : primeRelationSupport (d.relation main' word' h i).monomial =
      primeRelationSupport (d.relation main word h i).monomial := by
    obtain ⟨e, he⟩ := d.relationPattern hm hw h i
    exact primeRelationSupport_reindex e _ _ he
  simp only [Triangular, hs]

end WitnessSystemData

end TwoPointCorrelations
end MWalksWordResampling

section MBoundsLabeledWordSegments
namespace TwoPointCorrelations
namespace LabeledPrimeWord

variable {ι : Type*} [DecidableEq ι]

def segment (w : LabeledPrimeWord ι) (a n : ℕ) : LabeledPrimeWord ι where
  word := (w.word.drop a).take n
  labels i := w.labels ⟨a + i.val, by
    have hi : i.val < min n (w.word.length - a) := by
      simpa only [List.length_take, List.length_drop] using i.isLt
    have := (lt_min_iff.mp hi).2
    omega⟩

omit [DecidableEq ι] in
@[simp] lemma segment_length (w : LabeledPrimeWord ι) (a n : ℕ) :
    (w.segment a n).word.length = min n (w.word.length - a) := by
  simp only [segment, List.length_take, List.length_drop]

omit [DecidableEq ι] in
lemma segment_resample_word (w : LabeledPrimeWord ι) (a n : ℕ) (value : ι → ℕ) :
    ((w.segment a n).resample value).word = ((w.resample value).word.drop a).take n := by
  apply List.ext_getElem
  · simp only [resample_length, segment_length, List.length_take, List.length_drop]
  · intro i hi hj
    have hi' : i < ((w.word.drop a).take n).length := by
      simpa only [resample_length, segment] using hi
    have hj' : a + i < w.word.length := by
      have ht : i < min n (w.word.length - a) := by
        simpa only [List.length_take, List.length_drop] using hi'
      have := (lt_min_iff.mp ht).2
      omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [resample, List.getElem_ofFn]
    change (⟨(((w.word.drop a).take n)[i]'hi').forward,
      ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
      (((w.word.drop a).take n)[i]'hi').padding⟩ : SignedStep) =
      ⟨(w.word[a + i]'hj').forward, ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
        (w.word[a + i]'hj').padding⟩
    simp only [List.getElem_take, List.getElem_drop]

end LabeledPrimeWord
end TwoPointCorrelations
end MBoundsLabeledWordSegments

section MBoundsPrimeSlotClasses
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace CrudeWordCode

variable {R N : ℕ}

def recordedSlots (c : CrudeWordCode R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)

def KindConsistent (c : CrudeWordCode R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j

def RowInjective (c : CrudeWordCode R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.recordedSlots i b)

def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)

def tupleLabels (c : CrudeWordCode R N R) (i : Fin R) : Finset c.tupleClasses :=
  ((c.recordedSlots i false).image c.classAt).subtype (fun z => z ∈ c.tupleClasses)

lemma classAt_mem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = false) : c.classAt j ∈ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  exact (hc j).trans hj

lemma classAt_notMem_tupleClasses (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = true) : c.classAt j ∉ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  rw [hc j, hj]
  decide

lemma tuple_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (i : Fin R) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i false,
      joinCoordinates c.tupleClasses a b (c.classAt j)) =
        ∏ z ∈ c.tupleLabels i, a z := by
  let f (j : Fin N) (hj : j ∈ c.recordedSlots i false) : c.tupleClasses :=
    ⟨c.classAt j, c.classAt_mem_tupleClasses hc j (mem_filter.mp hj).2.2⟩
  apply prod_bij f
  · intro j hj
    exact mem_subtype.mpr (mem_image.mpr ⟨j, hj, rfl⟩)
  · intro j hj k hk he
    exact hi i false hj hk (congrArg (fun z : c.tupleClasses => z.val.val) he)
  · intro z hz
    obtain ⟨j, hj, he⟩ := mem_image.mp (mem_subtype.mp hz)
    exact ⟨j, hj, Subtype.ext he⟩
  · intro j hj
    exact joinCoordinates_mem c.tupleClasses a b (f j hj)

lemma padding_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (i : Fin R) (a a' : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a b (c.classAt j)) =
      ∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a' b (c.classAt j) := by
  apply prod_congr rfl
  intro j hj
  have hn := c.classAt_notMem_tupleClasses hc j (mem_filter.mp hj).2.2
  simp only [joinCoordinates, hn, dite_false]

def labeledWord (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) : LabeledPrimeWord c.tupleClasses where
  word := c.numericalWord (joinCoordinates c.tupleClasses (fun _ => 1) b)
  labels i := c.tupleLabels ⟨i.val, by
    exact lt_of_lt_of_eq i.isLt (numericalWord_length c _)⟩

lemma labeledWord_length (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (c.labeledWord b).word.length = R := c.numericalWord_length _

theorem labeledWord_resample (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    ((c.labeledWord b).resample a).word =
      c.numericalWord (joinCoordinates c.tupleClasses a b) := by
  apply List.ext_getElem
  · rw [LabeledPrimeWord.resample_length, labeledWord_length, numericalWord_length]
  · intro i hi₁ hi₂
    have hiR : i < R := by simpa only [numericalWord_length] using hi₂
    let j : Fin R := ⟨i, hiR⟩
    have hp := c.padding_product hc j (fun _ => 1) a b
    have ht := c.tuple_product hc hi j a b
    have hf := c.numericalWord_get (joinCoordinates c.tupleClasses (fun _ => 1) b) j
    simp only [LabeledPrimeWord.resample, List.getElem_ofFn, labeledWord]
    rw [c.numericalWord_get _ j]
    congr 1
    · exact congrArg SignedStep.forward hf
    · exact ht.symm
    · exact (congrArg SignedStep.padding hf).trans hp

end CrudeWordCode

end TwoPointCorrelations
end MBoundsPrimeSlotClasses

section MBoundsActualSlotClasses
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace PrimeSlotData

variable {R N : ℕ}

lemma code_value_injective (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.code_class_eq_iff i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.code_class_prime i).symm.trans (he.trans
    (a.code_class_prime j))

lemma code_value_image (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.code_class_prime i⟩

lemma code_kindConsistent (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.code_class_prime j)

lemma code_rowInjective (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.code_class_eq_iff i j).mp he)

end PrimeSlotData

variable {R : ℕ}

lemma actualSlot_eq_of_data (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp

lemma actualSlot_kind_of_prime (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (s t : ActualPrimeSlot w) (hp : actualSlotPrime w s = actualSlotPrime w t) :
    actualSlotKind w s = actualSlotKind w t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩
  · rfl
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd i j)) p.property
      (by simpa only [hp] using q.property))
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd j i)) q.property
      (by simpa only [← hp] using p.property))
  · rfl

theorem actualPrimeSlotData_code_kindConsistent (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (actualPrimeSlotData w).code.KindConsistent := by
  apply PrimeSlotData.code_kindConsistent
  intro i j hp
  exact actualSlot_kind_of_prime w hd _ _ hp

theorem actualPrimeSlotData_code_rowInjective (w : Fin R → SignedStep) :
    (actualPrimeSlotData w).code.RowInjective := by
  apply PrimeSlotData.code_rowInjective
  intro i j hr hk hp
  apply (actualPrimeSlotEquiv w).symm.injective
  exact actualSlot_eq_of_data w _ _ hr hk hp

end TwoPointCorrelations
end MBoundsActualSlotClasses

section MBoundsActualCodeAssignments
namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {R : ℕ}

lemma actualSlotPrime_mem_tuplePool (w : Fin R → SignedStep) (P : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs

lemma actualSlotPrime_mem_paddingPool (w : Fin R → SignedStep) (Q : Finset ℕ)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property

lemma actualPrimeSlotData_prime_image (w : Fin R → SignedStep) :
    univ.image (actualPrimeSlotData w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(actualPrimeSlotEquiv w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨actualPrimeSlotEquiv w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((actualPrimeSlotEquiv w).symm (actualPrimeSlotEquiv w s)) = _
    rw [Equiv.symm_apply_apply]

lemma actualPrimeSlot_support (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    wordDivisorPrimeSupport (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [wordDivisorPrimeSupport, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact mem_image.mpr ⟨⟨i, Sum.inr ⟨p, hp⟩⟩, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨⟨i, Sum.inl ⟨p, hp⟩⟩, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨⟨i, p | p⟩, _, rfl⟩ := mem_image.mp hp
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inr p.property
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl p.property

theorem actual_code_reciprocal_weight (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (actualPrimeSlotData w).code.usedClasses,
      ((actualPrimeSlotData w).prime z.val : ℝ)⁻¹) =
      ∏ p ∈ wordDivisorPrimeSupport (List.ofFn w), (p : ℝ)⁻¹ := by
  rw [actualPrimeSlot_support w ht hq, ← actualPrimeSlotData_prime_image]
  rw [← PrimeSlotData.code_value_image, prod_image]
  exact fun z _ t _ h => (actualPrimeSlotData w).code_value_injective h

theorem actual_code_pool_assignments (w : Fin R → SignedStep) (P Q : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (actualPrimeSlotData w).code.tupleClasses → P,
      ∃ b : {z : (actualPrimeSlotData w).code.usedClasses //
        z ∉ (actualPrimeSlotData w).code.tupleClasses} → Q,
      joinCoordinates (actualPrimeSlotData w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (actualPrimeSlotData w).prime z.val := by
  let c := (actualPrimeSlotData w).code
  have htuple (z : c.tupleClasses) : (actualPrimeSlotData w).prime z.val.val ∈ P := by
    apply actualSlotPrime_mem_tuplePool w P hP
      ((actualPrimeSlotEquiv w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (actualPrimeSlotData w).prime z.val.val ∈ Q := by
    apply actualSlotPrime_mem_paddingPool w Q hQ
      ((actualPrimeSlotEquiv w).symm z.val.val)
    have hn : ¬c.2.2.2 z.val.val = false := by
      intro hz
      exact z.property (mem_filter.mpr ⟨mem_univ _, hz⟩)
    change c.2.2.2 z.val.val = true
    cases he : c.2.2.2 z.val.val <;> simp_all
  refine ⟨(fun z => ⟨_, htuple z⟩), (fun z => ⟨_, hpadding z⟩), ?_⟩
  funext z
  dsimp only [joinCoordinates]
  split_ifs <;> rfl

end TwoPointCorrelations
end MBoundsActualCodeAssignments

end DyadicChowlaOai007
