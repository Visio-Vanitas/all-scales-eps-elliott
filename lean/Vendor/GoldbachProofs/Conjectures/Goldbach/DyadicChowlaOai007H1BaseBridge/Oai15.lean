import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai13
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai14
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai15: 20 source units.
-/

namespace DyadicChowlaOai007

section MBoundsRunSegments
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in

theorem run_labels_injective {m n : ℕ} (label : Fin n → α)
    (hinterval : ∀ i j k : Fin n, i ≤ j → j ≤ k → label i = label k → label j = label i)
    (start : Fin m → Fin n) (hstart : StrictMono start)
    (hchange : ∀ i j : Fin m, i.val + 1 = j.val → label (start i) ≠ label (start j)) :
    Function.Injective (label ∘ start) := by
  have hless : ∀ i j : Fin m, i < j → label (start i) ≠ label (start j) := by
    intro i j hij heq
    let next : Fin m := ⟨i.val + 1, by omega⟩
    have hinext : i ≤ next := by change i.val ≤ i.val + 1; omega
    have hnextj : next ≤ j := by change i.val + 1 ≤ j.val; exact hij
    have hn := hinterval (start i) (start next) (start j)
      (hstart.monotone hinext) (hstart.monotone hnextj) heq
    exact hchange i next rfl hn.symm
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hless i j hij heq).elim
  · exact hij
  · exact (hless j i hji heq.symm).elim

omit [DecidableEq α] in
theorem fin_label_intervals {n : ℕ} (label : Fin n → α)
    (h : OccurrenceIntervals (fun p i => ∃ hi : i < n, label ⟨i, hi⟩ = p) 0 n) :
    ∀ i j k : Fin n, i ≤ j → j ≤ k → label i = label k → label j = label i := by
  intro i j k hij hjk heq
  obtain ⟨_, hj⟩ := h (label i) i j k (Nat.zero_le _) hij hjk k.isLt
    ⟨i.isLt, rfl⟩ ⟨k.isLt, heq.symm⟩
  exact hj

def omittedRunPositions {m : ℕ} (label : Fin m → α) (omitted : Finset α) : Finset (Fin m) :=
  univ.filter (fun i => label i ∈ omitted)

theorem omitted_runs_le {m : ℕ} (label : Fin m → α) (omitted : Finset α)
    (hinj : Function.Injective label) :
    (omittedRunPositions label omitted).card ≤ omitted.card := by
  apply card_le_card_of_injOn label
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i _ j _ hij
    exact hinj hij

def RegularRunStart {m : ℕ} (label : Fin m → α) (omitted : Finset α) (i : Fin m) : Prop :=
  label i ∉ omitted ∧ (i.val = 0 ∨ ∃ j : Fin m, j.val + 1 = i.val ∧ label j ∈ omitted)

noncomputable def regularRunStarts {m : ℕ} (label : Fin m → α) (omitted : Finset α) :
    Finset (Fin m) := by
  classical
  exact univ.filter (RegularRunStart label omitted)

theorem regular_segments_le {m : ℕ} (label : Fin m → α) (omitted : Finset α) :
    (regularRunStarts label omitted).card ≤ (omittedRunPositions label omitted).card + 1 := by
  classical
  let f : (regularRunStarts label omitted) → Option (omittedRunPositions label omitted) := fun i =>
    if hi : i.val.val = 0 then none else
      some ⟨(mem_filter.mp i.property).2.2.resolve_left hi |>.choose,
        mem_filter.mpr ⟨mem_univ _,
          ((mem_filter.mp i.property).2.2.resolve_left hi).choose_spec.2⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    by_cases hi : i.val.val = 0
    · by_cases hj : j.val.val = 0
      · exact hi.trans hj.symm
      · simp only [f, dite_eq_left hi, dite_eq_right hj] at hij
        cases hij
    · by_cases hj : j.val.val = 0
      · simp only [f, dite_eq_right hi, dite_eq_left hj] at hij
        cases hij
      · have hprev := congrArg (fun z : Option (omittedRunPositions label omitted) =>
          z.map (fun k => k.val.val)) hij
        simp only [f, dite_eq_right hi, dite_eq_right hj, Option.map_some, Option.some.injEq] at hprev
        have hip := ((mem_filter.mp i.property).2.2.resolve_left hi).choose_spec.1
        have hjp := ((mem_filter.mp j.property).2.2.resolve_left hj).choose_spec.1
        omega
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_option] using hc

theorem regular_segments_le_omitted_labels {m : ℕ} (label : Fin m → α)
    (omitted : Finset α) (hinj : Function.Injective label) :
    (regularRunStarts label omitted).card ≤ omitted.card + 1 :=
  (regular_segments_le label omitted).trans (Nat.add_le_add_right (omitted_runs_le label omitted hinj) 1)

theorem block_run_budgets {B : ℕ} (m : Fin B → ℕ)
    (label : ∀ b, Fin (m b) → α) (omitted : Finset α)
    (hinj : ∀ b, Function.Injective (label b)) :
    (∑ b, (omittedRunPositions (label b) omitted).card) ≤ omitted.card * B ∧
    (∑ b, (regularRunStarts (label b) omitted).card) ≤ (omitted.card + 1) * B := by
  constructor
  · calc
      _ ≤ ∑ _b : Fin B, omitted.card := sum_le_sum (fun b _ => omitted_runs_le _ _ (hinj b))
      _ = _ := by simp [mul_comm]
  · calc
      _ ≤ ∑ _b : Fin B, (omitted.card + 1) :=
        sum_le_sum (fun b _ => regular_segments_le_omitted_labels _ _ (hinj b))
      _ = _ := by simp [mul_comm]

end TwoPointCorrelations
end MBoundsRunSegments

section MBoundsCompressedRuns
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

theorem destutter'_eq_columnRunHeads (a : α) (l : List α) :
    l.destutter' (· ≠ ·) a = a :: columnRunHeads (l.map some) (some a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
      by_cases h : a = b
      · subst b
        simpa [List.destutter', columnRunHeads] using ih a
      · simpa [List.destutter', columnRunHeads, h] using congrArg (List.cons a) (ih b)

theorem columnRunHeads_eq_destutter (l : List α) :
    columnRunHeads (l.map some) none = l.destutter (· ≠ ·) := by
  cases l with
  | nil => rfl
  | cons a rest =>
      rw [List.destutter_cons', destutter'_eq_columnRunHeads]
      simp [columnRunHeads]

omit [DecidableEq α] in

theorem sublist_chain_nodup_of_intervals (l runs : List α) (hsub : runs.Sublist l)
    (hchain : runs.IsChain (· ≠ ·))
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) : runs.Nodup := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hchange : ∀ i j : Fin runs.length, i.val + 1 = j.val → l.get (e i) ≠ l.get (e j) := by
    intro i j hij
    rw [← he i, ← he j]
    have hj : i.val + 1 < runs.length := by omega
    have hc := (List.isChain_iff_getElem.mp hchain) i.val hj
    simpa only [List.get_eq_getElem, hij] using hc
  have hinj := run_labels_injective l.get hinterval e e.strictMono hchange
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  apply hinj
  change l.get (e i) = l.get (e j)
  rw [← he i, ← he j, hij]

theorem columnRunHeads_nodup (l : List α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    (columnRunHeads (l.map some) none).Nodup := by
  rw [columnRunHeads_eq_destutter]
  exact sublist_chain_nodup_of_intervals l _ (List.destutter_sublist (R := (· ≠ ·)) l)
    (List.isChain_destutter (R := (· ≠ ·)) l) hinterval

end TwoPointCorrelations
end MBoundsCompressedRuns

section MBoundsRunCoverage
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

theorem columnRunHeads_cover (l : List α) (previous : Option α) (a : α) (ha : a ∈ l) :
    previous = some a ∨ a ∈ columnRunHeads (l.map some) previous := by
  induction l generalizing previous with
  | nil => simp at ha
  | cons b rest ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases hp : previous = some a
        · exact Or.inl hp
        · exact Or.inr (by simp [columnRunHeads, hp])
      · rcases ih (some b) ha with heq | hm
        · have hab : b = a := Option.some.inj heq
          subst b
          by_cases hp : previous = some a
          · exact Or.inl hp
          · exact Or.inr (by simp [columnRunHeads, hp])
        · exact Or.inr (by
            simp only [List.map_cons, columnRunHeads]
            split_ifs <;> simp [hm])

theorem mem_columnRunHeads (l : List α) (a : α) (ha : a ∈ l) :
    a ∈ columnRunHeads (l.map some) none := by
  exact (columnRunHeads_cover l none a ha).resolve_left (by simp)

omit [DecidableEq α] in

theorem partitionColumnRuns_regular_cover (omitted : α → Bool) (runs : List α)
    (a : α) (ha : a ∈ runs) (hregular : omitted a = false) :
    ∃ segment, Sum.inl segment ∈ partitionColumnRuns omitted runs ∧ a ∈ segment := by
  have hflat : a ∈ (partitionColumnRuns omitted runs).flatMap (Sum.elim id List.singleton) := by
    rwa [partitionColumnRuns_flatten]
  obtain ⟨piece, hp, ha⟩ := List.mem_flatMap.mp hflat
  cases piece with
  | inl segment => exact ⟨segment, hp, ha⟩
  | inr b =>
      have hab : a = b := List.mem_singleton.mp ha
      subst b
      have hm : a ∈ (partitionColumnRuns omitted runs).filterMap (Sum.elim (fun _ => none) some) :=
        List.mem_filterMap.mpr ⟨.inr a, hp, rfl⟩
      rw [partitionColumnRuns_omitted] at hm
      have ht := (List.mem_filter.mp hm).2
      simp [hregular] at ht

end TwoPointCorrelations
end MBoundsRunCoverage

section MWalksClosedWalkNormalization
namespace TwoPointCorrelations

open scoped Classical

noncomputable def scalarWalkProduct (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (n : ℤ) : List SignedStep → ℝ
  | [] => 1
  | a :: w => weight a n * scalarWalkProduct h weight (n + a.displacement h) w

lemma scalarWalkProduct_mul (h : ℕ) (a b : SignedStep → ℤ → ℝ)
    (n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h (fun t x => a t x * b t x) n w =
      scalarWalkProduct h a n w * scalarWalkProduct h b n w := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t w ih => simp only [scalarWalkProduct, ih]; ring

lemma scalarWalkProduct_congr (h : ℕ) {a b : SignedStep → ℤ → ℝ}
    (hab : ∀ t x, a t x = b t x) (n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h a n w = scalarWalkProduct h b n w := by
  have he : a = b := funext (fun t => funext (hab t))
  rw [he]

theorem scalarWalkProduct_normalize (h : ℕ) (a : SignedStep → ℤ → ℝ)
    (g : ℤ → ℝ) (hg : ∀ n, g n ≠ 0) (n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w *
        g n / g (n + wordDisplacement h w) := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct, hg]
  | cons t w ih =>
      rw [scalarWalkProduct, ih, scalarWalkProduct, wordDisplacement_cons]
      rw [← add_assoc]
      field_simp [hg n, hg (n + t.displacement h),
        hg (n + t.displacement h + wordDisplacement h w)]

theorem scalarWalkProduct_closed_normalize (h : ℕ) (a : SignedStep → ℤ → ℝ)
    (g : ℤ → ℝ) (hg : ∀ n, g n ≠ 0) (n : ℤ) (w : List SignedStep)
    (hclosed : wordDisplacement h w = 0) :
    scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w := by
  rw [scalarWalkProduct_normalize h a g hg, hclosed, add_zero, mul_div_cancel_right₀ _ (hg n)]

theorem signedIntegerWeight_closed_normalize (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (center : SignedStep → ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : ℕ)) = center t z)
    (hclosed : wordDisplacement h w = 0) :
    scalarWalkProduct h (fun t x =>
      signedIntegerWeight Q u (eligible t) g (center t) L K (extra t) h t x) n w =
      scalarWalkProduct h (fun t x =>
        if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
        then L * u t.padding * center t x / (g x) ^ 2 else 0) n w := by
  let a : SignedStep → ℤ → ℝ := fun t x =>
    if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
    then L * u t.padding * center t x else 0
  calc
    _ = scalarWalkProduct h (fun t x => a t x / (g x * g (x + t.displacement h))) n w := by
      apply scalarWalkProduct_congr
      intro t x
      rw [signedIntegerWeight_departure Q u (eligible t) g (center t) L K (extra t) h t x
        (hperiod t)]
      dsimp only [a]
      split_ifs <;> simp
    _ = scalarWalkProduct h (fun t x => a t x / (g x) ^ 2) n w :=
      scalarWalkProduct_closed_normalize h a g hg n w hclosed
    _ = _ := by
      apply scalarWalkProduct_congr
      intro t x
      dsimp only [a]
      split_ifs <;> simp

end TwoPointCorrelations
end MWalksClosedWalkNormalization

section MBoundsPaddingWordSum
namespace TwoPointCorrelations

open Finset

noncomputable def paddingWordWeight (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) : {m : ℕ} → ℕ → ℤ → (Fin m → Q) → ℝ
  | 0, _, _, _ => 1
  | _m + 1, i, n, q => weight i n (q 0).val *
      paddingWordWeight Q weight next (i + 1) (next i n (q 0).val) (Fin.tail q)

theorem paddingMass_eq_sum_words (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (m i : ℕ) (n : ℤ) :
    paddingMass Q weight next m i n = ∑ q : Fin m → Q, paddingWordWeight Q weight next i n q := by
  classical
  induction m generalizing i n with
  | zero => simp [paddingMass, paddingWordWeight]
  | succ m ih =>
      rw [paddingMass, sum_fin_cons, ← sum_coe_sort Q]
      apply sum_congr rfl
      intro q _
      rw [ih, mul_sum]
      apply sum_congr rfl
      intro tail _
      simp only [paddingWordWeight, Fin.cons_zero, Fin.tail_cons]

theorem retained_padding_word_sum_le (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (next : ℕ → ℤ → ℕ → ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (m i : ℕ) (n : ℤ) :
    (∑ q : Fin m → Q, paddingWordWeight Q
      (fun i n q => retainedPaddingAtom Q u (eligible i) g L K (extra i) n q)
      next i n q) ≤ K ^ m := by
  rw [← paddingMass_eq_sum_words]
  apply paddingMass_le Q _ next K hK
  · intro i n q hq
    exact retainedPaddingAtom_nonneg Q u (eligible i) g L K (extra i) n q hL.le (hu q hq)
  · intro i n
    exact retainedPaddingAtom_sum_le Q u (eligible i) g L K (extra i) n hL hK

end TwoPointCorrelations
end MBoundsPaddingWordSum

section MWalksClosedPathProduct
namespace TwoPointCorrelations

lemma scalarWalkProduct_append (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (n : ℤ) (u v : List SignedStep) :
    scalarWalkProduct h weight n (u ++ v) =
      scalarWalkProduct h weight n u *
        scalarWalkProduct h weight (n + wordDisplacement h u) v := by
  induction u generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t u ih =>
      simp only [List.cons_append, scalarWalkProduct, ih, wordDisplacement_cons]
      rw [← add_assoc]
      ring

lemma scalarWalkProduct_reverse (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h weight (n + wordDisplacement h w) (reverseWord w) =
      scalarWalkProduct h weight n w := by
  induction w generalizing n with
  | nil => simp [scalarWalkProduct]
  | cons t w ih =>
      rw [wordDisplacement_cons, reverseWord_cons, scalarWalkProduct_append]
      rw [show n + (t.displacement h + wordDisplacement h w) =
        (n + t.displacement h) + wordDisplacement h w by ring, ih]
      rw [wordDisplacement_reverseWord]
      have he : n + t.displacement h + wordDisplacement h w + -wordDisplacement h w =
          n + t.displacement h := by ring
      rw [he]
      simp only [scalarWalkProduct, hflip, mul_one]
      ring

theorem scalarWalkProduct_closed_pair (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : ℤ) (u v : List SignedStep)
    (hend : wordDisplacement h u = wordDisplacement h v) :
    scalarWalkProduct h weight n u * scalarWalkProduct h weight n v =
      scalarWalkProduct h weight n (u ++ reverseWord v) := by
  rw [scalarWalkProduct_append, hend, scalarWalkProduct_reverse h weight hflip]

theorem signedIntegerWeight_closed_pair (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (h : ℕ) (n : ℤ) (v w : List SignedStep)
    (hend : wordDisplacement h v = wordDisplacement h w) :
    scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t) n v *
      scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t) n w =
      scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
        (center t.tuple) L K (extra t.tuple) h t)
        n (v ++ reverseWord w) :=
  scalarWalkProduct_closed_pair h _
    (fun t x => signedIntegerWeight_flip Q u (eligible t.tuple) g (center t.tuple)
      L K (extra t.tuple) h t x) n v w hend

end TwoPointCorrelations
end MWalksClosedPathProduct

section MBoundsIntegerPathProduct
namespace TwoPointCorrelations

open scoped Classical

variable {D V : Type*}

noncomputable def integerStepMask (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
    integerShiftNext Q tuple h e x ∈ Set.range embed then 1 else 0

noncomputable def integerPathMask (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) :
    {k : ℕ} → D × ℤ → (Fin k → D × (Q × Bool)) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, w =>
      integerStepMask embed Q tuple h gate (w 0) x *
        integerPathMask embed Q tuple h gate (integerShiftNext Q tuple h (w 0) x) (Fin.tail w)

lemma integerPathMask_zero_or_one (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    {k : ℕ} (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    integerPathMask embed Q tuple h gate x w = 0 ∨
      integerPathMask embed Q tuple h gate x w = 1 := by
  induction k generalizing x with
  | zero => exact Or.inr rfl
  | succ k ih =>
      simp only [integerPathMask, integerStepMask]
      split_ifs
      · simpa only [one_mul] using ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w)
      · exact Or.inl (zero_mul _)

variable [Fintype V] [DecidableEq D]

lemma retained_integerShiftWeight_eq_mask (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (u : ℕ → ℝ) (eligible : D → ℕ → Prop)
    (g : ℤ → ℝ) (center : D → ℤ → ℝ) (L K : ℝ) (extra : D → ℤ → Prop)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (e : D × (Q × Bool)) (x : D × ℤ) :
    retainedShiftWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) e x =
    integerStepMask embed Q tuple h gate e x *
      signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
        ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 := by
  unfold integerStepMask
  by_cases hc : x.1 ≠ e.1
  · by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2
    · by_cases hr : integerShiftNext Q tuple h e x ∈ Set.range embed
      · simp [retainedShiftWeight, integerShiftWeight, hc, hg, hr]
      · simp [retainedShiftWeight, hc, hg, hr]
    · simp [retainedShiftWeight, integerShiftWeight, hc, hg]
  · simp [retainedShiftWeight, integerShiftWeight, hc]

theorem integerShiftWord_eq_mask_product (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
          (center t.tuple) L K (extra t.tuple) h t) x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [shiftWordWeight, retained_integerShiftWeight_eq_mask, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

theorem integerShiftWord_pair_product (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) {k : ℕ}
    (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h gate) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h (fun t => signedIntegerWeight Q u (eligible t.tuple) g
          (center t.tuple) L K (extra t.tuple) h t) x.2
          (integerStepWord Q tuple a ++ reverseWord (integerStepWord Q tuple b)) := by
  have he := congrArg (fun y : D × ℤ => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := by omega
  rw [integerShiftWord_eq_mask_product, integerShiftWord_eq_mask_product]
  rw [← signedIntegerWeight_closed_pair Q u eligible g center L K extra h x.2 _ _ hd]
  ring

end TwoPointCorrelations
end MBoundsIntegerPathProduct

section MBoundsIntegerVertexMask
namespace TwoPointCorrelations

open scoped Classical

variable {D V : Type*}

def integerVertexGate (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (d : D) (n m : ℤ) : Prop := gate d n m ∧ keep n ∧ keep m

noncomputable def vertexIndicator (keep : ℤ → Prop) (n : ℤ) : ℝ :=
  if keep n then 1 else 0

lemma integerStepMask_vertex (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ) :
    integerStepMask embed Q tuple h (integerVertexGate gate keep) e x =
      integerStepMask embed Q tuple h gate e x *
        (vertexIndicator keep x.2 * vertexIndicator keep (integerShiftNext Q tuple h e x).2) := by
  by_cases hc : x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
      integerShiftNext Q tuple h e x ∈ Set.range embed
  · by_cases hx : keep x.2 <;> by_cases hy : keep (integerShiftNext Q tuple h e x).2 <;>
      simp [integerStepMask, integerVertexGate, vertexIndicator, hc.1, hc.2.1, hc.2.2, hx, hy]
  · have hbad : ¬(x.1 ≠ e.1 ∧
        integerVertexGate gate keep e.1 x.2 (integerShiftNext Q tuple h e x).2 ∧
        integerShiftNext Q tuple h e x ∈ Set.range embed) := by
      rintro ⟨hcopy, hgate, hrange⟩
      exact hc ⟨hcopy, hgate.1, hrange⟩
    simp only [integerStepMask, ite_eq_right hc, ite_eq_right hbad, zero_mul]

theorem integerPathMask_vertex (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    {k : ℕ} (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    integerPathMask embed Q tuple h (integerVertexGate gate keep) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h (fun t n => vertexIndicator keep n *
          vertexIndicator keep (n + t.displacement h)) x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [integerPathMask, integerStepMask_vertex, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

lemma vertex_edge_flip (h : ℕ) (keep : ℤ → Prop) (t : SignedStep) (n : ℤ) :
    (vertexIndicator keep (n + t.displacement h) *
      vertexIndicator keep (n + t.displacement h + t.flip.displacement h)) =
      vertexIndicator keep n * vertexIndicator keep (n + t.displacement h) := by
  rw [SignedStep.displacement_flip]
  have he : n + t.displacement h + -t.displacement h = n := by ring
  rw [he, mul_comm]

theorem integerPathMask_closed_vertex_pair (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    {k : ℕ} (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    integerPathMask embed Q tuple h (integerVertexGate gate keep) x a *
      integerPathMask embed Q tuple h (integerVertexGate gate keep) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h (fun t n => vertexIndicator keep n *
          vertexIndicator keep (n + t.displacement h)) x.2
          (integerClosedWordCode Q tuple (a, b)) := by
  have he := congrArg (fun y : D × ℤ => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := by omega
  rw [integerPathMask_vertex, integerPathMask_vertex]
  unfold integerClosedWordCode
  rw [← scalarWalkProduct_closed_pair h _ (vertex_edge_flip h keep) x.2 _ _ hd]
  ring

end TwoPointCorrelations
end MBoundsIntegerVertexMask

section MBoundsShiftedIntegerPaths
namespace TwoPointCorrelations

open scoped Classical

variable {D V : Type*}

lemma scalarWalkProduct_translate (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (c n : ℤ) (w : List SignedStep) :
    scalarWalkProduct h (fun t z => weight t (z + c)) n w =
      scalarWalkProduct h weight (n + c) w := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih =>
      simp only [scalarWalkProduct, ih]
      rw [show n + t.displacement h + c = n + c + t.displacement h by ring]

noncomputable def physicalShiftWeight (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
    weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0

variable [Fintype V] [DecidableEq D]

lemma retained_physicalShiftWeight (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) (e : D × (Q × Bool)) (x : D × ℤ) :
    retainedShiftWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) e x =
      integerStepMask embed Q tuple h gate e x *
        weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 := by
  by_cases hc : x.1 ≠ e.1
  · by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2
    · by_cases hr : integerShiftNext Q tuple h e x ∈ Set.range embed
      · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc, hg, hr]
      · simp [retainedShiftWeight, integerStepMask, hr]
    · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc, hg]
  · simp [retainedShiftWeight, physicalShiftWeight, integerStepMask, hc]

theorem physicalShiftWord_product (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate weight) x w =
      integerPathMask embed Q tuple h gate x w *
        scalarWalkProduct h weight x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, integerPathMask, integerStepWord, scalarWalkProduct]
  | succ k ih =>
      rw [shiftWordWeight, retained_physicalShiftWeight, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, scalarWalkProduct]
      dsimp only [integerShiftNext, Fin.tail_def]
      ring

theorem physicalShiftWord_closed_pair (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (c : ℤ) {k : ℕ} (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (integerShiftNext Q tuple h) x a =
      shiftWordEnd (integerShiftNext Q tuple h) x b) :
    shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) x a *
      shiftWordWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        scalarWalkProduct h weight (x.2 + c) (integerClosedWordCode Q tuple (a, b)) := by
  have he := congrArg (fun y : D × ℤ => y.2) hend
  rw [integerShiftEnd_site, integerShiftEnd_site] at he
  have hd : wordDisplacement h (integerStepWord Q tuple a) =
      wordDisplacement h (integerStepWord Q tuple b) := by omega
  rw [physicalShiftWord_product, physicalShiftWord_product,
    scalarWalkProduct_translate, scalarWalkProduct_translate]
  unfold integerClosedWordCode
  rw [← scalarWalkProduct_closed_pair h weight hflip (x.2 + c) _ _ hd]
  ring

noncomputable def maskedSignedIntegerWeight (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (t : SignedStep) (n : ℤ) : ℝ :=
  vertexIndicator keep n *
    signedIntegerWeight Q u (eligible t.tuple) g (center t.tuple) L K
      (extra t.tuple) h t n * vertexIndicator keep (n + t.displacement h)

lemma maskedSignedIntegerWeight_flip (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (t : SignedStep) (n : ℤ) :
    maskedSignedIntegerWeight Q u eligible g center L K extra h keep
      t.flip (n + t.displacement h) =
      maskedSignedIntegerWeight Q u eligible g center L K extra h keep t n := by
  unfold maskedSignedIntegerWeight
  rw [signedIntegerWeight_flip, SignedStep.displacement_flip]
  rw [show n + t.displacement h + -t.displacement h = n by ring]
  dsimp only [SignedStep.flip]
  ring

theorem physicalShiftWeight_masked_eq_integer (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop) :
    physicalShiftWeight Q tuple h gate
      (maskedSignedIntegerWeight Q u eligible g center L K extra h keep) =
      integerShiftWeight Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h
        (integerVertexGate gate keep) := by
  funext e x
  by_cases hc : x.1 ≠ e.1 <;>
    by_cases hg : gate e.1 x.2 (integerShiftNext Q tuple h e x).2 <;>
    by_cases hn : keep x.2 <;>
    by_cases hm : keep (integerShiftNext Q tuple h e x).2 <;>
    simp_all [physicalShiftWeight, maskedSignedIntegerWeight, integerShiftWeight,
      integerVertexGate, vertexIndicator, integerShiftNext]

end TwoPointCorrelations
end MBoundsShiftedIntegerPaths

section MBoundsPhysicalMatrixComparison
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def FiniteLaw.uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp

lemma FiniteLaw.uniform_average {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (FiniteLaw.uniform α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, FiniteLaw.uniform, uniformAverage, ← mul_sum, div_eq_mul_inv]
  ring

theorem physicalMatrix_moment_comparison {D V α β : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype α] [Fintype β]
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (μ : FiniteLaw α) (ν : FiniteLaw β) (origin : α → ℤ) (origin' : β → ℤ)
    (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcompare : ∀ (i : V) (a b : Fin k → D × (Q × Bool)),
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
        shiftWordEnd (integerShiftNext Q tuple h) (embed i) b →
      |μ.average (fun x => scalarWalkProduct h weight ((embed i).2 + origin x)
          (integerClosedWordCode Q tuple (a, b))) -
        ν.average (fun x => scalarWalkProduct h weight ((embed i).2 + origin' x)
          (integerClosedWordCode Q tuple (a, b)))| ≤ ε) :
    |μ.average (fun x => matrixFrobeniusSq (shiftMatrix embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin x))) ^ k)) -
      ν.average (fun x => matrixFrobeniusSq (shiftMatrix embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin' x))) ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card (D × (Q × Bool)) : ℝ) ^ (2 * k) * ε := by
  apply shiftMatrix_moment_comparison embed hinj
  intro i a b
  by_cases hend : shiftWordEnd (integerShiftNext Q tuple h) (embed i) a =
      shiftWordEnd (integerShiftNext Q tuple h) (embed i) b
  · have ha (x : α) : shiftClosedWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          scalarWalkProduct h weight ((embed i).2 + origin x) (integerClosedWordCode Q tuple (a, b)) := by
      rw [shiftClosedWeight, ite_eq_left hend]
      exact physicalShiftWord_closed_pair embed Q tuple h gate weight hflip _ _ a b hend
    have hb (x : β) : shiftClosedWeight embed (integerShiftNext Q tuple h)
        (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + origin' x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          scalarWalkProduct h weight ((embed i).2 + origin' x) (integerClosedWordCode Q tuple (a, b)) := by
      rw [shiftClosedWeight, ite_eq_left hend]
      exact physicalShiftWord_closed_pair embed Q tuple h gate weight hflip _ _ a b hend
    simp_rw [ha, hb]
    rcases integerPathMask_zero_or_one embed Q tuple h gate (embed i) a with hma | hma <;>
      rcases integerPathMask_zero_or_one embed Q tuple h gate (embed i) b with hmb | hmb
    all_goals simp only [hma, hmb, zero_mul, mul_zero, one_mul, FiniteLaw.average_const,
      sub_self, abs_zero]
    all_goals first | exact hε | exact hcompare i a b hend
  · simpa only [shiftClosedWeight, hend, ite_false, FiniteLaw.average_const, sub_self, abs_zero] using hε

end TwoPointCorrelations
end MBoundsPhysicalMatrixComparison

section MBoundsShiftMatrixTranslation
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem physicalShiftMatrix_translate {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ) (c : ℤ) :
    shiftMatrix embed (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c))) =
    shiftMatrix (fun i => ((embed i).1, (embed i).2 + c)) (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h (fun d n m => gate d (n - c) (m - c)) weight) := by
  ext i j
  apply sum_congr rfl
  intro e _
  have he : integerShiftNext Q tuple h e ((embed i).1, (embed i).2 + c) =
      ((embed j).1, (embed j).2 + c) ↔
      integerShiftNext Q tuple h e (embed i) = embed j := by
    rw [Prod.ext_iff, Prod.ext_iff]
    change (e.1 = (embed j).1 ∧ (embed i).2 + c +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2 + c) ↔
      (e.1 = (embed j).1 ∧ (embed i).2 +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2)
    constructor <;> rintro ⟨hd, hz⟩ <;> refine ⟨hd, ?_⟩ <;> omega
  have hw : physicalShiftWeight Q tuple h (fun d n m => gate d (n - c) (m - c)) weight
      e ((embed i).1, (embed i).2 + c) =
      physicalShiftWeight Q tuple h gate (fun t n => weight t (n + c)) e (embed i) := by
    have hs : (embed i).2 + c +
        (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h - c =
        (embed i).2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h := by omega
    have hc : ((embed i).1 ≠ e.1 ∧
        gate e.1 (((embed i).2 + c) - c)
          ((integerShiftNext Q tuple h e ((embed i).1, (embed i).2 + c)).2 - c)) ↔
        ((embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (integerShiftNext Q tuple h e (embed i)).2) := by
      simp only [integerShiftNext, add_sub_cancel_right, hs]
    by_cases hg : (embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (integerShiftNext Q tuple h e (embed i)).2
    · simp only [physicalShiftWeight, ite_eq_left hg, ite_eq_left (hc.mpr hg)]
    · simp only [physicalShiftWeight, ite_eq_right hg, ite_eq_right (mt hc.mp hg)]
  simp only [he, hw]
  by_cases hc : integerShiftNext Q tuple h e (embed i) = embed j
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc]

theorem physicalBlockMatrix_eq_integer {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (physicalShiftWeight Q tuple h gate (fun t n =>
        maskedSignedIntegerWeight Q u eligible g center L K extra h keep t (n + c))) =
      blockNonbacktrackingMatrix (fun d i j =>
        if gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c) then
          integerEdgeMatrix (fun i => site i + c) Q u (eligible (tuple d)) g (center (tuple d))
            L K (extra (tuple d)) h (tuple d) i j else 0) := by
  rw [physicalShiftMatrix_translate, physicalShiftWeight_masked_eq_integer]
  have hb := block_integer_matrix_eq_shift (fun i => site i + c) Q tuple u
    (fun d => eligible (tuple d)) g (fun d => center (tuple d)) L K
    (fun d => extra (tuple d)) h (integerVertexGate (fun d n m => gate d (n - c) (m - c)) keep)
  apply hb.symm.trans
  congr 1
  funext d i j
  simp only [integerVertexGate, add_sub_cancel_right]

end TwoPointCorrelations
end MBoundsShiftMatrixTranslation

section MBoundsTraceIntervalError
namespace TwoPointCorrelations

lemma trace_interval_error_le_one (L : ℝ) (k : ℕ) (v e : ℝ)
    (hL : 4800 ≤ L) (hk : (k : ℝ) ≤ L) (he0 : 0 ≤ e)
    (hv : v ≤ Real.exp (106 * L)) (he : e ≤ Real.exp (L ^ 4)) :
    v * e ^ (2 * k) * Real.exp (-(L ^ 9)) ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 106 ≤ L ^ 2 := by nlinarith
  have hL4 : 106 ≤ L ^ 4 := hL2.trans (pow_le_pow_right₀ hL1 (by norm_num))
  have h15 : 106 * L ≤ L ^ 5 := by
    have hh := mul_le_mul_of_nonneg_right hL4 hL0
    nlinarith
  have h59 : 3 * L ^ 5 ≤ L ^ 9 := by
    have hh := mul_le_mul_of_nonneg_right (show 3 ≤ L ^ 4 by linarith) (pow_nonneg hL0 5)
    nlinarith
  calc
    _ ≤ Real.exp (106 * L) * (Real.exp (L ^ 4)) ^ (2 * k) * Real.exp (-(L ^ 9)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hv (pow_le_pow_left₀ he0 he _) (pow_nonneg he0 _) (Real.exp_pos _).le
    _ = Real.exp (106 * L + (2 * k : ℕ) * L ^ 4 - L ^ 9) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
    _ ≤ Real.exp (106 * L + 2 * L ^ 5 - L ^ 9) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hk (pow_nonneg hL0 4)
      push_cast
      nlinarith
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

end TwoPointCorrelations
end MBoundsTraceIntervalError

section MWalksColumnChunks
namespace TwoPointCorrelations

variable {α : Type*} [DecidableEq α]

def columnFinalState : List (Option α × Bool) → Option α → Option α
  | [], previous => previous
  | (a, _) :: rest, _ => columnFinalState rest a

theorem columnRunHeadsWithCuts_append (l r : List (Option α × Bool)) (previous : Option α) :
    columnRunHeadsWithCuts (l ++ r) previous =
      columnRunHeadsWithCuts l previous ++
        columnRunHeadsWithCuts r (columnFinalState l previous) := by
  induction l generalizing previous with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, cut⟩
      cases a with
      | none => simpa [columnRunHeadsWithCuts, columnFinalState] using ih none
      | some a =>
          simp only [List.cons_append, columnRunHeadsWithCuts, columnFinalState]
          split_ifs <;> simp only [ih, List.cons_append]

def perfectBlockCuts : List α → List (Option α × Bool)
  | [] => []
  | a :: rest => (some a, true) :: rest.map (fun b => (some b, false))

theorem plainBlock_heads (l : List α) (previous : Option α) :
    columnRunHeadsWithCuts (l.map (fun a => (some a, false))) previous =
      columnRunHeads (l.map some) previous := by
  induction l generalizing previous with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : previous = some a <;> simp [columnRunHeadsWithCuts, columnRunHeads, h, ih]

theorem perfectBlockCuts_heads (l : List α) (previous : Option α) :
    columnRunHeadsWithCuts (perfectBlockCuts l) previous =
      columnRunHeads (l.map some) none := by
  cases l with
  | nil => rfl
  | cons a rest => simp [perfectBlockCuts, columnRunHeadsWithCuts, columnRunHeads, plainBlock_heads]

def columnChunkCuts (chunks : List (List α ⊕ α)) : List (Option α × Bool) :=
  chunks.flatMap (Sum.elim perfectBlockCuts (fun _ => [(none, false)]))

def columnChunkEntries (chunks : List (List α ⊕ α)) : List (α × Bool) :=
  chunks.flatMap (Sum.elim (fun l => l.map (fun a => (a, true))) (fun a => [(a, false)]))

def columnChunkRuns (chunks : List (List α ⊕ α)) : List α :=
  chunks.flatMap (Sum.elim (fun l => columnRunHeads (l.map some) none) (fun _ => []))

omit [DecidableEq α] in
theorem perfectBlockCuts_values (l : List α) :
    (perfectBlockCuts l).map Prod.fst = l.map some := by
  cases l <;> simp [perfectBlockCuts, List.map_map, Function.comp_def]

omit [DecidableEq α] in
theorem columnChunkCuts_values (chunks : List (List α ⊕ α)) :
    (columnChunkCuts chunks).map Prod.fst =
      (columnChunkEntries chunks).map (fun a => if a.2 then some a.1 else none) := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk <;>
        simp [columnChunkCuts, columnChunkEntries, Sum.elim, perfectBlockCuts_values,
          List.map_map, Function.comp_def] at ih ⊢ <;> exact ih

theorem columnChunkCuts_heads (chunks : List (List α ⊕ α)) (previous : Option α) :
    columnRunHeadsWithCuts (columnChunkCuts chunks) previous = columnChunkRuns chunks := by
  induction chunks generalizing previous with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl block =>
          change columnRunHeadsWithCuts (perfectBlockCuts block ++ columnChunkCuts rest) previous =
            columnRunHeads (block.map some) none ++ columnChunkRuns rest
          rw [columnRunHeadsWithCuts_append, perfectBlockCuts_heads, ih]
      | inr a =>
          simpa [columnChunkCuts, columnRunHeadsWithCuts, columnChunkRuns] using ih none

def columnChunkPieces (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    List (List α ⊕ α) :=
  chunks.flatMap (Sum.elim
    (fun l => partitionColumnRuns omitted (columnRunHeads (l.map some) none)) (fun _ => []))

theorem columnChunkPieces_flatten (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    (columnChunkPieces omitted chunks).flatMap (Sum.elim id List.singleton) =
      columnRunHeadsWithCuts (columnChunkCuts chunks) none := by
  rw [columnChunkCuts_heads]
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk <;>
        simp [columnChunkPieces, columnChunkRuns, Sum.elim, List.flatMap_append,
          partitionColumnRuns_flatten] at ih ⊢ <;> exact ih

end TwoPointCorrelations
end MWalksColumnChunks

section MWalksColumnChunkBudgets
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
@[simp] theorem regularPieceCount_append (a b : List (List α ⊕ α)) :
    regularPieceCount (a ++ b) = regularPieceCount a + regularPieceCount b := by
  simp [regularPieceCount, List.filterMap_append]

omit [DecidableEq α] in
@[simp] theorem omittedPieceCount_append (a b : List (List α ⊕ α)) :
    omittedPieceCount (a ++ b) = omittedPieceCount a + omittedPieceCount b := by
  simp [omittedPieceCount, List.filterMap_append]

theorem block_omitted_piece_budget (l : List α) (omitted : Finset α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    omittedPieceCount (partitionColumnRuns (fun a => decide (a ∈ omitted))
      (columnRunHeads (l.map some) none)) ≤ omitted.card := by
  let runs := columnRunHeads (l.map some) none
  have hn : (runs.filter (fun a => decide (a ∈ omitted))).Nodup :=
    (columnRunHeads_nodup l hinterval).filter _
  change ((partitionColumnRuns _ runs).filterMap _).length ≤ _
  rw [partitionColumnRuns_omitted, ← List.toFinset_card_of_nodup hn]
  apply card_le_card
  intro a ha
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

theorem block_regular_piece_budget (l : List α) (omitted : Finset α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    regularPieceCount (partitionColumnRuns (fun a => decide (a ∈ omitted))
      (columnRunHeads (l.map some) none)) ≤ omitted.card + 1 := by
  have ho := block_omitted_piece_budget l omitted hinterval
  have hr := partitionColumnRuns_regular_count (fun a => decide (a ∈ omitted))
    (columnRunHeads (l.map some) none)
  have he := congrArg List.length (partitionColumnRuns_omitted
    (fun a => decide (a ∈ omitted)) (columnRunHeads (l.map some) none))
  change omittedPieceCount _ = _ at he
  omega

def perfectChunkCount (chunks : List (List α ⊕ α)) : ℕ :=
  (chunks.filterMap (Sum.elim some (fun _ => none))).length

theorem columnChunk_piece_budgets (chunks : List (List α ⊕ α)) (omitted : Finset α)
    (hinterval : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    omittedPieceCount (columnChunkPieces (fun a => decide (a ∈ omitted)) chunks) ≤
        omitted.card * perfectChunkCount chunks ∧
    regularPieceCount (columnChunkPieces (fun a => decide (a ∈ omitted)) chunks) ≤
        (omitted.card + 1) * perfectChunkCount chunks := by
  induction chunks with
  | nil => simp [columnChunkPieces, perfectChunkCount, omittedPieceCount, regularPieceCount]
  | cons chunk rest ih =>
      have hir := ih (fun l hl => hinterval l (List.mem_cons_of_mem _ hl))
      cases chunk with
      | inl l =>
          have ho := block_omitted_piece_budget l omitted (hinterval l (List.mem_cons_self))
          have hr := block_regular_piece_budget l omitted (hinterval l (List.mem_cons_self))
          simp only [columnChunkPieces, List.flatMap_cons, Sum.elim_inl,
            omittedPieceCount_append, regularPieceCount_append]
          change _ ≤ omitted.card * (perfectChunkCount rest + 1) ∧
            _ ≤ (omitted.card + 1) * (perfectChunkCount rest + 1)
          constructor
          · change omittedPieceCount (partitionColumnRuns _ _) +
              omittedPieceCount (columnChunkPieces _ rest) ≤ _
            calc
              _ ≤ omitted.card + omitted.card * perfectChunkCount rest := Nat.add_le_add ho hir.1
              _ = _ := by ring
          · change regularPieceCount (partitionColumnRuns _ _) +
              regularPieceCount (columnChunkPieces _ rest) ≤ _
            calc
              _ ≤ (omitted.card + 1) + (omitted.card + 1) * perfectChunkCount rest :=
                Nat.add_le_add hr hir.2
              _ = _ := by ring
      | inr a =>
          simpa [columnChunkPieces, perfectChunkCount, List.filterMap_cons, Sum.elim] using hir

theorem columnChunkPieces_length_le (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    (columnChunkPieces omitted chunks).length ≤ (columnChunkEntries chunks).length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          have hl := (partitionColumnRuns_length_le omitted (columnRunHeads (l.map some) none)).trans
            (columnRunHeads_length_le (l.map some) none)
          simp only [List.length_map] at hl
          simpa only [columnChunkPieces, columnChunkEntries, List.flatMap_cons, Sum.elim_inl,
            List.length_append, List.length_map] using Nat.add_le_add hl ih
      | inr a =>
          simpa [columnChunkPieces, columnChunkEntries] using ih.trans (Nat.le_succ _)

end TwoPointCorrelations
end MWalksColumnChunkBudgets

section MBoundsShortBlockPartition
namespace TwoPointCorrelations

variable {α : Type*}

def shortBlockLengths (n s : ℕ) : List ℕ := List.replicate (n / s) s ++ [n % s]

lemma shortBlockLengths_sum (n s : ℕ) : (shortBlockLengths n s).sum = n := by
  simpa [shortBlockLengths, Nat.mul_comm] using Nat.div_add_mod n s

def shortBlocks (s : ℕ) (l : List α) : List (List α) :=
  (shortBlockLengths l.length s).splitLengths l

@[simp] theorem shortBlocks_flatten (s : ℕ) (l : List α) : (shortBlocks s l).flatten = l := by
  exact List.flatten_splitLengths l _ (by rw [shortBlockLengths_sum])

@[simp] theorem shortBlocks_length (s : ℕ) (l : List α) :
    (shortBlocks s l).length = l.length / s + 1 := by
  simp [shortBlocks, shortBlockLengths]

theorem shortBlocks_size (s : ℕ) (hs : 0 < s) (l : List α) :
    ∀ block ∈ shortBlocks s l, block.length ≤ s := by
  apply List.length_mem_splitLengths
  intro n hn
  simp only [shortBlockLengths, List.mem_append, List.mem_replicate, List.mem_singleton] at hn
  rcases hn with ⟨_, rfl⟩ | rfl
  · exact le_rfl
  · exact (Nat.mod_lt _ hs).le

theorem shortBlocks_infix (s : ℕ) (l block : List α) (hb : block ∈ shortBlocks s l) :
    block.IsInfix l := by
  have h : block.IsInfix (shortBlocks s l).flatten := by
    obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp hb
    exact ⟨u.flatten, v.flatten, by rw [huv]; simp⟩
  rwa [shortBlocks_flatten] at h

def subdivideColumnChunks (s : ℕ) (chunks : List (List α ⊕ α)) : List (List α ⊕ α) :=
  chunks.flatMap (Sum.elim (fun l => (shortBlocks s l).map Sum.inl) (fun a => [Sum.inr a]))

lemma columnChunkEntries_map_inl (blocks : List (List α)) :
    columnChunkEntries (blocks.map Sum.inl) = blocks.flatten.map (fun a => (a, true)) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simpa [columnChunkEntries, Sum.elim, List.map_append] using
        congrArg (List.append (block.map (fun a => (a, true)))) ih

lemma columnChunkEntries_append (a b : List (List α ⊕ α)) :
    columnChunkEntries (a ++ b) = columnChunkEntries a ++ columnChunkEntries b := by
  simp [columnChunkEntries, List.flatMap_append]

theorem subdivideColumnChunks_entries (s : ℕ) (chunks : List (List α ⊕ α)) :
    columnChunkEntries (subdivideColumnChunks s chunks) = columnChunkEntries chunks := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          change columnChunkEntries ((shortBlocks s l).map Sum.inl ++ subdivideColumnChunks s rest) =
            l.map (fun a => (a, true)) ++ columnChunkEntries rest
          rw [columnChunkEntries_append, columnChunkEntries_map_inl, shortBlocks_flatten, ih]
      | inr a =>
          simpa [subdivideColumnChunks, columnChunkEntries] using
            congrArg (List.cons (a, false)) ih

def perfectChunkLength (chunks : List (List α ⊕ α)) : ℕ :=
  (chunks.map (Sum.elim List.length (fun _ => 0))).sum

lemma perfectChunkCount_append (a b : List (List α ⊕ α)) :
    perfectChunkCount (a ++ b) = perfectChunkCount a + perfectChunkCount b := by
  simp [perfectChunkCount, List.filterMap_append]

lemma perfectChunkCount_map_inl (blocks : List (List α)) :
    perfectChunkCount (blocks.map Sum.inl) = blocks.length := by
  simp [perfectChunkCount, List.filterMap_map, Function.comp_def, Sum.elim]

theorem subdivideColumnChunks_count (s : ℕ) (chunks : List (List α ⊕ α)) :
    perfectChunkCount (subdivideColumnChunks s chunks) ≤
      perfectChunkLength chunks / s + perfectChunkCount chunks := by
  induction chunks with
  | nil => simp [subdivideColumnChunks, perfectChunkCount, perfectChunkLength]
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          have hd := Nat.div_add_div_le_add_div (x := l.length) (y := perfectChunkLength rest) (z := s)
          change perfectChunkCount ((shortBlocks s l).map Sum.inl ++ subdivideColumnChunks s rest) ≤
            (l.length + perfectChunkLength rest) / s + (perfectChunkCount rest + 1)
          rw [perfectChunkCount_append, perfectChunkCount_map_inl, shortBlocks_length]
          omega
      | inr a =>
          simpa [subdivideColumnChunks, perfectChunkCount, perfectChunkLength, Sum.elim,
            List.filterMap_cons] using ih

end TwoPointCorrelations
end MBoundsShortBlockPartition

section MBoundsPerfectBlockPartition
namespace TwoPointCorrelations

variable {α β : Type*}

def initialColumnChunks (entries : List (α × Bool)) : List (List α ⊕ α) :=
  (partitionColumnRuns (fun a => !a.2) entries).map (Sum.map (List.map Prod.fst) Prod.fst)

theorem initialColumnChunks_entries (entries : List (α × Bool)) :
    columnChunkEntries (initialColumnChunks entries) = entries := by
  let raw := partitionColumnRuns (fun a : α × Bool => !a.2) entries
  have hf := partitionColumnRuns_flatten (fun a : α × Bool => !a.2) entries
  change columnChunkEntries (raw.map (Sum.map (List.map Prod.fst) Prod.fst)) = entries
  apply Eq.trans _ hf
  simp only [columnChunkEntries, List.flatMap_map]
  apply List.flatMap_congr
  intro piece hp
  cases piece with
  | inl segment =>
      have hreg := (partitionColumnRuns_regular_entries (fun a : α × Bool => !a.2)
        entries segment hp).2
      simp only [Function.comp_def, Sum.map_inl, Sum.elim_inl, List.map_map, id_eq]
      calc
        _ = segment.map id := by
          apply List.map_congr_left
          intro a ha
          have hb := hreg a ha
          cases a with
          | mk a b => cases b <;> simp_all
        _ = segment := List.map_id _
  | inr a =>
      have hom : a ∈ raw.filterMap (Sum.elim (fun _ => none) some) :=
        List.mem_filterMap.mpr ⟨.inr a, hp, rfl⟩
      rw [show raw.filterMap (Sum.elim (fun _ => none) some) =
        entries.filter (fun a => !a.2) from partitionColumnRuns_omitted _ _] at hom
      have hb := (List.mem_filter.mp hom).2
      cases a with
      | mk a b => cases b <;> simp_all [Sum.map, Function.comp_def, List.singleton]

lemma perfectChunkCount_map (f : α → β) (chunks : List (List α ⊕ α)) :
    perfectChunkCount (chunks.map (Sum.map (List.map f) f)) = perfectChunkCount chunks := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih => cases chunk <;>
      simpa [perfectChunkCount, Sum.map, List.filterMap_cons, Sum.elim] using ih

lemma perfectChunkLength_le_entries (chunks : List (List α ⊕ α)) :
    perfectChunkLength chunks ≤ (columnChunkEntries chunks).length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l => simpa [perfectChunkLength, columnChunkEntries] using Nat.add_le_add_left ih l.length
      | inr a => simpa [perfectChunkLength, columnChunkEntries] using ih.trans (Nat.le_succ _)

theorem initialColumnChunks_count (entries : List (α × Bool)) :
    perfectChunkCount (initialColumnChunks entries) ≤
      (entries.filter (fun a => !a.2)).length + 1 := by
  unfold initialColumnChunks
  rw [perfectChunkCount_map]
  exact partitionColumnRuns_regular_count _ _

def shortPerfectColumnChunks (s : ℕ) (entries : List (α × Bool)) : List (List α ⊕ α) :=
  subdivideColumnChunks s (initialColumnChunks entries)

@[simp] theorem shortPerfectColumnChunks_entries (s : ℕ) (entries : List (α × Bool)) :
    columnChunkEntries (shortPerfectColumnChunks s entries) = entries := by
  rw [shortPerfectColumnChunks, subdivideColumnChunks_entries, initialColumnChunks_entries]

theorem shortPerfectColumnChunks_count (s : ℕ) (entries : List (α × Bool)) :
    perfectChunkCount (shortPerfectColumnChunks s entries) ≤
      entries.length / s + (entries.filter (fun a => !a.2)).length + 1 := by
  have h := subdivideColumnChunks_count s (initialColumnChunks entries)
  have hn := perfectChunkLength_le_entries (initialColumnChunks entries)
  rw [initialColumnChunks_entries] at hn
  have hd := Nat.div_le_div_right (c := s) hn
  have hc := initialColumnChunks_count entries
  exact h.trans (by omega)

end TwoPointCorrelations
end MBoundsPerfectBlockPartition

section MWalksColumnNameTransport
namespace TwoPointCorrelations

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem columnRunHeads_map (f : α → β) (l : List α)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    (columnRunHeads (l.map some) none).map f =
      columnRunHeads ((l.map f).map some) none := by
  rw [columnRunHeads_eq_destutter, columnRunHeads_eq_destutter]
  exact List.map_destutter (fun a ha b hb => not_congr (hinj a ha b hb).symm)

theorem columnChunkRuns_map (f : α → β) (chunks : List (List α ⊕ α))
    (hinj : ∀ l, Sum.inl l ∈ chunks → ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    (columnChunkRuns chunks).map f =
      columnChunkRuns (chunks.map (Sum.map (List.map f) f)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      have hi := ih (fun l hl => hinj l (List.mem_cons_of_mem _ hl))
      cases chunk with
      | inl l =>
          simp only [List.map_cons, Sum.map_inl, columnChunkRuns, List.flatMap_cons,
            Sum.elim_inl, List.map_append]
          rw [columnRunHeads_map f l (hinj l List.mem_cons_self)]
          exact congrArg (fun tail => columnRunHeads ((l.map f).map some) none ++ tail) hi
      | inr a => simpa only [columnChunkRuns, List.flatMap_cons, Sum.elim_inr, List.map_nil,
          List.nil_append, List.map_cons, Sum.map_inr] using hi

omit [DecidableEq α] [DecidableEq β] in
theorem mapped_pieces_flatten (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).flatMap (Sum.elim id List.singleton) =
      (pieces.flatMap (Sum.elim id List.singleton)).map f := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.flatMap_cons, Sum.elim_inl, Sum.elim_inr, List.map_append,
        id_eq] <;> rw [ih]
      all_goals simp only [List.singleton, List.map_cons, List.map_nil]

theorem mapped_column_pieces_heads (f : α → β) (omitted : α → Bool)
    (chunks : List (List α ⊕ α))
    (hinj : ∀ l, Sum.inl l ∈ chunks → ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    ((columnChunkPieces omitted chunks).map (Sum.map (List.map f) f)).flatMap
        (Sum.elim id List.singleton) =
      columnRunHeadsWithCuts (columnChunkCuts (chunks.map (Sum.map (List.map f) f))) none := by
  rw [mapped_pieces_flatten, columnChunkPieces_flatten, columnChunkCuts_heads,
    columnChunkCuts_heads, columnChunkRuns_map f chunks hinj]

omit [DecidableEq α] [DecidableEq β] in
theorem mapped_pieces_regular (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).filterMap (Sum.elim some (fun _ => none)) =
      (pieces.filterMap (Sum.elim some (fun _ => none))).map (List.map f) := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.filterMap_cons, Sum.elim_inl, Sum.elim_inr] <;> rw [ih]

omit [DecidableEq α] [DecidableEq β] in
theorem mapped_pieces_omitted (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).filterMap (Sum.elim (fun _ => none) some) =
      (pieces.filterMap (Sum.elim (fun _ => none) some)).map f := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.filterMap_cons, Sum.elim_inl, Sum.elim_inr] <;> rw [ih]

end TwoPointCorrelations
end MWalksColumnNameTransport

section MWalksColumnPieceMembership
namespace TwoPointCorrelations

variable {α β : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem columnChunkEntries_map (f : α → β) (chunks : List (List α ⊕ α)) :
    columnChunkEntries (chunks.map (Sum.map (List.map f) f)) =
      (columnChunkEntries chunks).map (fun a => (f a.1, a.2)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        columnChunkEntries, List.flatMap_cons, Sum.elim_inl, Sum.elim_inr,
        List.map_append, List.map_map, Function.comp_def, List.map_nil] at ih ⊢ <;> rw [ih]

theorem columnRunHeads_mem_original (l : List α) (a : α)
    (ha : a ∈ columnRunHeads (l.map some) none) : a ∈ l := by
  rw [columnRunHeads_eq_destutter] at ha
  exact (List.destutter_sublist (R := (· ≠ ·)) l).subset ha

theorem columnChunkPieces_regular_membership (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (segment : List α)
    (hs : Sum.inl segment ∈ columnChunkPieces omitted chunks) :
    segment ≠ [] ∧ ∀ a ∈ segment, omitted a = false ∧ (a, true) ∈ columnChunkEntries chunks := by
  obtain ⟨chunk, hc, hs⟩ := List.mem_flatMap.mp hs
  cases chunk with
  | inr a => simp at hs
  | inl block =>
      have hr := partitionColumnRuns_regular_entries omitted
        (columnRunHeads (block.map some) none) segment hs
      refine ⟨hr.1, ?_⟩
      intro a ha
      have hm := (partitionColumnRuns_regular_infix omitted
        (columnRunHeads (block.map some) none) segment hs).subset ha
      have hb := columnRunHeads_mem_original block a hm
      exact ⟨hr.2 a ha, List.mem_flatMap.mpr ⟨.inl block, hc, List.mem_map.mpr ⟨a, hb, rfl⟩⟩⟩

theorem columnChunkPieces_omitted_membership (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (a : α)
    (ha : Sum.inr a ∈ columnChunkPieces omitted chunks) :
    omitted a = true ∧ (a, true) ∈ columnChunkEntries chunks := by
  obtain ⟨chunk, hc, ha⟩ := List.mem_flatMap.mp ha
  cases chunk with
  | inr z => simp at ha
  | inl block =>
      have hm : a ∈ (partitionColumnRuns omitted (columnRunHeads (block.map some) none)).filterMap
          (Sum.elim (fun _ => none) some) := List.mem_filterMap.mpr ⟨.inr a, ha, rfl⟩
      rw [partitionColumnRuns_omitted] at hm
      obtain ⟨hr, ho⟩ := List.mem_filter.mp hm
      have hb := columnRunHeads_mem_original block a hr
      exact ⟨ho, List.mem_flatMap.mpr ⟨.inl block, hc, List.mem_map.mpr ⟨a, hb, rfl⟩⟩⟩

omit [DecidableEq α] in

theorem omitted_names_lift {N : ℕ} (names : List CanonicalColumnLabel)
    (h : ∀ a ∈ names, ∃ j : Fin N, a = .omitted j.val) :
    ∃ indices : List (Fin N), indices.length = names.length ∧
      indices.map (fun j => CanonicalColumnLabel.omitted j.val) = names := by
  induction names with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a names ih =>
      obtain ⟨j, hj⟩ := h a List.mem_cons_self
      obtain ⟨indices, hl, he⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      exact ⟨j :: indices, by simp only [List.length_cons, hl], by rw [List.map_cons, he, ← hj]⟩

end TwoPointCorrelations
end MWalksColumnPieceMembership

section MWalksRankProbability
namespace TwoPointCorrelations

open Finset

lemma card_primeFactors_le_log_two (n : ℕ) (hn : n ≠ 0) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc
    2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
      pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma card_prime_divisors_le_log (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℤ) (hz : z ≠ 0) :
    (P.filter (fun p : ℕ => (p : ℤ) ∣ z)).card ≤ Nat.log 2 z.natAbs := by
  apply (card_le_card ?_).trans (card_primeFactors_le_log_two _ (by simpa using hz))
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hP p hp, Int.natCast_dvd.mp hd, by simpa using hz⟩

namespace FiniteLaw

lemma prime_divisibility_probability (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (μ : FiniteLaw P) (α : ℝ) (hα : 0 ≤ α) (hμ : ∀ p, μ.weight p ≤ α)
    (z : ℤ) (hz : z ≠ 0) :
    μ.probability (fun p => (p.val : ℤ) ∣ z) ≤ α * (Nat.log 2 z.natAbs : ℝ) := by
  classical
  let S : Finset P := univ.filter (fun p => (p.val : ℤ) ∣ z)
  have hc : S.card ≤ Nat.log 2 z.natAbs := by
    apply (card_le_card_of_injOn (fun p : P => p.val) ?_ ?_).trans
      (card_prime_divisors_le_log P hP z hz)
    · intro p hp
      exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
    · intro p _ q _ hpq
      exact Subtype.ext hpq
  have heq : μ.probability (fun p => (p.val : ℤ) ∣ z) = ∑ p ∈ S, μ.weight p := by
    simp [probability, average, S, sum_filter]
  rw [heq]
  calc
    ∑ p ∈ S, μ.weight p ≤ ∑ _p ∈ S, α := sum_le_sum (fun p _ => hμ p)
    _ = α * S.card := by simp [mul_comm]
    _ ≤ α * (Nat.log 2 z.natAbs : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hα

theorem zero_set_product_bound {Y ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : FiniteLaw Y) (v : Y → ι → ℤ) (α β : ℝ) (hβ : 0 ≤ β)
    (hzero : ∀ S : Finset ι,
      μ.average (fun y => ∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card) :
    μ.average (fun y => ∏ i, if v y i = 0 then (1 : ℝ) else β) ≤
      (α + β) ^ Fintype.card ι := by
  classical
  calc
    _ ≤ μ.average (fun y => ∏ i, ((if v y i = 0 then (1 : ℝ) else 0) + β)) := by
      apply μ.average_mono
      intro y
      apply prod_le_prod₀
      · intro i _
        split_ifs <;> positivity
      · intro i _
        split_ifs <;> linarith
    _ = ∑ S : Finset ι, μ.average (fun y =>
        (∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) * β ^ Sᶜ.card) := by
      simp_rw [Fintype.prod_add, prod_const]
      exact μ.average_sum _
    _ ≤ ∑ S : Finset ι, α ^ S.card * β ^ Sᶜ.card := by
      apply sum_le_sum
      intro S _
      rw [μ.average_mul_const]
      exact mul_le_mul_of_nonneg_right (hzero S) (pow_nonneg hβ _)
    _ = (α + β) ^ Fintype.card ι := by
      simpa only [prod_const, card_univ] using
        (Fintype.prod_add (fun _ : ι => α) (fun _ : ι => β)).symm

end FiniteLaw

end TwoPointCorrelations
end MWalksRankProbability

section MBoundsRandomPrimeRank
namespace TwoPointCorrelations

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def primeDifference (P : Finset ℕ) (B : Matrix ι ι ℤ)
    (y z : ι → P) : ι → ℤ :=
  B *ᵥ ((fun j => ((y j).val : ℤ)) - (fun j => ((z j).val : ℤ)))

lemma average_probability_comm {A C : Type*} [Fintype A] [Fintype C]
    (μ : FiniteLaw A) (ν : FiniteLaw C) (E : A → C → Prop) :
    μ.average (fun x => ν.probability (E x)) =
      ν.average (fun y => μ.probability (fun x => E x y)) := by
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem random_prime_rank_squared
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (f : (ι → P) → ι → ℤ)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, (primeDifference P B y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    (ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i))) ^ 2 ≤
        (α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι := by
  classical
  dsimp only
  let ν := FiniteLaw.independent (fun _ : ι => μ)
  let E (c y : ι → P) : Prop :=
    ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i
  let D (c y z : ι → P) : Prop := ∀ i, ((c i).val : ℤ) ∣ primeDifference P B y z i
  have hd (c y z : ι → P) (hy : E c y) (hz : E c z) : D c y z := by
    intro i
    have h := dvd_sub (hy i) (hz i)
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub, primeDifference, Matrix.mulVec_sub,
      Pi.sub_apply] using h
  have hs := FiniteLaw.two_sample_bound ν ν E D hd
  have hreorder : ν.average (fun c => ν.average (fun y => ν.probability (D c y))) =
      (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply congrArg (ν.average)
    funext y
    exact average_probability_comm ν ν (fun c z => D c y z)
  rw [hreorder] at hs
  let β := α * (Nat.log 2 M : ℝ)
  have hβ : 0 ≤ β := mul_nonneg hα (Nat.cast_nonneg _)
  have hcontrols (y z : ι → P) :
      ν.probability (fun c => D c y z) ≤
        ∏ i, if primeDifference P B y z i = 0 then (1 : ℝ) else β := by
    rw [show ν.probability (fun c => D c y z) =
        ∏ i, μ.probability (fun p => (p.val : ℤ) ∣ primeDifference P B y z i) from
          FiniteLaw.independent_probability_all (fun _ : ι => μ)
            (fun i p => (p.val : ℤ) ∣ primeDifference P B y z i)]
    apply prod_le_prod₀
    · intro i _
      exact μ.probability_nonneg _
    · intro i _
      by_cases hi : primeDifference P B y z i = 0
      · simp [hi, FiniteLaw.probability]
      · rw [ite_eq_right hi]
        apply (FiniteLaw.prime_divisibility_probability P hP μ α hα hatom _ hi).trans
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log_mono_right (hsize y z i)) hα
  have hzero (S : Finset ι) :
      (ν.product ν).average (fun yz =>
        ∏ i ∈ S, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply (ν.average_mono (g := fun _ => α ^ S.card) ?_).trans_eq (ν.average_const _)
    intro z
    have heq : ν.average (fun x =>
        ∏ i ∈ S, if primeDifference P B x z i = 0 then (1 : ℝ) else 0) =
        ν.probability (fun x => ∀ i ∈ S, primeDifference P B x z i = 0) := by
      unfold FiniteLaw.probability
      apply congrArg ν.average
      funext x
      by_cases hx : ∀ i ∈ S, primeDifference P B x z i = 0 <;>
        simp [Finset.prod_boole, hx]
    rw [heq]
    have hv : Function.Injective (fun p : P => (p.val : ℤ)) := by
      intro p q hpq
      apply Subtype.ext
      exact Int.ofNat_inj.mp hpq
    exact FiniteLaw.zero_rows_probability (fun _ : ι => μ)
      (fun p : P => (p.val : ℤ)) hv
      B hB S z α hα (fun _ => hatom)
  calc
    _ ≤ (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := hs
    _ ≤ (ν.product ν).average (fun yz =>
        ∏ i, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else β) :=
      (ν.product ν).average_mono (fun yz => hcontrols yz.1 yz.2)
    _ ≤ (α + β) ^ Fintype.card ι :=
      FiniteLaw.zero_set_product_bound (ν.product ν) (fun yz => primeDifference P B yz.1 yz.2)
        α β hβ hzero
    _ = _ := by congr 1; dsimp [β]; ring

theorem random_prime_rank_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (f : (ι → P) → ι → ℤ)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, (primeDifference P B y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i)) ≤
        Real.sqrt ((α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι) := by
  exact Real.le_sqrt_of_sq_le (random_prime_rank_squared P hP μ B hB f M α hα hatom hsize)

end TwoPointCorrelations
end MBoundsRandomPrimeRank

end DyadicChowlaOai007
