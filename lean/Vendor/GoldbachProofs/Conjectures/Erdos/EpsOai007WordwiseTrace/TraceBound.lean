import Conjectures.Erdos.EpsOai007WordwiseTrace.IntervalTransfer
import Conjectures.Erdos.EpsOai007WordwiseTrace.ArithmeticWords

namespace EpsOai007Trace.Graph

open Finset Filter DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical

noncomputable section

variable (G : Graph)

abbrev Words (j k : ℕ) := (Fin k → G.Letter j) × (Fin k → G.Letter j)

def firstHalf {j k : ℕ} (p : G.Words j k) : List SignedStep := List.ofFn (G.letter ∘ p.1)

def secondHalf {j k : ℕ} (p : G.Words j k) : List SignedStep := List.ofFn (G.letter ∘ p.2)

def closedWord {j k : ℕ} (p : G.Words j k) : List SignedStep :=
  G.firstHalf p ++ reverseWord (G.secondHalf p)

def compatible {j k : ℕ} (p : G.Words j k) : Prop :=
  wordDisplacement 1 (G.firstHalf p) = wordDisplacement 1 (G.secondHalf p) ∧
    (G.firstHalf p).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
    (G.secondHalf p).IsChain (fun a b => a.tuple ≠ b.tuple)

theorem closedWord_length {j k : ℕ} (p : G.Words j k) : (G.closedWord p).length = 2 * k := by
  simp [closedWord, firstHalf, secondHalf, two_mul]

theorem closedWord_mem {j k : ℕ} (p : G.Words j k) {s : SignedStep} (hs : s ∈ G.closedWord p) :
    (s.tuple, s.padding) ∈ G.binPairs j := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact G.letter_mem (p.1 i)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ha)
    exact G.letter_mem (p.2 i)

theorem closedWord_take {j k : ℕ} (p : G.Words j k) : (G.closedWord p).take k = G.firstHalf p := by
  have hk : (G.firstHalf p).length = k := List.length_ofFn
  simpa only [closedWord, hk] using List.take_append_length (l₁ := G.firstHalf p) (l₂ := reverseWord (G.secondHalf p))

theorem closedWord_drop {j k : ℕ} (p : G.Words j k) :
    (G.closedWord p).drop k = reverseWord (G.secondHalf p) := by
  have hk : (G.firstHalf p).length = k := List.length_ofFn
  simpa only [closedWord, hk] using List.drop_append_length (l₁ := G.firstHalf p) (l₂ := reverseWord (G.secondHalf p))

theorem closedWord_injective {j k : ℕ} : Function.Injective (G.closedWord (j := j) (k := k)) := by
  intro p p' h
  have h₁ := congrArg (List.take k) h
  have h₂ := congrArg (fun w => reverseWord (w.drop k)) h
  simp only [closedWord_take] at h₁
  simp only [closedWord_drop, reverseWord_reverseWord] at h₂
  apply Prod.ext <;> funext i <;> apply G.letter_injective
  · exact congrFun (List.ofFn_injective h₁) i
  · exact congrFun (List.ofFn_injective h₂) i

theorem compatible_closed {j k : ℕ} {p : G.Words j k} (hp : G.compatible p) :
    wordDisplacement 1 (G.closedWord p) = 0 := by
  simp [closedWord, hp.1]

theorem compatible_chains {j k : ℕ} {p : G.Words j k} (hp : G.compatible p) :
    ((G.closedWord p).take k).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
    ((G.closedWord p).drop k).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  rw [G.closedWord_take, G.closedWord_drop]
  refine ⟨hp.2.1, ?_⟩
  rw [reverseWord, List.isChain_map, List.isChain_reverse]
  exact hp.2.2.imp (fun _ _ h => Ne.symm h)

theorem compatible_of_gates {j k t : ℕ} {p : G.Words j k} {x : G.WalkState}
    (hw : G.walkGate t (List.ofFn p.1) x) (hv : G.walkGate t (List.ofFn p.2) x)
    (hend : wordEnd G.next (List.ofFn p.1) x = wordEnd G.next (List.ofFn p.2) x)
    (hh : 0 < G.h) : G.compatible p := by
  have he := congrArg Prod.snd hend
  rw [G.wordEnd_site (List.ofFn p.1) x, G.wordEnd_site (List.ofFn p.2) x,
    wordDisplacement_scaled G.h (List.map G.letter (List.ofFn p.1)),
    wordDisplacement_scaled G.h (List.map G.letter (List.ofFn p.2))] at he
  have hh' : (G.h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdis := mul_left_cancel₀ hh' (add_left_cancel he)
  exact ⟨by simpa only [firstHalf, secondHalf, List.map_ofFn] using hdis,
    by simpa only [firstHalf, List.map_ofFn] using G.walkGate_chain hw,
    by simpa only [secondHalf, List.map_ofFn] using G.walkGate_chain hv⟩

namespace Admissible

variable {G} {A W : ℝ} (H : G.Admissible A W)

def labelEquiv : ((i : Fin G.J) → G.bands i) ≃ ↥G.D :=
  Equiv.ofBijective (fun t => ⟨G.tupleProd t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => H.tuple_injective (congrArg Subtype.val h), fun d => by
      obtain ⟨t, _, ht⟩ := mem_image.mp d.property
      exact ⟨t, Subtype.ext ht⟩⟩

def recordStep {j k : ℕ} (p : G.Words j k) (i : Fin (2 * k)) : SignedStep :=
  (G.closedWord p)[i.val]'(by rw [G.closedWord_length]; exact i.isLt)

def record {j k : ℕ} (p : G.Words j k) : (Fin (2 * k) → Bool) × G.ColumnAssignment (2 * k) := by
  let s := recordStep p
  have hs (i : Fin (2 * k)) : ((s i).tuple, (s i).padding) ∈ G.binPairs j := by
    exact G.closedWord_mem p (List.getElem_mem (by rw [G.closedWord_length]; exact i.isLt))
  exact (fun i => (s i).forward,
    fun c i => H.labelEquiv.symm ⟨(s i).tuple, (pair_members (hs i)).1⟩ c,
    fun i => ⟨(s i).padding, (pair_members (hs i)).2⟩)

include H

theorem record_walk {j k : ℕ} (p : G.Words j k) :
    (H.record p).2.walk (H.record p).1 = G.closedWord p := by
  have hlabel (d : ↥G.D) : G.tupleProd (H.labelEquiv.symm d) = d.val :=
    congrArg Subtype.val (H.labelEquiv.apply_symm_apply d)
  have he : List.ofFn (recordStep p) = G.closedWord p := by
    apply List.ext_getElem (by simp [G.closedWord_length])
    intro i hi hi'
    rw [List.getElem_ofFn]
    rfl
  calc
    _ = List.ofFn (recordStep p) := by
      unfold ColumnAssignment.walk columnTupleWord
      apply congrArg List.ofFn
      funext i
      have ht : columnTuple (H.record p).2.1 i = (recordStep p i).tuple := hlabel _
      rw [ht]
      change SignedStep.mk (recordStep p i).forward (recordStep p i).tuple (recordStep p i).padding = _
      cases recordStep p i
      rfl
    _ = _ := he

theorem record_injective {j k : ℕ} : Function.Injective (H.record (j := j) (k := k)) := by
  intro a b he
  apply G.closedWord_injective
  simpa only [H.record_walk] using congrArg (fun x => x.2.walk x.1) he

theorem closedPair_le {j : ℕ} (p : G.Words j ⌊G.L⌋₊) (x : G.State) {C : ℕ}
    (hL : 10 ≤ G.L) (hC : 1000 ≤ C) (hCA : (C : ℝ) ≤ A)
    (hcompare : wordDisplacement 1 (G.closedWord p) = 0 → ∀ a N : ℕ,
      Real.exp (G.L ^ C / 2) ≤ (N : ℝ) →
      |uniformAverage (fun u : Fin N => scalarWalkProduct 1 (G.modelWeight j 1)
        (a + G.l * u.val) (G.closedWord p)) - H.modelMean j (G.closedWord p)| ≤ Real.exp (-(G.L ^ 9))) :
    closedPairAverage G.blockEmbed G.next (G.physicalWeight j) ⌊G.T j⌋₊ x (List.ofFn p.1) (List.ofFn p.2) ≤
      (if G.compatible p then |H.modelMean j (G.closedWord p)| else 0) + Real.exp (-(G.L ^ 9)) := by
  let w := List.ofFn p.1
  let v := List.ofFn p.2
  let y := G.blockEmbed x
  let N : ℕ := ⌊G.T j⌋₊
  let m := G.h * G.l
  let ε := Real.exp (-(G.L ^ 9))
  have hm : 0 < m := Nat.mul_pos H.h_pos H.l_pos
  have hN : 0 < N := by
    have hh := H.progressions_long hL hC hCA j 0 hm
    have hp : 0 < progressionCount N m 0 := by exact_mod_cast (Real.exp_pos _).trans_le hh
    exact (lt_progressionCount_iff hm hm).mp hp
  have hnonneg : 0 ≤ (if G.compatible p then |H.modelMean j (G.closedWord p)| else 0) + ε := by
    split <;> positivity
  unfold closedPairAverage
  by_cases hpath : inBlock G.blockEmbed G.next w y ∧ inBlock G.blockEmbed G.next v y ∧
      wordEnd G.next w y = wordEnd G.next v y
  · rw [ite_eq_left hpath]
    apply abs_originAverage_le hN hm
    intro r hr
    let n := progressionCount N m r
    have hn := H.progressions_long hL hC hCA j r (mem_range.mp hr)
    let f (t : ℕ) := wordWeight G.next (G.physicalWeight j t) w y * wordWeight G.next (G.physicalWeight j t) v y
    change |∑ u ∈ range n, f (r + m * u)| ≤ _
    have hmCong (u : ℕ) : Int.ModEq (G.l : ℤ) ((r + m * u : ℕ) : ℤ) (r : ℤ) := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(G.h : ℤ) * (u : ℤ), ?_⟩
      simp only [m, Nat.cast_add, Nat.cast_mul]
      ring
    by_cases hgate : G.walkGate r w y ∧ G.walkGate r v y
    · have hgood := G.compatible_of_gates hgate.1 hgate.2 hpath.2.2 H.h_pos
      have hsD : wordDisplacement G.h (w.map G.letter) = wordDisplacement G.h (v.map G.letter) := by
        rw [wordDisplacement_scaled G.h (w.map G.letter), wordDisplacement_scaled G.h (v.map G.letter)]
        simpa only [firstHalf, secondHalf, List.map_ofFn, w, v] using
          congrArg (fun c => (G.h : ℤ) * c) hgood.1
      obtain ⟨a, ha⟩ := exists_scaled_origin H.period_pos H.period_coprime.symm (G.site r y)
      have heq (u : ℕ) : f (r + m * u) = scalarWalkProduct 1 (G.modelWeight j 1)
          ((a : ℤ) + (G.l : ℤ) * (u : ℤ)) (G.closedWord p) := by
        have hwt := (G.walkGate_congr (hmCong u) w y).mpr hgate.1
        have hvt := (G.walkGate_congr (hmCong u) v y).mpr hgate.2
        have hmod : Int.ModEq (G.period : ℤ) (G.site (r + m * u) y)
            ((G.h : ℤ) * ((a : ℤ) + (G.l : ℤ) * (u : ℤ))) := by
          have hleft : G.site (r + m * u) y = G.site r y + (G.h : ℤ) * (G.l : ℤ) * (u : ℤ) := by
            simp only [site, m, Nat.cast_add, Nat.cast_mul]
            ring
          have hright : (G.h : ℤ) * ((a : ℤ) + (G.l : ℤ) * (u : ℤ)) =
              (G.h : ℤ) * (a : ℤ) + (G.h : ℤ) * (G.l : ℤ) * (u : ℤ) := by ring
          rw [hleft, hright]
          exact ha.symm.add (Int.ModEq.refl _)
        have hflip := maskedSignedIntegerWeight_flip G.paddings actualPaddingCoefficient (G.eligible j)
          (actualPaddingVertex G.Q) (fun d => centeredTuple d.primeFactors) G.L G.K
          (fun _ => actualPaddingDegreeCut G.Q G.L) G.h
          (fun n => ¬ProhibitedSite G.h ⌊G.L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ G.binPairs j) n)
        simp only [f, G.wordWeight_scalar, hwt, hvt, ↓reduceIte]
        rw [scalarWalkProduct_closed_pair G.h (G.modelWeight j G.h) hflip _ _ _ hsD]
        simp only [w, v, List.map_ofFn]
        exact H.modelWalk_scaled (fun _ ha => G.closedWord_mem p ha) hmod
      have hc := hcompare (G.compatible_closed hgood) a n hn
      let z := H.modelMean j (G.closedWord p)
      let g (u : ℕ) := scalarWalkProduct 1 (G.modelWeight j 1) ((a : ℤ) + (G.l : ℤ) * (u : ℤ)) (G.closedWord p)
      have hu : uniformAverage (fun u : Fin n => g u.val) = (n : ℝ)⁻¹ * ∑ u ∈ range n, g u := by
        simp [uniformAverage, Fin.sum_univ_eq_sum_range, div_eq_inv_mul]
      change |uniformAverage (fun u : Fin n => g u.val) - z| ≤ ε at hc
      have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
      have hbound : |(n : ℝ)⁻¹ * ∑ u ∈ range n, g u| ≤ |z| + ε := by
        rw [hu] at hc
        calc
          _ = |((n : ℝ)⁻¹ * ∑ u ∈ range n, g u - z) + z| := by rw [sub_add_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn0)] at hbound
      simp only [hgood, ↓reduceIte, heq]
      exact (inv_mul_le_iff₀ hn0).mp hbound
    · have hz (u : ℕ) : f (r + m * u) = 0 := by
        by_cases hw : G.walkGate (r + m * u) w y
        · have hv : ¬G.walkGate (r + m * u) v y := fun hv =>
            hgate ⟨(G.walkGate_congr (hmCong u) w y).mp hw, (G.walkGate_congr (hmCong u) v y).mp hv⟩
          simp [f, G.wordWeight_scalar, hv]
        · simp [f, G.wordWeight_scalar, hw]
      simp only [hz, sum_const_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnonneg
  · rw [ite_eq_right hpath]
    exact hnonneg

end Admissible

private theorem record_pair_at {A W : ℝ} {G : Graph} (H : G.Admissible A W) {j k : ℕ}
    (p : G.Words j k) (i : Fin (2 * k)) :
    (columnTuple (H.record p).2.1 i, ((H.record p).2.2 i).val) ∈ G.binPairs j := by
  have hs : SignedStep.mk ((H.record p).1 i) (columnTuple (H.record p).2.1 i)
      ((H.record p).2.2 i).val ∈ (H.record p).2.walk (H.record p).1 :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [H.record_walk] at hs
  exact G.closedWord_mem p hs

theorem eventually_bound : ∃ C : ℕ, 1000 ≤ C ∧
    ∀ A W : ℝ, (C : ℝ) ≤ A → 10 ≤ W → ∀ᶠ L : ℝ in atTop,
    ∀ (G : Graph), G.L = L → G.Admissible A W → ∀ j ∈ G.bins,
      G.moment j ≤ (G.K * (4 * Real.exp 150 * Real.sqrt W) ^ G.J) ^ (2 * ⌊G.L⌋₊) := by
  obtain ⟨C, hC, hcompare⟩ := eventually_affineComparison
  refine ⟨C, hC, ?_⟩
  intro A W hCA hW
  filter_upwards [hcompare W hW, eventually_modelMoment W hW, eventually_ge_atTop (4800 : ℝ)]
    with L hcomp hmodel hL
  intro G hGL H j hj
  subst L
  let k : ℕ := ⌊G.L⌋₊
  let N : ℕ := ⌊G.T j⌋₊
  let ε := Real.exp (-(G.L ^ 9))
  let B := (G.K * (2 * Real.exp 150 * Real.sqrt W) ^ G.J) ^ (2 * k)
  let S : Finset (G.Words j k) := univ.filter G.compatible
  let bound (p : G.Words j k) := if G.compatible p then |H.modelMean j (G.closedWord p)| else 0
  let F (fwd : Fin (2 * k) → Bool) :=
    (S.filter (fun p => (H.record p).1 = fwd)).image (fun p => (H.record p).2)
  have hk : (k : ℝ) ≤ G.L := Nat.floor_le (by linarith)
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast H.L_ge)
  have hF (fwd) (a : G.ColumnAssignment (2 * k)) (ha : a ∈ F fwd) :
      ∃ p ∈ S, H.record p = (fwd, a) := by
    obtain ⟨p, hp, he⟩ := mem_image.mp ha
    exact ⟨p, (mem_filter.mp hp).1, Prod.ext (mem_filter.mp hp).2 he⟩
  have hsum (fwd : Fin (2 * k) → Bool) :
      ∑ a ∈ F fwd, |H.modelMean j (a.walk fwd)| ≤ (Real.exp (108 * G.L))⁻¹ * B := by
    have hb := hmodel G A H rfl j hj fwd (F fwd)
      (fun a ha i => by
        obtain ⟨p, _, he⟩ := hF fwd a ha
        simpa only [he] using record_pair_at H p i)
      (fun a ha => by
        obtain ⟨p, hp, he⟩ := hF fwd a ha
        have hw := H.record_walk p
        rw [he] at hw
        simpa only [hw] using G.compatible_chains ((mem_filter.mp hp).2))
      (fun a ha => by
        obtain ⟨p, hp, he⟩ := hF fwd a ha
        have hw := H.record_walk p
        rw [he] at hw
        simpa only [hw] using G.compatible_closed ((mem_filter.mp hp).2))
    exact (le_inv_mul_iff₀ (Real.exp_pos (108 * G.L))).mpr hb
  have hsum_pairs : ∑ p : G.Words j k, bound p ≤ (2 : ℝ) ^ (2 * k) * ((Real.exp (108 * G.L))⁻¹ * B) := by
    have heq : (∑ p : G.Words j k, bound p) = ∑ p ∈ S, |H.modelMean j (G.closedWord p)| := by
      simp only [S, bound, sum_filter]
    rw [heq, ← Finset.sum_fiberwise S (fun p => (H.record p).1) (fun p => |H.modelMean j (G.closedWord p)|)]
    calc
      _ ≤ ∑ _ : Fin (2 * k) → Bool, (Real.exp (108 * G.L))⁻¹ * B := by
        apply sum_le_sum
        intro fwd _
        have hi : Set.InjOn (fun p => (H.record p).2) (S.filter (fun p => (H.record p).1 = fwd) : Set (G.Words j k)) := by
          intro p hp q hq he
          apply H.record_injective
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
        refine le_trans (le_of_eq ?_) (hsum fwd)
        dsimp only [F]
        rw [sum_image hi]
        apply sum_congr rfl
        intro p hp
        rw [← H.record_walk p, (mem_filter.mp hp).2]
      _ = _ := by simp [Fintype.card_fin, nsmul_eq_mul]
  have hnd : (Fintype.card G.State : ℝ) ≤ Real.exp (106 * G.L) := H.card_states (by linarith)
  have hexpL : 2 ≤ Real.exp G.L := by linarith [Real.add_one_le_exp G.L]
  have hsigns : (2 : ℝ) ^ (2 * k) ≤ Real.exp (2 * G.L) := calc
    _ ≤ (Real.exp 1) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ = Real.exp (2 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfactor : (Fintype.card G.State : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * G.L) := calc
    _ ≤ Real.exp (106 * G.L) * Real.exp (2 * G.L) := mul_le_mul hnd hsigns (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hletter : (Fintype.card (G.Letter j) : ℝ) ≤ Real.exp (102 * G.L) := by
    have hc : Fintype.card (G.Letter j) = 2 * (G.binPairs j).card := by simp [two_mul]
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2 * Real.exp (101 * G.L) := mul_le_mul_of_nonneg_left (H.card_binPairs hj) (by norm_num)
      _ ≤ Real.exp G.L * Real.exp (101 * G.L) := mul_le_mul_of_nonneg_right hexpL (Real.exp_pos _).le
      _ = Real.exp (102 * G.L) := by rw [show 102 * G.L = G.L + 101 * G.L by ring, Real.exp_add]
  have hwc : (Fintype.card (G.Words j k) : ℝ) = (Fintype.card (G.Letter j) : ℝ) ^ (2 * k) := by
    simp [Fintype.card_prod, two_mul, pow_add]
  have herr : (Fintype.card G.State : ℝ) * (Fintype.card (G.Words j k) : ℝ) * ε ≤ 1 := by
    rw [hwc]
    calc
      _ ≤ Real.exp (106 * G.L) * (Real.exp (102 * G.L)) ^ (2 * k) * ε := by
        gcongr
      _ = Real.exp (106 * G.L + (2 * (k : ℝ)) * (102 * G.L) - G.L ^ 9) := by
        rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add (106 * G.L)]
        push_cast
        rfl
      _ ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hs : G.L ^ 3 ≤ G.L ^ 9 := pow_le_pow_right₀ H.L_ge (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ G.L by linarith),
          mul_nonneg (show 0 ≤ G.L - 4800 by linarith) (sq_nonneg G.L)]
  have hApprox (p : G.Words j k) (x : G.State) :
      closedPairAverage G.blockEmbed G.next (G.physicalWeight j) N x (List.ofFn p.1) (List.ofFn p.2) ≤ bound p + ε := by
    apply H.closedPair_le p x (by linarith) hC hCA
    intro hclosed a n hn
    have hc := hcomp G A H rfl j hj (H.record p).1 (H.record p).2 (record_pair_at H p)
      (by simpa only [H.record_walk] using hclosed) a n hn
    simpa only [H.record_walk] using hc
  have hK : 1 ≤ G.K := Real.one_le_exp (by positivity)
  have hP : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by
    have h₁ := Real.one_le_exp (show (0 : ℝ) ≤ 150 by norm_num)
    have h₂ : 1 ≤ Real.sqrt W := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [mul_le_mul h₁ h₂ (show (0 : ℝ) ≤ 1 by norm_num) (Real.exp_pos 150).le]
  have hBone : 1 ≤ B := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hP))
  have hmoment : G.moment j ≤ B + 1 := calc
    _ = ∑ x : G.State, ∑ p : G.Words j k,
        closedPairAverage G.blockEmbed G.next (G.physicalWeight j) N x (List.ofFn p.1) (List.ofFn p.2) := by
      simpa only [N, k, Fintype.sum_prod_type] using H.moment_eq_closedPairSum j
    _ ≤ ∑ _x : G.State, ∑ p : G.Words j k, (bound p + ε) :=
      sum_le_sum fun x _ => sum_le_sum fun p _ => hApprox p x
    _ ≤ (Fintype.card G.State : ℝ) * ((2 : ℝ) ^ (2 * k) * ((Real.exp (108 * G.L))⁻¹ * B) +
        (Fintype.card (G.Words j k) : ℝ) * ε) := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hsum_pairs le_rfl) (Nat.cast_nonneg _)
    _ = ((Fintype.card G.State : ℝ) * (2 : ℝ) ^ (2 * k)) * ((Real.exp (108 * G.L))⁻¹ * B) +
        (Fintype.card G.State : ℝ) * (Fintype.card (G.Words j k) : ℝ) * ε := by ring
    _ ≤ _ := by
      apply add_le_add _ herr
      calc
        _ ≤ Real.exp (108 * G.L) * ((Real.exp (108 * G.L))⁻¹ * B) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
  have h₂J : 2 ≤ (2 : ℝ) ^ G.J := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) H.J_pos
  have h₂exp : 2 ≤ ((2 : ℝ) ^ G.J) ^ (2 * k) := h₂J.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (show 1 ≤ 2 * k by omega))
  calc
    _ ≤ B * 2 := hmoment.trans (by linarith)
    _ ≤ B * ((2 : ℝ) ^ G.J) ^ (2 * k) := mul_le_mul_of_nonneg_left h₂exp (by positivity)
    _ = _ := by
      rw [show 4 * Real.exp 150 * Real.sqrt W = (2 * Real.exp 150 * Real.sqrt W) * 2 by ring]
      simp only [B, mul_pow]
      ring

end

end EpsOai007Trace.Graph
