import Conjectures.Erdos.EpsOai007WordwiseTrace.WalkModel

/-!
The column estimate is adapted from OpenAI math Family 007, commit 231fff3d,
Apache License 2.0, through the Goldbach DyadicChowlaOai007H1BaseBridge development.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations

open Finset Filter
open scoped Classical

variable {h J M k : ℕ} {P : Fin J → Finset ℕ}

lemma admissibleColumn_crude_cost (data : ProhibitedPrimeFamily h J M)
    (hP : ∀ j, P j ⊆ data.P) (L C : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hk : (k : ℝ) ≤ L)
    (hJ : (J : ℝ) ≤ C * Real.log L) (hM : (M : ℝ) ≤ 100 * Real.log L)
    {Q : Finset ℕ} (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q))
    (ha : ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) :
    columnCrudeCap L a * 2 ^ (2 * k * J + (singletonLabels (actualColumnLabel data hP a.1)).card) ≤
      Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2) := by
  have hs : (singletonLabels (actualColumnLabel data hP a.1)).card ≤ 2 * k * J := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      singletonLabels_card_le_slots (actualColumnLabel data hP a.1)
  apply columnCrudeCap_exp L (4 * C) a hL hlog (by push_cast; linarith)
  · have hs' : ((singletonLabels (actualColumnLabel data hP a.1)).card : ℝ) ≤ 2 * k * J := by
      exact_mod_cast hs
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (show (0 : ℝ) ≤ J by positivity) (show 0 ≤ 2 * L by positivity)
    push_cast
    nlinarith
  · intro i
    exact (show (((a.2 i).val).primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _
        (ha i)).trans hM


theorem eventually_admissible_column_trace (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ primeHarmonicMass data.P →
      primeHarmonicMass data.P ≤ L ^ (2 : ℕ) → primeHarmonicMass data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ crudePaddingWeight q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (F : Finset (ColumnPrimeAssignment J (2 * ⌊L⌋₊) P × (Fin (2 * ⌊L⌋₊) → Q))),
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take ⌊L⌋₊).IsChain
        (fun a b => a.tuple ≠ b.tuple) ∧
        ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop ⌊L⌋₊).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let D := 2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s
      Real.exp (108 * L) * (∑ a ∈ F,
        |prohibitedCenteredAverage data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (actualColumnLabel data hP a.1)
          (actualColumnWeight data u eligible g L K extra forward a)|) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_prohibited_column_trace_total h C 0 (2 * C + 1) (4 * C + 402) W
      hC (by norm_num) (by positivity) (by positivity) hW,
    eventually_trace_slot_budgets C hC, eventually_trace_witness_budgets C hC,
    eventually_trace_absorption, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    L htrace hslots hwitness habs hL hlog
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra forward F hpairs hchains
  dsimp only
  let k := ⌊L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let n := ⌊L ^ (1 / 12 : ℝ)⌋₊
  let D := 2 * k + n * s
  let label (a : ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) :=
    actualColumnLabel data hP a.1
  let base (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨0, (data.prime p).pos.trans_le (hB p.val p.property)⟩
  have hklo : L / 2 ≤ (k : ℝ) := hwitness.1
  have hkhi : (k : ℝ) ≤ L := hwitness.2.1
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hR : 0 < 2 * k := by omega
  have hJC : (J : ℝ) ≤ C * Real.log L :=
    (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hs := hslots k J M hkhi hJM
  obtain ⟨_, _, hspos, hslo, hnpos, hnhi, hKn, hKlo, hKhi, hDL, hcover⟩ := hwitness
  have hb := htrace J M B s D k n (n / 8) H Y Qmax Dmax data hB P Q F hR forward label base
    (actualColumnWeight data u eligible g L K extra forward) (columnCrudeCap L)
    (Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2)) 1 ⟨k, by omega⟩
    u (fun w i => eligible (columnTupleAtNat w i)) g K
    (fun w i => extra (columnTupleAtNat w i)) (actualColumnNext h forward) data.residueOrigin
    hJ hklo hkhi hJM hs.1 hs.2.1 hs.2.2 hP hVm hVM hVpoly hmass hPmass hQmass hM
    hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hpairs
    (fun a ha i => hqmax _ (hpairs a ha i))
    (fun a _ i j => hdmax (fun l => a.1 l i) j) (fun _ _ _ _ => rfl)
    (Real.exp_pos _).le le_rfl (by norm_num) (by simp)
    (fun a _ => columnCrudeCap_nonneg L (by linarith) a)
    (fun a _ z => actualColumnWeight_nonneg data u eligible g L K extra forward
      (by linarith) hu a z)
    (fun a _ z => actualColumnWeight_le_cap data u eligible g L K extra forward
      (by linarith) hu hub hg a z)
    (fun a ha => admissibleColumn_crude_cost data hP L C (by linarith) hlog hkhi hJC hM a (hpairs a ha))
    (fun a _ ha => columnCrudeCap_small L (by linarith) a ha)
    (fun a _ z t ht => actualColumnWeight_independent data hP u eligible g L K extra forward
      hsq hpool hgdep hextra a z t ht)
    (fun a _ z hz => actualColumnWeight_padding data u eligible g L K extra forward a z hz)
    le_rfl (fun a _ ha => hcover J _ hJC ha) hDL hnpos hnhi hKn hKlo hKhi hh hspos hslo
    (fun a ha => (hchains a ha).1) (fun a ha => (hchains a ha).2) (by linarith) hu
    (fun a _ z => actualColumnWeight_le_retained data u eligible g L K extra forward
      (by linarith) hu a z)
  exact habs J k K W _ hJ (by omega) hK hW hb


end DyadicChowlaOai007.TwoPointCorrelations

namespace EpsOai007Trace.Graph

open Finset Filter DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem primeMass_eq_sum (S : Finset ℕ) : primeHarmonicMass S = ∑ p ∈ S, (p : ℝ)⁻¹ :=
  Finset.sum_coe_sort S (fun p => (p : ℝ)⁻¹)

variable {G : Graph} {A W : ℝ} (H : G.Admissible A W)

def Admissible.modelFamily (j : ℕ) : ProhibitedPrimeFamily 1 G.J ⌊100 * Real.log G.L⌋₊ where
  P := G.P
  Q := G.Q
  pairs := G.binPairs j
  primeP := fun _ hp => H.P_prime hp
  primeQ := fun _ hp => (H.Q_mem hp).2.1
  disjoint := H.disjoint_P_Q
  excluded := fun _ hp => (H.P_prime hp).not_dvd_one
  tuple_squarefree := fun _ he => (H.D_factors (pair_members he).1).1
  padding_squarefree := fun _ he => (H.padding_factors (pair_members he).2).1
  tuple_card := fun _ he => (H.D_factors (pair_members he).1).2.2
  padding_card := fun _ he => Nat.le_floor (mem_filter.mp he).2.1
  tuple_pool := fun _ he => (H.pair_primeFactors_subset he).1
  padding_pool := fun _ he => (H.pair_primeFactors_subset he).2

def Admissible.modelMean (j : ℕ) (w : List SignedStep) : ℝ :=
  let F := H.modelFamily j
  (F.residueLaw ⌊Real.exp G.L⌋₊ (fun _ hp => H.prime_le_floor hp)).average fun r =>
    scalarWalkProduct 1 (G.modelWeight j 1) (F.residueOrigin r) w

abbrev ColumnAssignment (G : Graph) (R : ℕ) :=
  ColumnPrimeAssignment G.J R G.bands × (Fin R → ↥G.paddings)

def ColumnAssignment.walk {R : ℕ} (a : G.ColumnAssignment R) (fwd : Fin R → Bool) : List SignedStep :=
  columnTupleWord a.1 fwd (fun i => (a.2 i).val)

include H in
theorem Admissible.J_le_log (hW : 10 ≤ W) : (G.J : ℝ) ≤ Real.log G.L := by
  have hlog := Real.log_nonneg H.L_ge
  exact H.J_le.trans (div_le_self hlog (by linarith))

include H in
theorem Admissible.bin_product_bound {j : ℕ} (hj : j ∈ G.bins) {e : ℕ × ℕ}
    (he : e ∈ G.binPairs j) : (e.1 * e.2 : ℕ) < Real.exp (100 * G.L + 1) := by
  have hηpos : 0 < G.η := Real.exp_pos _
  have hη : G.η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg G.J))
  have hleft : (j : ℝ) ≤ 100 * G.L / G.η :=
    (show (j : ℝ) ≤ ⌊100 * G.L / G.η⌋₊ by exact_mod_cast (mem_Icc.mp hj).2).trans
      (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans H.L_ge)) hηpos.le))
  have hbin := (le_div_iff₀ hηpos).mp hleft
  have hd := (H.D_factors (pair_members he).1).1.ne_zero
  have hq := (H.padding_factors (pair_members he).2).1.ne_zero
  have hp : (0 : ℝ) < (e.1 * e.2 : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hq)
  have hu := (mem_filter.mp he).2.2.2
  rw [← Real.exp_log hp]
  apply Real.exp_lt_exp.mpr (hu.trans_le ?_)
  push_cast
  linarith

include H in
theorem Admissible.padding_bound {j : ℕ} (hj : j ∈ G.bins) {e : ℕ × ℕ}
    (he : e ∈ G.binPairs j) : e.2 ≤ ⌊Real.exp (100 * G.L + 1)⌋₊ := by
  have hd := (H.D_factors (pair_members he).1).1.ne_zero
  apply Nat.le_floor
  exact (show (e.2 : ℝ) ≤ (e.1 * e.2 : ℕ) by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd))).trans (H.bin_product_bound hj he).le

include H in
theorem Admissible.pair_product_injective {j : ℕ} :
    Set.InjOn (fun e : ℕ × ℕ => e.1 * e.2) (G.binPairs j : Set (ℕ × ℕ)) := by
  intro e he f hf h
  change e.1 * e.2 = f.1 * f.2 at h
  have hd (x : ℕ × ℕ) (hx : x ∈ G.binPairs j) := (H.D_factors (pair_members hx).1).1.ne_zero
  have hq (x : ℕ × ℕ) (hx : x ∈ G.binPairs j) := (H.padding_factors (pair_members hx).2).1.ne_zero
  have hcop (x y : ℕ × ℕ) (hx : x ∈ G.binPairs j) (hy : y ∈ G.binPairs j) :=
    (Nat.disjoint_primeFactors (hd x hx) (hq y hy)).mp
      (H.disjoint_P_Q.mono (H.pair_primeFactors_subset hx).1 (H.pair_primeFactors_subset hy).2)
  have h₁ : e.1 ∣ f.1 := by
    apply (Nat.coprime_iff_isRelPrime.mp (hcop e f he hf)).dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_right _ _
  have h₂ : f.1 ∣ e.1 := by
    apply (Nat.coprime_iff_isRelPrime.mp (hcop f e hf he)).dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_right _ _
  have hd_eq := Nat.dvd_antisymm h₁ h₂
  exact Prod.ext hd_eq (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hd e he)) (hd_eq.symm ▸ h))

include H in
theorem Admissible.card_binPairs {j : ℕ} (hj : j ∈ G.bins) :
    ((G.binPairs j).card : ℝ) ≤ Real.exp (101 * G.L) := by
  have hsub : (G.binPairs j).image (fun e => e.1 * e.2) ⊆ Icc 1 ⌊Real.exp (100 * G.L + 1)⌋₊ := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (H.pair_product_squarefree he).ne_zero,
      Nat.le_floor (H.bin_product_bound hj he).le⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn H.pair_product_injective, Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (show ((G.binPairs j).card : ℝ) ≤ ⌊Real.exp (100 * G.L + 1)⌋₊ by exact_mod_cast hc).trans
    ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith [H.L_ge])))

include H in
theorem Admissible.card_states (hL : 2 ≤ G.L) :
    (Fintype.card (↥G.D × Fin G.M) : ℝ) ≤ Real.exp (106 * G.L) := by
  have hd : G.D ⊆ Icc 1 ⌊Real.exp (2 * G.L)⌋₊ := by
    intro d hd
    have hd0 := (H.D_factors hd).1.ne_zero
    obtain ⟨t, _, rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, Nat.le_floor (H.tuple_bound t)⟩
  have hdc : G.D.card ≤ ⌊Real.exp (2 * G.L)⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hd
  have hD : (G.D.card : ℝ) ≤ Real.exp (2 * G.L) :=
    (show (G.D.card : ℝ) ≤ ⌊Real.exp (2 * G.L)⌋₊ by exact_mod_cast hdc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hM : (G.M : ℝ) ≤ Real.exp (104 * G.L) := by
    have hceil := Nat.ceil_lt_add_one (Real.exp_pos (103 * G.L)).le
    have hm : (1 : ℝ) ≤ Real.exp (103 * G.L) := Real.one_le_exp (by linarith)
    have hl : 2 ≤ Real.exp G.L := by linarith [Real.add_one_le_exp G.L]
    change (⌈Real.exp (103 * G.L)⌉₊ : ℝ) ≤ Real.exp (104 * G.L)
    rw [show 104 * G.L = 103 * G.L + G.L by ring, Real.exp_add]
    nlinarith
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  calc
    _ ≤ Real.exp (2 * G.L) * Real.exp (104 * G.L) :=
      mul_le_mul hD hM (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_modelMoment (W : ℝ) (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Graph) (A : ℝ) (H : G.Admissible A W), G.L = L →
      ∀ j ∈ G.bins, ∀ (fwd : Fin (2 * ⌊G.L⌋₊) → Bool)
        (F : Finset (G.ColumnAssignment (2 * ⌊G.L⌋₊))),
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ G.binPairs j) →
      (∀ a ∈ F, ((a.walk fwd).take ⌊G.L⌋₊).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
        ((a.walk fwd).drop ⌊G.L⌋₊).IsChain (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, wordDisplacement 1 (a.walk fwd) = 0) →
      Real.exp (108 * G.L) * (∑ a ∈ F, |H.modelMean j (a.walk fwd)|) ≤
        (G.K * (2 * Real.exp 150 * Real.sqrt W) ^ G.J) ^ (2 * ⌊G.L⌋₊) := by
  filter_upwards [eventually_admissible_column_trace 1 101 W (by norm_num) (by norm_num) (by linarith),
      eventually_ge_atTop (2 : ℝ)] with L htrace hL
  intro G A H hEq j hj fwd F hpair hchain hclosed
  subst L
  let B := ⌊Real.exp G.L⌋₊
  let S := H.modelFamily j
  have hB : ∀ p ∈ S.P ∪ S.Q, p ≤ B := fun _ hp => H.prime_le_floor hp
  have hm : (⌊100 * Real.log G.L⌋₊ : ℝ) ≤ 100 * Real.log G.L :=
    Nat.floor_le (by positivity [Real.log_nonneg H.L_ge])
  have hBP : 1 ≤ B := Nat.le_floor (Real.one_le_exp (by linarith))
  have hmass {R : Finset ℕ} (hR : R ⊆ G.P ∪ G.Q) : primeHarmonicMass R ≤ G.L ^ (2 : ℕ) := by
    rw [primeMass_eq_sum]
    exact (H.pool_mass_le hR).trans (by nlinarith)
  have hlow : ∀ p ∈ S.P, ⌈Real.exp (G.L ^ (199 / 200 : ℝ))⌉₊ ≤ p := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact Nat.ceil_le.mpr (H.band_bounds hi).1
  have hdmax (t : (i : Fin G.J) → G.bands i) (i : Fin G.J) :
      (∏ l ∈ univ.erase i, (t l).val) ≤ ⌊Real.exp (2 * G.L)⌋₊ := by
    have ht : (∏ l ∈ univ.erase i, (t l).val) ≤ G.tupleProd t :=
      Finset.prod_le_prod_of_subset_of_one_le (erase_subset _ _) fun l _ _ => (H.band_prime (t l).property).pos
    exact ht.trans (Nat.le_floor (H.tuple_bound t))
  have hpad (q : ℕ) (hq : q ∈ G.paddings) := H.padding_factors hq
  have hJK : ((G.J + ⌊100 * Real.log G.L⌋₊ : ℕ) : ℝ) ≤ 101 * Real.log G.L := by
    push_cast
    linarith [H.J_le_log hW]
  have hg (n : ℤ) : 1 ≤ actualPaddingVertex G.Q n ^ 2 := by
    rw [actualPaddingVertex_sq]
    exact actualPaddingWeight_one_le _ _
  have hK : 1 ≤ G.K := Real.one_le_exp (by positivity)
  have htrace' := htrace G.J ⌊100 * Real.log G.L⌋₊ B ⌈Real.exp (G.L ^ (199 / 200 : ℝ))⌉₊ B
    ⌊Real.exp (100 * G.L + 1)⌋₊ ⌊Real.exp (2 * G.L)⌋₊ S hB G.bands G.paddings band_subset_P
    H.J_pos hJK (fun i => by rw [primeMass_eq_sum]; linarith [(H.mass i).1])
    (fun i => by rw [primeMass_eq_sum]; exact (H.mass i).2)
    (fun i => hmass ((band_subset_P i).trans subset_union_left))
    (by rw [primeMass_eq_sum]; exact H.P_mass_pos (by linarith))
    (hmass subset_union_left) (hmass subset_union_right) hm (fun _ _ hp => H.band_prime hp)
    (fun i i' hne => H.disjoint i i' hne.symm) hlow (fun p hp => hB p (mem_union_left _ hp))
    hBP (Nat.floor_le (Real.exp_pos _).le) (Nat.le_ceil _) (Nat.floor_le (Real.exp_pos _).le)
    (Nat.floor_le (Real.exp_pos _).le) (fun _ h => H.padding_bound hj h) hdmax
    (fun q hq => (hpad q hq).1) (fun q hq => (hpad q hq).2)
    actualPaddingCoefficient (actualPaddingVertex G.Q) G.K (G.eligible j)
    (fun _ => actualPaddingDegreeCut G.Q G.L) actualPaddingCoefficient_nonneg
    (fun _ => le_rfl) hg hK (actualPaddingVertex_residue_congr G.Q)
    (fun _ => actualPaddingDegreeCut_residue_congr G.Q G.L) fwd F hpair hchain
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le) htrace'
  apply sum_congr rfl
  intro a ha
  congr 1
  exact maskedClosedWord_residue_average S hB a.1 fwd (fun i => (a.2 i).val)
    (fun _ _ hp => H.band_prime hp) (fun i i' hne => H.disjoint i i' hne.symm)
    (actualColumnLabel S band_subset_P a.1) (fun _ _ => rfl)
    ⌊G.L ^ (1 / 10 : ℝ)⌋₊ _ (by
      have : 1 ≤ ⌊G.L⌋₊ := Nat.le_floor (by exact_mod_cast H.L_ge)
      omega) (by omega) (hclosed a ha) G.paddings actualPaddingCoefficient (G.eligible j)
    (actualPaddingVertex G.Q) G.L G.K (fun _ => actualPaddingDegreeCut G.Q G.L)
    (actualPaddingVertex_ne_zero G.Q)

end

end EpsOai007Trace.Graph
