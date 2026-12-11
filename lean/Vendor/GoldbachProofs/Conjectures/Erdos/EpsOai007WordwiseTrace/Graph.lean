import Conjectures.Erdos.EpsOai007TruncatedSiteWeight

namespace EpsOai007Trace

open Finset
open scoped Classical

noncomputable section

structure Graph where
  L : ℝ
  X : ℝ
  J : ℕ
  bands : Fin J → Finset ℕ
  Q : Finset ℕ
  h : ℕ
  l : ℕ
  b : ℤ

abbrev Step := Bool × (ℕ × ℕ)

def padProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def degree (R : Finset ℕ) (n : ℤ) : ℕ := (R.filter fun p : ℕ => (p : ℤ) ∣ n).card

def paddingWeight (q : ℕ) : ℝ := (4 : ℝ) ^ q.primeFactors.card

def centered (d : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((if (p : ℤ) ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹)

namespace Graph

variable (G : Graph)

def P : Finset ℕ := univ.biUnion G.bands

def tupleProd (t : (i : Fin G.J) → G.bands i) : ℕ := ∏ i, (t i : ℕ)

def D : Finset ℕ := univ.image G.tupleProd

def paddings : Finset ℕ := G.Q.powerset.image padProd

def η : ℝ := Real.exp (-(G.J : ℝ))

def K : ℝ := Real.exp (4 * (G.J : ℝ))

def bins : Finset ℕ := Icc 0 ⌊100 * G.L / G.η⌋₊

def T (j : ℕ) : ℝ := G.X * Real.exp ((j : ℝ) * G.η)

def M : ℕ := ⌈Real.exp (103 * G.L)⌉₊

def eligible (j d q : ℕ) : Prop :=
  let x := Real.log ((d * q : ℕ) : ℝ)
  (j : ℝ) * G.η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * G.η

def binPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  (G.D ×ˢ G.paddings).filter fun x =>
    (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧ G.eligible j x.1 x.2

def siteWeight (n : ℤ) : ℝ := (5 : ℝ) ^ degree G.Q n

def displacement (s : Step) : ℤ :=
  (if s.1 then 1 else -1) * (G.h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)

def reverseWalk (w : List Step) : List Step := w.reverse.map fun s => (!s.1, s.2)

def forwardProhibited (w : List Step) : Prop :=
  3 ≤ w.length ∧ w.length ≤ ⌊G.L ^ (1 / 10 : ℝ)⌋₊ ∧
  (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
  (∀ p ∈ G.P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
    p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ∧
  ∃ first last : Step, w.head? = some first ∧ w.getLast? = some last ∧
    ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
      ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map G.displacement).sum

def rare (j : ℕ) (n : ℤ) : Prop :=
  ∃ w : List Step, G.forwardProhibited w ∧
    (∀ v : List Step, v <:+: w → v.length < w.length →
      ¬G.forwardProhibited v ∧ ¬G.forwardProhibited (reverseWalk v)) ∧
    ∀ i : Fin w.length, w[i].2 ∈ G.binPairs j ∧
      ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map G.displacement).sum

def density (j d : ℕ) (n : ℤ) : ℝ :=
  ∑ q : ↥G.Q.powerset,
    let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
    if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * G.η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * G.η
    then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ degree G.Q n else 0

def keep (j d : ℕ) (n : ℤ) : Prop :=
  (degree G.Q n : ℝ) ≤ 400 * Real.log G.L ∧ G.density j d n ≤ G.K / G.L ∧ ¬G.rare j n

def forwardEdge (j t : ℕ) (e : ↥(G.binPairs j)) : Matrix (Fin G.M) (Fin G.M) ℂ :=
  fun i i' =>
    let n : ℕ := t + i.val + 1
    let n' : ℕ := t + i'.val + 1
    let d : ℕ := e.val.1
    let q : ℕ := e.val.2
    if n' = n + G.h * q * d ∧ q ∣ n ∧ Int.ModEq (G.l : ℤ) (n : ℤ) (G.b * (q : ℤ) * (d : ℤ)) ∧
        G.keep j d (n : ℤ) ∧ G.keep j d (n' : ℤ) then
      ((G.L * paddingWeight q * centered d (n : ℤ) /
        Real.sqrt (G.siteWeight (n : ℤ) * G.siteWeight (n' : ℤ)) : ℝ) : ℂ)
    else 0

def label {j : ℕ} (e : ↥(G.binPairs j)) : ↥G.D :=
  ⟨e.val.1, (mem_product.mp (mem_filter.mp e.property).1).1⟩

def nonbacktrackingStep (la : ↥G.D) (edge : Matrix (Fin G.M) (Fin G.M) ℂ) :
    Matrix (↥G.D × Fin G.M) (↥G.D × Fin G.M) ℂ :=
  fun a c => if a.1 ≠ c.1 ∧ c.1 = la then edge a.2 c.2 else 0

abbrev Letter (j : ℕ) := ↥(G.binPairs j) ⊕ ↥(G.binPairs j)

def letterMatrix (j t : ℕ) : G.Letter j → Matrix (↥G.D × Fin G.M) (↥G.D × Fin G.M) ℂ :=
  Sum.elim (fun e => G.nonbacktrackingStep (G.label e) (G.forwardEdge j t e))
    (fun e => G.nonbacktrackingStep (G.label e) (G.forwardEdge j t e).conjTranspose)

def wordOperator (j t : ℕ) (w : Fin ⌊G.L⌋₊ → G.Letter j) : Matrix (↥G.D × Fin G.M) (↥G.D × Fin G.M) ℂ :=
  (List.ofFn fun r => G.letterMatrix j t (w r)).prod

def moment (j : ℕ) : ℝ :=
  let k : ℕ := ⌊G.L⌋₊
  let N : ℕ := ⌊G.T j⌋₊
  ∑ i : ↥G.D × Fin G.M, ∑ i' : ↥G.D × Fin G.M,
    ∑ w : Fin k → G.Letter j, ∑ v : Fin k → G.Letter j,
      ‖∑ t ∈ range N, ((N : ℝ)⁻¹ : ℂ) * (G.wordOperator j t w i i' * star (G.wordOperator j t v i i'))‖

structure Admissible (A W : ℝ) : Prop where
  L_ge : 1 ≤ G.L
  X_ge : Real.exp (G.L ^ A) ≤ G.X
  h_pos : 1 ≤ G.h
  h_le : (G.h : ℝ) ≤ G.L ^ (1 / 100 : ℝ)
  l_pos : 1 ≤ G.l
  l_le : (G.l : ℝ) ≤ Real.exp G.L
  padding : G.Q = (Nat.primesLE ⌊Real.exp G.L⌋₊).filter
    (fun p : ℕ => G.L ^ (100 : ℕ) < (p : ℝ) ∧ p % 5 ≠ 1)
  coprime : ∀ p ∈ G.Q ∪ G.P, Nat.Coprime p (G.l * G.h)
  disjoint : ∀ i i' : Fin G.J, i ≠ i' → Disjoint (G.bands i) (G.bands i')
  J_pos : 1 ≤ G.J
  J_le : (G.J : ℝ) ≤ Real.log G.L / (1200 * W)
  mass : ∀ i : Fin G.J, W ≤ ∑ p ∈ G.bands i, (p : ℝ)⁻¹ ∧ ∑ p ∈ G.bands i, (p : ℝ)⁻¹ ≤ 2 * W
  bounds : ∃ Y : Fin G.J → ℝ, (∑ i, Y i) < 2 * G.L ∧ ∀ i : Fin G.J, ∀ p ∈ G.bands i,
    Nat.Prime p ∧ p % 5 = 1 ∧ G.L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ G.L

variable {G} {A W : ℝ} (H : G.Admissible A W)

theorem band_subset_P (i : Fin G.J) : G.bands i ⊆ G.P := fun _ hp =>
  mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

namespace Admissible

include H

theorem band_prime {i : Fin G.J} {p : ℕ} (hp : p ∈ G.bands i) : p.Prime := by
  obtain ⟨Y, _, hY⟩ := H.bounds
  exact (hY i p hp).1

theorem P_prime {p : ℕ} (hp : p ∈ G.P) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact H.band_prime hi

theorem Q_mem {p : ℕ} (hp : p ∈ G.Q) : p ≤ ⌊Real.exp G.L⌋₊ ∧ p.Prime ∧ p % 5 ≠ 1 := by
  rw [H.padding] at hp
  obtain ⟨hprime, _, hmod⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp hprime).1, (Nat.mem_primesLE.mp hprime).2, hmod⟩

theorem disjoint_P_Q : Disjoint G.P G.Q := by
  refine disjoint_left.mpr fun p hp hq => (H.Q_mem hq).2.2 ?_
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨Y, _, hY⟩ := H.bounds
  exact (hY i p hi).2.1

theorem band_bounds {i : Fin G.J} {p : ℕ} (hp : p ∈ G.bands i) :
    Real.exp (G.L ^ (199 / 200 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp G.L := by
  obtain ⟨Y, _, hY⟩ := H.bounds
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hY i p hp).1.pos
  constructor
  · rw [← Real.exp_log hp0]
    exact Real.exp_le_exp.mpr (hY i p hp).2.2.1
  · rw [← Real.exp_log hp0]
    exact Real.exp_le_exp.mpr (hY i p hp).2.2.2.2

theorem prime_le_floor {p : ℕ} (hp : p ∈ G.P ∪ G.Q) : p ≤ ⌊Real.exp G.L⌋₊ := by
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact Nat.le_floor (H.band_bounds hi).2
  · exact (H.Q_mem hp).1

theorem P_mass_pos (hW : 1 ≤ W) : 1 ≤ ∑ p ∈ G.P, (p : ℝ)⁻¹ := by
  let i : Fin G.J := ⟨0, H.J_pos⟩
  exact (hW.trans (H.mass i).1).trans
    (sum_le_sum_of_subset_of_nonneg (band_subset_P i) fun _ _ _ => by positivity)

theorem pool_mass_le {S : Finset ℕ} (hS : S ⊆ G.P ∪ G.Q) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1 + G.L := by
  have hs : S ⊆ Icc 1 ⌊Real.exp G.L⌋₊ := by
    intro p hp
    have hprime : p.Prime := (mem_union.mp (hS hp)).elim H.P_prime fun hq => (H.Q_mem hq).2.1
    exact mem_Icc.mpr ⟨hprime.pos, H.prime_le_floor (hS hp)⟩
  have hh := harmonic_floor_le_one_add_log (Real.exp G.L)
    (Real.one_le_exp (zero_le_one.trans H.L_ge))
  rw [Real.log_exp] at hh
  have hsum := sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p))
  exact hsum.trans (by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh)

theorem tuple_injOn (t : (i : Fin G.J) → G.bands i) :
    Set.InjOn (fun i => (t i : ℕ)) Set.univ := by
  intro i _ i' _ he
  by_contra hn
  change (t i : ℕ) = (t i' : ℕ) at he
  exact disjoint_left.mp (H.disjoint i i' hn) (t i).property (he ▸ (t i').property)

theorem tuple_factors (t : (i : Fin G.J) → G.bands i) :
    (G.tupleProd t).primeFactors = univ.image (fun i => (t i : ℕ)) := by
  have hprod : (∏ p ∈ univ.image (fun i => (t i : ℕ)), p) = G.tupleProd t :=
    Finset.prod_image (fun i _ i' _ he => H.tuple_injOn t (Set.mem_univ i) (Set.mem_univ i') he)
  rw [← hprod]
  exact Nat.primeFactors_prod (fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact H.band_prime (t i).property)

theorem tuple_injective : Function.Injective G.tupleProd := by
  intro t t' he
  funext i
  apply Subtype.ext
  have hp : (t i : ℕ) ∈ (G.tupleProd t).primeFactors := by
    rw [H.tuple_factors]
    exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
  rw [he, H.tuple_factors] at hp
  obtain ⟨i', _, he'⟩ := mem_image.mp hp
  have hi : i' = i := by
    by_contra hn
    exact disjoint_left.mp (H.disjoint i' i hn) (t' i').property (he' ▸ (t i).property)
  subst i'
  exact he'.symm

theorem D_factors {d : ℕ} (hd : d ∈ G.D) :
    Squarefree d ∧ d.primeFactors ⊆ G.P ∧ d.primeFactors.card = G.J := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hd
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ i' _ hne
      change IsRelPrime (t i : ℕ) (t i' : ℕ)
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (H.band_prime (t i).property) (H.band_prime (t i').property)).mpr
        (fun he => hne (H.tuple_injOn t (Set.mem_univ i) (Set.mem_univ i') he))
    · exact fun i _ => (H.band_prime (t i).property).prime.squarefree
  · rw [H.tuple_factors]
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact band_subset_P i (t i).property
  · rw [H.tuple_factors, card_image_of_injOn (fun i _ i' _ he =>
      H.tuple_injOn t (Set.mem_univ i) (Set.mem_univ i') he), card_univ, Fintype.card_fin]

theorem padding_factors {q : ℕ} (hq : q ∈ G.paddings) : Squarefree q ∧ q.primeFactors ⊆ G.Q := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
  have hprime : ∀ p ∈ s, Nat.Prime p := fun p hp => (H.Q_mem ((mem_powerset.mp hs) hp)).2.1
  have hf : (padProd s).primeFactors = s := Nat.primeFactors_prod hprime
  constructor
  · change Squarefree (∏ p ∈ s, p)
    rw [← hf]
    exact Nat.squarefree_prod_primeFactors (padProd s)
  · rw [hf]
    exact mem_powerset.mp hs

theorem tuple_bound (t : (i : Fin G.J) → G.bands i) :
    (G.tupleProd t : ℝ) ≤ Real.exp (2 * G.L) := by
  obtain ⟨Y, hY, hbounds⟩ := H.bounds
  rw [tupleProd, Nat.cast_prod]
  calc
    _ ≤ ∏ i : Fin G.J, Real.exp (Y i) := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by
      have hp : (0 : ℝ) < (t i : ℕ) := by exact_mod_cast (H.band_prime (t i).property).pos
      rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr (hbounds i (t i) (t i).property).2.2.2.1)
    _ = Real.exp (∑ i, Y i) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hY.le

theorem period_coprime : Nat.Coprime (padProd (G.P ∪ G.Q)) G.h := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact (Nat.coprime_mul_iff_right.mp (H.coprime p (by rwa [union_comm] at hp))).2

end Admissible

theorem pair_members {j : ℕ} {e : ℕ × ℕ} (he : e ∈ G.binPairs j) : e.1 ∈ G.D ∧ e.2 ∈ G.paddings :=
  mem_product.mp (mem_filter.mp he).1

end Graph

end

end EpsOai007Trace
