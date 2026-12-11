import Mathlib

set_option Elab.async false

/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope/Defs.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Shared definitions and elementary helpers for the deleted-edge envelope bound

Sets up the parameter structure `EnvData` matching the frozen statement of
`Conjectures.Erdos.EpsOai007DeletedEnvelope`, proves disjointness of bins and prime sets,
elementary CRT / residue-class counting bounds, envelope divisor expansions,
the right-endpoint shift reduction `n ↦ n + h * q * d`, and the truncated
Bonferroni / exponential-binomial inequalities.
-/

namespace EpsOai007DeletedEnvelope

open Finset Classical

def padProd (q : Finset ℕ) : ℕ := ∏ p ∈ q, p

noncomputable def deg (R : Finset ℕ) (n : ℤ) : ℕ :=
  (R.filter (fun p : ℕ => (p : ℤ) ∣ n)).card

noncomputable def uW (q : ℕ) : ℝ := (4 : ℝ) ^ q.primeFactors.card

noncomputable def env (d : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((if (p : ℤ) ∣ n then (1 : ℝ) else 0) + (p : ℝ)⁻¹)

def revWalk (w : List (Bool × (ℕ × ℕ))) : List (Bool × (ℕ × ℕ)) :=
  w.reverse.map (fun s => (!s.1, s.2))

/-- Core parameters and hypotheses of the deleted-edge envelope bound. -/
structure EnvData where
  A : ℝ
  W : ℝ
  L : ℝ
  X : ℝ
  J : ℕ
  bands : Fin J → Finset ℕ
  Q : Finset ℕ
  h : ℕ
  l : ℕ
  Y : Fin J → ℝ
  hA : 1000 ≤ A
  hW : 10 ≤ W
  hL1 : 1 ≤ L
  hX : Real.exp (L ^ A) ≤ X
  hh1 : 1 ≤ h
  hhU : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)
  hl1 : 1 ≤ l
  hlU : (l : ℝ) ≤ Real.exp L
  hQ_eq : Q = (Nat.primesLE ⌊Real.exp L⌋₊).filter (fun p : ℕ => L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1)
  hcop : ∀ p ∈ Q ∪ Finset.univ.biUnion bands, Nat.Coprime p (l * h)
  hdisj : ∀ i i' : Fin J, i ≠ i' → Disjoint (bands i) (bands i')
  hJ1 : 1 ≤ J
  hJU : (J : ℝ) ≤ Real.log L / (1200 * W)
  hmass : ∀ i : Fin J, W ≤ ∑ p ∈ bands i, (p : ℝ)⁻¹ ∧ ∑ p ∈ bands i, (p : ℝ)⁻¹ ≤ 2 * W
  hYsum : ∑ i : Fin J, Y i < 2 * L
  hband : ∀ i : Fin J, ∀ p ∈ bands i,
    Nat.Prime p ∧ p % 5 = 1 ∧ L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ Y i ∧ Real.log (p : ℝ) ≤ L

namespace EnvData

variable (E : EnvData)

noncomputable def P : Finset ℕ := Finset.univ.biUnion E.bands

noncomputable def D : Finset ℕ :=
  (Finset.univ : Finset ((i : Fin E.J) → E.bands i)).image
    (fun t => ∏ i : Fin E.J, (t i : ℕ))

noncomputable def η : ℝ := Real.exp (-(E.J : ℝ))

noncomputable def K : ℝ := Real.exp (4 * (E.J : ℝ))

noncomputable def V : ℝ := ∏ i : Fin E.J, ∑ p ∈ E.bands i, (p : ℝ)⁻¹

noncomputable def S : ℝ := ∏ p ∈ E.Q, (1 + 4 / (p : ℝ))

noncomputable def bins : Finset ℕ := Finset.Icc 0 ⌊100 * E.L / E.η⌋₊

noncomputable def T (j : ℕ) : ℝ := E.X * Real.exp ((j : ℝ) * E.η)

noncomputable def binPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  (E.D ×ˢ (E.Q.powerset.image padProd)).filter (fun x =>
    let y := Real.log ((x.1 * x.2 : ℕ) : ℝ)
    (x.2.primeFactors.card : ℝ) ≤ 100 * Real.log E.L ∧
      (j : ℝ) * E.η ≤ y ∧ y < ((j + 1 : ℕ) : ℝ) * E.η)

def disp (s : Bool × (ℕ × ℕ)) : ℤ :=
  (if s.1 then 1 else -1) * (E.h : ℤ) * (s.2.2 : ℤ) * (s.2.1 : ℤ)

def fwdProhib (w : List (Bool × (ℕ × ℕ))) : Prop :=
  3 ≤ w.length ∧ w.length ≤ ⌊E.L ^ (1 / 10 : ℝ)⌋₊ ∧
  (∀ i : ℕ, ∀ hi : i + 1 < w.length, (w[i]'(Nat.lt_of_succ_lt hi)).2.1 ≠ (w[i + 1]'hi).2.1) ∧
  (∀ p ∈ E.P, ∀ i j k : Fin w.length, i ≤ j → j ≤ k →
    p ∣ w[i].2.1 → p ∣ w[k].2.1 → p ∣ w[j].2.1) ∧
  ∃ (first last : Bool × (ℕ × ℕ)), w.head? = some first ∧ w.getLast? = some last ∧
    ∃ p ∈ first.2.1.primeFactors, ¬p ∣ last.2.1 ∧
      ∃ a : ℕ, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ ((w.drop a).map E.disp).sum

def rare (j : ℕ) (n : ℤ) : Prop :=
  ∃ w : List (Bool × (ℕ × ℕ)), E.fwdProhib w ∧
    (∀ v : List (Bool × (ℕ × ℕ)), List.IsInfix v w → v.length < w.length →
      ¬E.fwdProhib v ∧ ¬E.fwdProhib (revWalk v)) ∧
    ∀ i : Fin w.length, w[i].2 ∈ E.binPairs j ∧
      ((w[i].2.1 * w[i].2.2 : ℕ) : ℤ) ∣ n + ((w.take i.val).map E.disp).sum

noncomputable def dens (j d : ℕ) (n : ℤ) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset ↥E.Q.powerset),
    let x := Real.log ((padProd q.val * d : ℕ) : ℝ)
    if (∀ p ∈ q.val, (p : ℤ) ∣ n) ∧ (j : ℝ) * E.η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * E.η
    then (4 : ℝ) ^ q.val.card / (5 : ℝ) ^ deg E.Q n else 0

def keep (j d : ℕ) (n : ℤ) : Prop :=
  ((deg E.Q n : ℝ) ≤ 400 * Real.log E.L ∧ E.dens j d n ≤ E.K / E.L ∧ ¬E.rare j n) ∧
    (deg E.P n : ℝ) ≤ 6 * E.W * (E.J : ℝ)

/-! ## Basic structural lemmas on `Q`, `P`, `D`, `V`, `S` -/

lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

lemma one_le_prod_nn {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  simpa using prod_le_prod_nn s (fun _ => (1 : ℝ)) f (fun _ _ => zero_le_one) hf

lemma prime_dvd_finset_prod_exists {α : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset α) (f : α → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

lemma mem_Q_iff {p : ℕ} :
    p ∈ E.Q ↔ p ≤ ⌊Real.exp E.L⌋₊ ∧ Nat.Prime p ∧ E.L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1 := by
  rw [E.hQ_eq, Finset.mem_filter, Nat.mem_primesLE]
  tauto

lemma Q_prime {p : ℕ} (hp : p ∈ E.Q) :
    Nat.Prime p ∧ (p : ℝ) ≤ Real.exp E.L ∧ E.L ^ (100 : ℝ) < (p : ℝ) ∧ p % 5 ≠ 1 := by
  obtain ⟨hle, hpr, h2, h3⟩ := E.mem_Q_iff.mp hp
  refine ⟨hpr, ?_, h2, h3⟩
  have hcast : (p : ℝ) ≤ (⌊Real.exp E.L⌋₊ : ℝ) := by exact_mod_cast hle
  exact hcast.trans (Nat.floor_le (Real.exp_pos _).le)

lemma P_mem_iff {p : ℕ} : p ∈ E.P ↔ ∃ i : Fin E.J, p ∈ E.bands i := by
  simp [P]

lemma P_prime {p : ℕ} (hp : p ∈ E.P) :
    Nat.Prime p ∧ p % 5 = 1 ∧ E.L ^ (199 / 200 : ℝ) ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ E.L := by
  obtain ⟨i, hi⟩ := E.P_mem_iff.mp hp
  have hb := E.hband i p hi
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2⟩

lemma disjoint_Q_P : Disjoint E.Q E.P := by
  rw [Finset.disjoint_left]
  intro p hpQ hpP
  exact (E.Q_prime hpQ).2.2.2 (E.P_prime hpP).2.1

lemma padProd_primeFactors {q : Finset ℕ} (hq : q ⊆ E.Q) :
    (padProd q).primeFactors = q := by
  unfold padProd
  induction q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haQ : a ∈ E.Q := hq (Finset.mem_insert_self a s)
    have hsQ : s ⊆ E.Q := fun x hx => hq (Finset.mem_insert_of_mem hx)
    have hap : Nat.Prime a := (E.Q_prime haQ).1
    have hspos : ∏ p ∈ s, p ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun p hp => (E.Q_prime (hsQ hp)).1.ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul hap.ne_zero hspos,
      hap.primeFactors, ih hsQ, Finset.singleton_union]

lemma padProd_injOn : Set.InjOn padProd (E.Q.powerset : Set (Finset ℕ)) := by
  intro s hs t ht hst
  have hs' : s ⊆ E.Q := Finset.mem_powerset.mp hs
  have ht' : t ⊆ E.Q := Finset.mem_powerset.mp ht
  have h1 := congrArg Nat.primeFactors hst
  rwa [E.padProd_primeFactors hs', E.padProd_primeFactors ht'] at h1

lemma padProd_pos {q : Finset ℕ} (hq : q ⊆ E.Q) : 0 < padProd q := by
  unfold padProd
  exact Finset.prod_pos fun p hp => (E.Q_prime (hq hp)).1.pos

lemma padProd_dvd_iff {q : Finset ℕ} (hq : q ⊆ E.Q) (n : ℤ) :
    ((padProd q : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ q, (p : ℤ) ∣ n := by
  unfold padProd
  induction q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haQ : a ∈ E.Q := hq (Finset.mem_insert_self a s)
    have hsQ : s ⊆ E.Q := fun x hx => hq (Finset.mem_insert_of_mem hx)
    have hap : Nat.Prime a := (E.Q_prime haQ).1
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpp : Nat.Prime p := (E.Q_prime (hsQ hp)).1
      exact (Nat.coprime_primes hap hpp).mpr fun hEq => ha (hEq ▸ hp)
    rw [Finset.prod_insert ha, Nat.cast_mul]
    constructor
    · intro hmul p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact (dvd_mul_right (p : ℤ) _).trans hmul
      · exact (ih hsQ).mp ((dvd_mul_left _ (a : ℤ)).trans hmul) p hps
    · intro hall
      have ha_dvd : (a : ℤ) ∣ n := hall a (Finset.mem_insert_self a s)
      have hs_dvd : ((∏ p ∈ s, p : ℕ) : ℤ) ∣ n :=
        (ih hsQ).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp)
      exact (IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) ha_dvd hs_dvd)

lemma D_tuple_inj :
    Function.Injective (fun t : (i : Fin E.J) → E.bands i => ∏ i : Fin E.J, (t i : ℕ)) := by
  intro t₁ t₂ hEq
  dsimp only at hEq
  funext i
  have hp1 : Nat.Prime (t₁ i : ℕ) := (E.hband i _ (t₁ i).2).1
  have hdvd : (t₁ i : ℕ) ∣ ∏ j : Fin E.J, (t₂ j : ℕ) := by
    rw [← hEq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := prime_dvd_finset_prod_exists hp1 Finset.univ (fun j => (t₂ j : ℕ)) hdvd
  have hp2 : Nat.Prime (t₂ j : ℕ) := (E.hband j _ (t₂ j).2).1
  have hval : (t₁ i : ℕ) = (t₂ j : ℕ) := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hj
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (E.hdisj i j hne) (t₁ i).2 (hval ▸ (t₂ j).2)
  subst hij
  exact Subtype.ext hval

lemma D_mem_primeFactors {d : ℕ} (hd : d ∈ E.D) :
    d.primeFactors.card = E.J ∧ d.primeFactors ⊆ E.P ∧ 0 < d ∧
    (d : ℝ) ≤ Real.exp (2 * E.L) ∧
    (∀ i : Fin E.J, ∃ p ∈ E.bands i, p ∣ d) := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hd
  have hpr : ∀ i : Fin E.J, Nat.Prime (t i : ℕ) := fun i => (E.hband i _ (t i).2).1
  have hne : ∀ i j : Fin E.J, i ≠ j → (t i : ℕ) ≠ (t j : ℕ) := by
    intro i j hij hEq
    exact Finset.disjoint_left.mp (E.hdisj i j hij) (t i).2 (hEq ▸ (t j).2)
  have hpf : (∏ i : Fin E.J, (t i : ℕ)).primeFactors =
      Finset.univ.image (fun i : Fin E.J => (t i : ℕ)) := by
    have hprod_pf : ∀ (s : Finset (Fin E.J)),
        (∏ i ∈ s, (t i : ℕ)).primeFactors = s.image (fun i => (t i : ℕ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs0 : ∏ i ∈ s, (t i : ℕ) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; exact fun i _ => (hpr i).ne_zero
        rw [Finset.prod_insert ha, Nat.primeFactors_mul (hpr a).ne_zero hs0,
          (hpr a).primeFactors, ih, Finset.image_insert, Finset.singleton_union]
    exact hprod_pf Finset.univ
  have hinj : Set.InjOn (fun i : Fin E.J => (t i : ℕ)) (Set.univ : Set (Fin E.J)) := by
    intro i _ j _ hEq
    by_contra hij; exact hne i j hij hEq
  have hpos : 0 < ∏ i : Fin E.J, (t i : ℕ) := Finset.prod_pos fun i _ => (hpr i).pos
  have hle : ((∏ i : Fin E.J, (t i : ℕ) : ℕ) : ℝ) ≤ Real.exp (2 * E.L) := by
    rw [Nat.cast_prod]
    calc ∏ i : Fin E.J, ((t i : ℕ) : ℝ)
        ≤ ∏ i : Fin E.J, Real.exp (E.Y i) := by
          refine prod_le_prod_nn Finset.univ _ _ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
          have h1 := (E.hband i _ (t i).2).2.2.2.1
          calc ((t i : ℕ) : ℝ) = Real.exp (Real.log ((t i : ℕ) : ℝ)) :=
                (Real.exp_log (by exact_mod_cast (hpr i).pos)).symm
            _ ≤ Real.exp (E.Y i) := Real.exp_le_exp.mpr h1
      _ = Real.exp (∑ i : Fin E.J, E.Y i) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * E.L) := Real.exp_le_exp.mpr E.hYsum.le
  refine ⟨?_, ?_, hpos, hle, fun i => ⟨t i, (t i).2, Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩⟩
  · rw [hpf, Finset.card_image_of_injOn (by simpa using hinj), Finset.card_univ, Fintype.card_fin]
  · rw [hpf]
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact E.P_mem_iff.mpr ⟨i, (t i).2⟩

lemma sum_inv_D : ∑ d ∈ E.D, (d : ℝ)⁻¹ = E.V := by
  unfold D V
  rw [Finset.sum_image (fun t₁ _ t₂ _ h => E.D_tuple_inj h)]
  have h1 : ∀ t : (i : Fin E.J) → E.bands i,
      ((∏ i : Fin E.J, (t i : ℕ) : ℕ) : ℝ)⁻¹ = ∏ i : Fin E.J, ((t i : ℕ) : ℝ)⁻¹ := by
    intro t; rw [Nat.cast_prod, Finset.prod_inv_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin E.J) (p : E.bands i) => ((p : ℕ) : ℝ)⁻¹)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_coe_sort (E.bands i) (fun p => (p : ℝ)⁻¹)]

lemma sum_uW_inv_Q :
    ∑ q ∈ E.Q.powerset, (4 : ℝ) ^ q.card / (padProd q : ℝ) = E.S := by
  unfold S padProd
  have hcomm : ∏ p ∈ E.Q, (1 + 4 / (p : ℝ)) = ∏ p ∈ E.Q, (4 / (p : ℝ) + 1) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]

lemma V_ge_W_pow : E.W ^ E.J ≤ E.V := by
  unfold V
  calc E.W ^ E.J = ∏ _i : Fin E.J, E.W := by simp
    _ ≤ ∏ i : Fin E.J, ∑ p ∈ E.bands i, (p : ℝ)⁻¹ :=
        prod_le_prod_nn Finset.univ _ _ (fun _ _ => by linarith [E.hW]) fun i _ => (E.hmass i).1

lemma V_le_twoW_pow : E.V ≤ (2 * E.W) ^ E.J := by
  unfold V
  calc ∏ i : Fin E.J, ∑ p ∈ E.bands i, (p : ℝ)⁻¹
      ≤ ∏ _i : Fin E.J, (2 * E.W) :=
        prod_le_prod_nn Finset.univ _ _ (fun i _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun i _ => (E.hmass i).2
    _ = (2 * E.W) ^ E.J := by simp

lemma V_pos : 0 < E.V := lt_of_lt_of_le (by have := E.hW; positivity) E.V_ge_W_pow

lemma S_ge_one : 1 ≤ E.S := by
  unfold S
  refine one_le_prod_nn E.Q _ fun p _ => ?_
  have : 0 ≤ 4 / (p : ℝ) := by positivity
  linarith

lemma S_pos : 0 < E.S := lt_of_lt_of_le zero_lt_one E.S_ge_one

lemma binPairs_disjoint {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (E.binPairs j₁) (E.binPairs j₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [binPairs, Finset.mem_filter] at hx1 hx2
  have hη : 0 < E.η := Real.exp_pos _
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have : ((j₁ + 1 : ℕ) : ℝ) * E.η ≤ (j₂ : ℝ) * E.η := mul_le_mul_of_nonneg_right hle hη.le
    linarith [hx1.2.2.2, hx2.2.2.1]
  · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    have : ((j₂ + 1 : ℕ) : ℝ) * E.η ≤ (j₁ : ℝ) * E.η := mul_le_mul_of_nonneg_right hle hη.le
    linarith [hx2.2.2.2, hx1.2.2.1]

lemma T_ge_X (j : ℕ) : E.X ≤ E.T j := by
  unfold T
  have hXpos : 0 < E.X := lt_of_lt_of_le (Real.exp_pos _) E.hX
  have hge1 : 1 ≤ Real.exp ((j : ℝ) * E.η) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  nlinarith

/-! ## Elementary CRT residue counting & envelope expansion -/

lemma card_Icc_dvd_shift_le (N M : ℕ) (hM : 0 < M) (s : ℤ) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => (M : ℤ) ∣ (n : ℤ) + s)).card : ℝ) ≤
      (N : ℝ) / (M : ℝ) + 1 := by
  set Sset := (Finset.Icc 1 N).filter (fun n : ℕ => (M : ℤ) ∣ (n : ℤ) + s)
  rcases Sset.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  set n₀ := Sset.min' hne
  have hn₀ : n₀ ∈ Sset := Finset.min'_mem Sset hne
  have hsub : Sset ⊆ (Finset.range (N / M + 1)).image (fun k => n₀ + k * M) := by
    intro n hn
    have hge : n₀ ≤ n := Finset.min'_le Sset n hn
    have hd1 : (M : ℤ) ∣ (n : ℤ) + s := (Finset.mem_filter.mp hn).2
    have hd0 : (M : ℤ) ∣ (n₀ : ℤ) + s := (Finset.mem_filter.mp hn₀).2
    have hdiff : (M : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
      simpa using dvd_sub hd1 hd0
    have hdiffN : M ∣ n - n₀ := by
      have : ((n - n₀ : ℕ) : ℤ) = (n : ℤ) - (n₀ : ℤ) := Int.ofNat_sub hge
      rw [← this] at hdiff
      exact Int.ofNat_dvd.mp hdiff
    obtain ⟨k, hk⟩ := hdiffN
    have hn_le : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn0_pos : 1 ≤ n₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₀).1).1
    have hk_lt : k < N / M + 1 := by
      have hkm : M * k ≤ N := by omega
      have : k ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr (by linarith)
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, by rw [mul_comm k M]; omega⟩
  have hcard : Sset.card ≤ N / M + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hcast : (Sset.card : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
  linarith

lemma env_eq_sum_powerset (d : ℕ) (n : ℤ) :
    env d n = ∑ s ∈ d.primeFactors.powerset,
      (if ∀ p ∈ s, (p : ℤ) ∣ n then (1 : ℝ) else 0) *
      ∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹ := by
  unfold env
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  by_cases h : ∀ p ∈ s, (p : ℤ) ∣ n
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun p hp => ite_eq_left (h p hp)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p, hp, hnd⟩ := h
    exact Finset.prod_eq_zero hp (ite_eq_right hnd)

lemma env_shift_eq (d q hval : ℕ) (n : ℤ) :
    env d (n + (hval : ℤ) * (q : ℤ) * (d : ℤ)) = env d n := by
  unfold env
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpd : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hiff : (p : ℤ) ∣ n + (hval : ℤ) * (q : ℤ) * (d : ℤ) ↔ (p : ℤ) ∣ n := by
    have hmul : (p : ℤ) ∣ (hval : ℤ) * (q : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right hpd _
    exact ⟨fun h1 => by simpa using dvd_sub h1 hmul, fun h1 => dvd_add h1 hmul⟩
  simp only [hiff]

lemma env_nonneg (d : ℕ) (n : ℤ) : 0 ≤ env d n :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity

lemma uW_nonneg (q : ℕ) : 0 ≤ uW q := by unfold uW; positivity

/-- Right-endpoint reduction: shifting `n ↦ n + h * e.2 * e.1` reduces the right endpoint
    to the exact same unweighted left-endpoint sum over `Finset.Icc 1 (2 * ⌊T j⌋₊)`. -/
lemma right_endpoint_shift_le (j : ℕ) (Bad : ℕ → ℤ → Prop)
    (hshift : ∀ e ∈ E.binPairs j, E.h * e.2 * e.1 ≤ ⌊E.T j⌋₊) :
    ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊, ∑ e ∈ E.binPairs j,
      (if e.2 ∣ n ∧ Bad e.1 ((n + E.h * e.2 * e.1 : ℕ) : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    ∑ m ∈ Finset.Icc 1 (2 * ⌊E.T j⌋₊), ∑ e ∈ E.binPairs j,
      (if e.2 ∣ m ∧ Bad e.1 (m : ℤ) then uW e.2 * env e.1 (m : ℤ) else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 (2 * ⌊E.T j⌋₊))]
  refine Finset.sum_le_sum fun e he => ?_
  set sh := E.h * e.2 * e.1
  have hsh_le : sh ≤ ⌊E.T j⌋₊ := hshift e he
  have hmap : ∑ n ∈ Finset.Icc 1 ⌊E.T j⌋₊,
      (if e.2 ∣ n ∧ Bad e.1 ((n + sh : ℕ) : ℤ) then uW e.2 * env e.1 (n : ℤ) else 0) =
      ∑ m ∈ (Finset.Icc 1 ⌊E.T j⌋₊).image (· + sh),
      (if e.2 ∣ m ∧ Bad e.1 (m : ℤ) then uW e.2 * env e.1 (m : ℤ) else 0) := by
    rw [Finset.sum_image (fun a _ b _ hab => Nat.add_right_cancel hab)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdvd : e.2 ∣ n + sh ↔ e.2 ∣ n := by
      have h1 : e.2 ∣ sh := ⟨E.h * e.1, by dsimp only [sh]; ring⟩
      exact ⟨fun h2 => (Nat.dvd_add_left h1).mp h2, fun h2 => dvd_add h2 h1⟩
    have henv : env e.1 ((n + sh : ℕ) : ℤ) = env e.1 (n : ℤ) := by
      have hcast : ((n + sh : ℕ) : ℤ) = (n : ℤ) + (E.h : ℤ) * (e.2 : ℤ) * (e.1 : ℤ) := by
        dsimp only [sh]; push_cast; ring
      rw [hcast, env_shift_eq]
    simp only [hdvd, henv]
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => by
    split_ifs
    · exact mul_nonneg (uW_nonneg _) (env_nonneg _ _)
    · exact le_rfl
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_Icc] at hn ⊢
  omega

/-- Elementary Bonferroni alternating upper bound for even truncation `2 * r`:
    for `x ∈ [0, 1]` and any `N, r : ℕ`, `(1 - x)^N ≤ ∑ k ∈ range (2*r + 1), (-x)^k * C(N, k)`. -/
lemma pow_one_sub_le_alt_sum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N r : ℕ) :
    (1 - x) ^ N ≤ ∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose N k : ℝ) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ']
  | succ N ih =>
    have hstep : ∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose (N + 1) k : ℝ) =
        (1 - x) * (∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose N k : ℝ)) +
        x * (-x) ^ (2 * r) * (Nat.choose N (2 * r) : ℝ) := by
      have h1 : ∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose (N + 1) k : ℝ) =
          1 + ∑ k ∈ Finset.range (2 * r), (-x) ^ (k + 1) * ((Nat.choose N k : ℝ) + (Nat.choose N (k + 1) : ℝ)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have h2 : ∑ k ∈ Finset.range (2 * r), (-x) ^ (k + 1) * ((Nat.choose N k : ℝ) + (Nat.choose N (k + 1) : ℝ)) =
          (-x) * (∑ k ∈ Finset.range (2 * r), (-x) ^ k * (Nat.choose N k : ℝ)) +
          ((∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose N k : ℝ)) - 1) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
        · rw [Finset.sum_range_succ']
          simp
      have h3 : ∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose N k : ℝ) =
          (∑ k ∈ Finset.range (2 * r), (-x) ^ k * (Nat.choose N k : ℝ)) +
          (-x) ^ (2 * r) * (Nat.choose N (2 * r) : ℝ) := Finset.sum_range_succ _ _
      linear_combination h1 + h2 + x * h3
    rw [pow_succ', hstep]
    have hrem : 0 ≤ x * (-x) ^ (2 * r) * (Nat.choose N (2 * r) : ℝ) := by
      have hev : (-x) ^ (2 * r) = (x ^ 2) ^ r := by rw [pow_mul, neg_sq]
      rw [hev]; positivity
    have hmul : (1 - x) * (1 - x) ^ N ≤
        (1 - x) * ∑ k ∈ Finset.range (2 * r + 1), (-x) ^ k * (Nat.choose N k : ℝ) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    linarith

/-- Elementary Stirling lower bound: `(k : ℝ)^k / Real.exp k ≤ (k.factorial : ℝ)`. -/
lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) ^ k) / Real.exp (k : ℝ) ≤ (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_le_iff₀ hfac] at h1
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- Sum of products over `k`-subsets is bounded by `(∑ f)^k / k!`. -/
lemma sum_powersetCard_prod_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (k : ℕ) :
    ∑ t ∈ s.powersetCard k, ∏ a ∈ t, f a ≤ (∑ a ∈ s, f a) ^ k / (k.factorial : ℝ) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hfack : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [le_div_iff₀ hfac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hdouble : ((k : ℝ) + 1) * ∑ t ∈ s.powersetCard (k + 1), ∏ a ∈ t, f a =
        ∑ a ∈ s, f a * ∑ u ∈ (s.erase a).powersetCard k, ∏ b ∈ u, f b := by
      have h1 : ∀ t ∈ s.powersetCard (k + 1),
          ((k : ℝ) + 1) * ∏ a ∈ t, f a = ∑ a ∈ t, f a * ∏ b ∈ t.erase a, f b := by
        intro t ht
        have hcard : (t.card : ℝ) = (k : ℝ) + 1 := by
          exact_mod_cast (Finset.mem_powersetCard.mp ht).2
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun a ha => (Finset.mul_prod_erase t f ha).symm
      rw [Finset.mul_sum]
      calc ∑ t ∈ s.powersetCard (k + 1), ((k : ℝ) + 1) * ∏ a ∈ t, f a
          = ∑ t ∈ s.powersetCard (k + 1), ∑ a ∈ t, f a * ∏ b ∈ t.erase a, f b :=
            Finset.sum_congr rfl h1
        _ = ∑ t ∈ s.powersetCard (k + 1), ∑ a ∈ s, if a ∈ t then f a * ∏ b ∈ t.erase a, f b else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]
        _ = ∑ a ∈ s, ∑ t ∈ (s.powersetCard (k + 1)).filter (fun t => a ∈ t),
              f a * ∏ b ∈ t.erase a, f b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
        _ = ∑ a ∈ s, f a * ∑ u ∈ (s.erase a).powersetCard k, ∏ b ∈ u, f b := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun t _ => t.erase a) ?_ ?_ ?_ ?_
            · intro t ht
              rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.erase_subset_erase a ht.1.1, ?_⟩
              rw [Finset.card_erase_of_mem ht.2, ht.1.2]; omega
            · intro t₁ ht₁ t₂ ht₂ hEq
              rw [Finset.mem_filter] at ht₁ ht₂
              rw [← Finset.insert_erase ht₁.2, ← Finset.insert_erase ht₂.2, hEq]
            · intro u hu
              rw [Finset.mem_powersetCard] at hu
              refine ⟨insert a u, ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_powersetCard]
                have ha_not : a ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
                refine ⟨⟨Finset.insert_subset ha (hu.1.trans (Finset.erase_subset a s)), ?_⟩,
                  Finset.mem_insert_self a u⟩
                rw [Finset.card_insert_of_notMem ha_not, hu.2]
              · have ha_not : a ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
                exact Finset.erase_insert ha_not
            · intro _ _; rfl
    calc (∑ t ∈ s.powersetCard (k + 1), ∏ a ∈ t, f a) * (((k : ℝ) + 1) * (k.factorial : ℝ))
        = (((k : ℝ) + 1) * ∑ t ∈ s.powersetCard (k + 1), ∏ a ∈ t, f a) * (k.factorial : ℝ) := by ring
      _ = (∑ a ∈ s, f a * ∑ u ∈ (s.erase a).powersetCard k, ∏ b ∈ u, f b) * (k.factorial : ℝ) := by
          rw [hdouble]
      _ = ∑ a ∈ s, f a * ((∑ u ∈ (s.erase a).powersetCard k, ∏ b ∈ u, f b) * (k.factorial : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ a ∈ s, f a * (∑ b ∈ s.erase a, f b) ^ k := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hf a ha)
          have hih := ih (s.erase a) (fun b hb => hf b (Finset.mem_of_mem_erase hb))
          rwa [le_div_iff₀ hfack] at hih
      _ ≤ ∑ a ∈ s, f a * (∑ b ∈ s, f b) ^ k := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hf a ha)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun b hb => hf b (Finset.mem_of_mem_erase hb))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a s) fun b hb _ => hf b hb) k
      _ = (∑ a ∈ s, f a) ^ k * ∑ a ∈ s, f a := by rw [← Finset.sum_mul, mul_comm]

end EnvData

end EpsOai007DeletedEnvelope
