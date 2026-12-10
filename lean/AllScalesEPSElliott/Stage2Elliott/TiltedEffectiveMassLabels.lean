import AllScalesEPSElliott.Stage2Elliott.ArithmeticGraph
import AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset
open scoped Classical
noncomputable section

variable (G : Stage2Graph.Data)

abbrev Tuple := (i : Fin G.J) → G.bands i

def tupleProduct (x : G.Tuple) := ∏ i, (x i : ℕ)

theorem tuple_entry_injective {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    Function.Injective (fun i => (x i : ℕ)) := by
  intro i j he
  change (x i : ℕ) = x j at he
  by_contra hn
  exact (disjoint_left.mp (ha.2.2.2.2.2.2.2.2.1 i j hn)) (x i).2 (he.symm ▸ (x j).2)

theorem tuple_entry_prime {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) (i : Fin G.J) :
    (x i : ℕ).Prime := by
  obtain ⟨Y,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  exact (hY i _ (x i).2).1

theorem tuple_primeFactors {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    (G.tupleProduct x).primeFactors = univ.image fun i => (x i : ℕ) := by
  let S := univ.image fun i => (x i : ℕ)
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact G.tuple_entry_prime ha x i
  have heq : (∏ p ∈ S, p) = G.tupleProduct x := prod_image (G.tuple_entry_injective ha x).injOn
  rw [← heq]
  exact Nat.primeFactors_prod hs

theorem tupleProduct_injective {A : ℝ} (ha : G.Admissible A) : Function.Injective G.tupleProduct := by
  intro x y hxy
  have hf := congrArg Nat.primeFactors hxy
  rw [G.tuple_primeFactors ha,G.tuple_primeFactors ha] at hf
  funext i
  have hm : (x i : ℕ) ∈ univ.image (fun j => (y j : ℕ)) := hf ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  have h : i = j := by
    by_contra hn
    exact disjoint_left.mp (ha.2.2.2.2.2.2.2.2.1 i j hn) (x i).2 (hj ▸ (y j).2)
  subst j
  exact Subtype.ext hj.symm

theorem tuple_log_bound {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    Real.log (G.tupleProduct x) < 2*G.L := by
  obtain ⟨Y,hY,hp⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  unfold tupleProduct
  push_cast
  rw [Real.log_prod (fun i _ => by exact_mod_cast (G.tuple_entry_prime ha x i).ne_zero)]
  exact (sum_le_sum (fun i _ => (hp i _ (x i).2).2.2.2.1)).trans_lt hY

theorem q_prime {A : ℝ} (ha : G.Admissible A) {p : ℕ} (hp : p ∈ G.Q) :
    p.Prime ∧ p%5 ≠ 1 := by
  rw [ha.2.2.2.2.2.2.1] at hp
  exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩

theorem q_paddingFactors {A : ℝ} (ha : G.Admissible A) {t : Finset ℕ} (ht : t ⊆ G.Q) :
    (paddingProduct t).primeFactors = t := Nat.primeFactors_prod fun _ hp => (G.q_prime ha (ht hp)).1

theorem q_paddingProduct_injOn {A : ℝ} (ha : G.Admissible A) :
    Set.InjOn paddingProduct (G.Q.powerset : Set (Finset ℕ)) := by
  intro t ht s hs h
  exact (G.q_paddingFactors ha (mem_powerset.mp ht)).symm.trans
    ((congrArg Nat.primeFactors h).trans (G.q_paddingFactors ha (mem_powerset.mp hs)))

theorem tuple_padding_coprime {A : ℝ} (ha : G.Admissible A) (x : G.Tuple)
    {t : Finset ℕ} (ht : t ⊆ G.Q) : (G.tupleProduct x).Coprime (paddingProduct t) := by
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro i
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hpi := G.tuple_entry_prime ha x i
  have hpp := G.q_prime ha (ht hp)
  exact (Nat.coprime_primes hpi hpp.1).mpr (fun he =>
    hpp.2 (he ▸ (hY i _ (x i).2).2.1))

theorem mult_prime_product {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hi : Set.InjOn p s)
    (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) :
    f (∏ i ∈ s, p i) = ∏ i ∈ s, f (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert i s hs ih =>
    have hpi := hp i (mem_insert_self ..)
    have hps (j : ι) (hj : j ∈ s) := hp j (mem_insert_of_mem hj)
    have hin : Set.InjOn p s := hi.mono (by exact Finset.subset_insert i s)
    rw [prod_insert hs,prod_insert hs, hf.2.2 _ _ hpi.pos (prod_pos fun j hj => (hps j hj).pos) ?_,
      ih hps hin]
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro j hj
    exact (Nat.coprime_primes hpi (hps j hj)).mpr fun he =>
      hs (hi (mem_insert_self ..) (mem_insert_of_mem hj) he ▸ hj)

end
end AllScalesEPSElliott.Stage2Graph.Data
