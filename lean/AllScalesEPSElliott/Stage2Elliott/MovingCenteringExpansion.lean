import AllScalesEPSElliott.Stage2Elliott.DirectedGraphCorrelation
import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels
import AllScalesEPSElliott.HighFrequency.RoughMRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset DirectedSpectral ComplexConjugate
open scoped Classical
noncomputable section

def extractionPhase (f g : ℕ → ℂ) (r : ℕ) := star (sgn0 (f r*g r))

theorem extractionPhase_split (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) {r z : ℕ} (hr : 0 < r) (hz : 0 < z) (hc : r.Coprime z) :
    extractionPhase f g (r*z)*(f r*g r) = (‖f r*g r‖:ℂ) * extractionPhase f g z := by
  unfold extractionPhase
  rw [hf.2.2 _ _ hr hz hc,hg.2.2 _ _ hr hz hc,
    show f r*f z*(g r*g z) = (f r*g r)*(f z*g z) by ring,sgn0_mul,star_mul',
    ← star_sgn0_mul_self (f r*g r)]
  ring

/-- The integral congruence has the same residue after projection to Z/lZ. -/
theorem congruent_iff (G : Stage2Graph.Data) (n d q : ℕ) :
    G.congruent n d q ↔ (n:ZMod G.l) = (G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l) := by
  rw [congruent,← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [mul_assoc]

def dilationSum (G : Stage2Graph.Data) (f g : ℕ → ℂ) (N r z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (N/r), if (v:ZMod G.l) = (G.b:ZMod G.l)*z then
    f (r*v)*g (r*(v+G.h*z)) else 0

theorem binPair_factors (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) :
    Squarefree d ∧ 0 < q ∧ q.Coprime d ∧ (q*d).Coprime G.l := by
  obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
  change _ ∧ _ ∧ (paddingProduct s).Coprime (G.tupleProduct x) ∧ _
  have hsQ := mem_powerset.mp hs
  have hterm (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Coprime G.l :=
    (ha.2.2.2.2.2.2.2.1 _ hp).of_dvd_right (dvd_mul_right ..)
  have eqprod : (∏ p ∈ (G.tupleProduct x).primeFactors, p) = G.tupleProduct x := by
    rw [G.tuple_primeFactors ha x,prod_image (G.tuple_entry_injective ha x).injOn]
    rfl
  have hsqd := Nat.squarefree_prod_primeFactors (G.tupleProduct x)
  rw [eqprod] at hsqd
  refine ⟨hsqd,prod_pos fun p hp => (G.q_prime ha (hsQ hp)).1.pos,
    (G.tuple_padding_coprime ha x hsQ).symm,Nat.coprime_mul_iff_left.mpr ⟨?_,?_⟩⟩
  · exact Nat.coprime_prod_left_iff.mpr fun p hp => hterm p (mem_union_left _ (hsQ hp))
  · apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact hterm _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(x i).2⟩))

private theorem split_prime_subsets {d : ℕ} (hd : Squarefree d) (F : ℕ → ℕ → ℂ) :
    (∑ t ∈ d.primeFactors.powerset, F (∏ p ∈ d.primeFactors \ t,p) (∏ p ∈ t,p)) =
    ∑ d' ∈ d.divisors, F d' (d/d') := by
  rw [← Nat.sum_divisorsAntidiagonal, Nat.sum_divisorsAntidiagonal']
  apply sum_bij (fun t _ => ∏ p ∈ t,p)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_,hd.ne_zero⟩
    have hdvd := Finset.prod_dvd_prod_of_subset t d.primeFactors (fun p : ℕ => p) (mem_powerset.mp ht)
    rwa [Nat.prod_primeFactors_of_squarefree hd] at hdvd
  · intro t ht s hs e
    simpa only [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp))]
        using congrArg Nat.primeFactors e
  · intro n hn
    have hn' := Nat.dvd_of_mem_divisors hn
    exact ⟨n.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hn' hd.ne_zero),
      Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hn')⟩
  · intro t ht
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hd (mem_powerset.mp ht)]

/-- Exact bin summand after expansion by divisors d′, with z=d/d′.
The progression uses bz, whereas the additive shift is hz. -/
theorem centered_term_expansion (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) (N : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N,G.summand a f g n d q) =
      (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, let z := d/d'
        (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z := by
  obtain ⟨hd,hq,hc,hl⟩ := G.binPair_factors ha he
  let : NeZero G.l := ⟨Nat.ne_of_gt ha.2.2.2.2.1⟩
  let P := d.primeFactors
  have hp (p : ℕ) (hh : p ∈ P) := Nat.prime_of_mem_primeFactors hh
  have hprod : (∏ p ∈ P,p) = d := Nat.prod_primeFactors_of_squarefree hd
  have hraw := HighFrequency.raw_centered_prefix q N P (G.b:ZMod G.l) hq hp
    (hprod.symm ▸ hc) (hprod.symm ▸ hl) (fun n => f n*g (G.arrival n d q)) (fun _ => 1)
  dsimp only at hraw
  rw [hprod] at hraw
  simp only [map_one,mul_one] at hraw
  let F (d' z : ℕ) := (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z
  change _ = (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, F d' (d/d')
  rw [← split_prime_subsets hd F]
  trans (u q:ℂ)*a d q * ∑ n ∈ Icc 1 N,
    (∏ p ∈ P, ((if p∣n then (1:ℂ) else 0)-(p:ℂ)⁻¹)) *
      (if q∣n ∧ (n:ZMod G.l)=(G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l)
        then f n*g (G.arrival n d q) else 0)
  · rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [summand,G.congruent_iff]
    split
    · simp only [Complex.ofReal_mul,centered,Complex.ofReal_prod,Complex.ofReal_sub,
        Complex.ofReal_inv,Complex.ofReal_natCast,incidence,Int.natCast_dvd_natCast,apply_ite,
        Complex.ofReal_one,Complex.ofReal_zero,P]
      ring
    · simp
  · rw [hraw]
    congr 1
    apply sum_congr rfl
    intro t ht
    let d' := ∏ p ∈ P \ t,p
    let z := ∏ p ∈ t,p
    have hpz : z.primeFactors = t := Nat.primeFactors_prod fun p hp' => hp _ ((mem_powerset.mp ht) hp')
    have hd'z : d'*z=d := (prod_sdiff (mem_powerset.mp ht)).trans hprod
    change (-1:ℂ)^t.card*(z:ℂ)⁻¹ * _ = F d' z
    dsimp only [F, dilationSum]
    rw [hpz]
    congr 1
    apply sum_congr rfl
    intro v _
    split <;> rename_i hv
    · change f ((q*d')*v)*g (G.arrival ((q*d')*v) d q) = f ((q*d')*v)*g ((q*d')*(v+G.h*z))
      rw [arrival,← hd'z]
      ring_nf
    · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data
