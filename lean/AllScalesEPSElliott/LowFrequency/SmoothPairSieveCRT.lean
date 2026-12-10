import AllScalesEPSElliott.LiteratureInputs
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset

noncomputable section

/-- One residue in an integer interval has absolute discrepancy at most one. -/
theorem sieve_interval_residue {d : ℕ} (hd : d ≠ 0) (a b : ℤ) (hab : a ≤ b) (r : ZMod d) :
    |(((Ioc a b).filter (fun n : ℤ => (n : ZMod d) = r)).card : ℝ) -
      ((b:ℝ)-a)/d| ≤ 1 := by
  let _ : NeZero d := ⟨hd⟩
  let v := (r.val : ℤ)
  have hcast : (v : ZMod d) = r := by simp [v]
  have hf : ((Ioc a b).filter (fun n : ℤ => (n : ZMod d) = r)) =
      ((Ioc a b).filter (fun n : ℤ => n ≡ v [ZMOD (d:ℤ)])) := by
    ext n
    simp only [Finset.mem_filter]
    rw [← ZMod.intCast_eq_intCast_iff, hcast]
  rw [hf]
  let x := ((a:ℚ)-v)/d
  let y := ((b:ℚ)-v)/d
  have hdq : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hxy : x ≤ y := by dsimp [x,y]; gcongr
  have hh := Int.Ioc_filter_modEq_card a b (show 0 < (d:ℤ) by exact_mod_cast Nat.pos_of_ne_zero hd) v
  change ((_:ℕ):ℤ) = max (⌊y⌋-⌊x⌋) 0 at hh
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hh
  have hq : |((({n ∈ Ioc a b | n ≡ v [ZMOD (d:ℤ)]}).card : ℕ):ℚ) -
      (((b:ℚ)-a)/d)| ≤ 1 := by
    have hc : (({n ∈ Ioc a b | n ≡ v [ZMOD (d:ℤ)]}.card : ℕ):ℚ) =
        (⌊y⌋:ℚ) - (⌊x⌋:ℚ) := by exact_mod_cast hh
    rw [hc, show ((b:ℚ)-a)/d = y-x by dsimp [x,y]; ring, abs_le]
    constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y,
      Int.lt_floor_add_one y]
  exact_mod_cast hq

private def badZ (p : ℕ) (b : Finset ℕ) : Finset (ZMod p) := b.image Nat.cast

private theorem badZ_card {p : ℕ} {b : Finset ℕ} (hb : ∀ a ∈ b, a < p) :
    (badZ p b).card = b.card := by
  apply Finset.card_image_of_injOn
  intro a ha x hx h
  have eq := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (hb a ha), ZMod.val_natCast_of_lt (hb x hx)] using eq

private theorem int_mem_badZ {p : ℕ} (hp : p ≠ 0) {b : Finset ℕ} (hb : ∀ a ∈ b, a < p) (n : ℤ) :
    (n : ZMod p) ∈ badZ p b ↔ (n % (p:ℤ)).toNat ∈ b := by
  let _ : NeZero p := ⟨hp⟩
  have hv : (n % (p:ℤ)).toNat = (n:ZMod p).val := by
    exact congrArg Int.toNat (ZMod.val_intCast (n:=p) n).symm
  rw [hv]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    simpa only [← he, ZMod.val_natCast_of_lt (hb a ha)] using ha
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,ZMod.natCast_zmod_val _⟩

private theorem squarefree_classes (bad : ℕ → Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hb : ∀ p ∈ d.primeFactors, ∀ a ∈ bad p, a < p) :
    ∃ R : Finset (ZMod d), R.card = ∏ p ∈ d.primeFactors, (bad p).card ∧
      ∀ n : ℤ, (n:ZMod d) ∈ R ↔ ∀ p ∈ d.primeFactors, (n % (p:ℤ)).toNat ∈ bad p := by
  have hprod : d = ∏ p : d.primeFactors, (p:ℕ) := by
    rw [Finset.univ_eq_attach]
    exact (Nat.prod_primeFactors_of_squarefree hd).symm.trans
      (Finset.prod_attach d.primeFactors (fun p : ℕ => p)).symm
  have hco : Pairwise (fun p q : d.primeFactors => (p:ℕ).Coprime (q:ℕ)) := by
    intro p q h
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)).mpr (fun he => h (Subtype.ext he))
  let e := (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun p : d.primeFactors => (p:ℕ)) hco)
  let T := Fintype.piFinset (fun p : d.primeFactors => badZ p (bad p))
  refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Fintype.card_piFinset]
    simp_rw [fun p : d.primeFactors => badZ_card (hb p p.2)]
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach d.primeFactors (fun p => (bad p).card)
  · intro n
    have eq : ((n:ZMod d) ∈ T.map e.symm.toEquiv.toEmbedding) ↔ e (n:ZMod d) ∈ T := by
      simp
    rw [eq,Fintype.mem_piFinset]
    simp only [map_intCast]
    constructor
    · intro h p hp
      exact (int_mem_badZ (Nat.prime_of_mem_primeFactors hp).ne_zero (hb p hp) n).mp (h ⟨p,hp⟩)
    · intro h p
      exact (int_mem_badZ (Nat.prime_of_mem_primeFactors p.2).ne_zero (hb p p.2) n).mpr (h p p.2)

/-- The simultaneous membership condition is exactly ν residue classes modulo d.
Each contributes at most one unit of endpoint discrepancy, including d = 1. -/
theorem smoothSieve_interval_remainder (bad : ℕ → Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hb : ∀ p ∈ d.primeFactors, ∀ a ∈ bad p, a < p) (a b : ℤ) (hab : a ≤ b) :
    let ν := ∏ p ∈ d.primeFactors, ((bad p).card : ℝ)
    |(((Ioc a b).filter (fun n => ∀ p ∈ d.primeFactors, (n % (p:ℤ)).toNat ∈ bad p)).card : ℝ)
      - ((b:ℝ)-a)*ν/d| ≤ ν := by
  obtain ⟨R,hR,hmem⟩ := squarefree_classes bad hd hb
  have hC := Finset.sum_card_fiberwise_eq_card_filter (Ioc a b) R (fun n : ℤ => (n:ZMod d))
  simp_rw [hmem] at hC
  have hc : ((R.card : ℕ):ℝ) = ∏ p ∈ d.primeFactors, ((bad p).card : ℝ) := by exact_mod_cast hR
  dsimp only
  rw [← hC, ← hc, Nat.cast_sum]
  have hs : ((b:ℝ)-a)*R.card/d = ∑ _r ∈ R, ((b:ℝ)-a)/d := by simp; ring
  rw [hs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := R) (fun r _ => sieve_interval_residue hd.ne_zero a b hab r)

/-- Interval specialization of the dimension-two fundamental lemma. -/
theorem smoothSieve_interval_bound (input : FundamentalSieveLemmaInput) :
    ∃ c > (0:ℝ), ∀ (z D : ℝ) (a b : ℤ), 2 ≤ z → z < D → a < b →
      ∀ bad : ℕ → Finset ℕ,
      (∀ p ∈ primesTo z, (bad p).card ≤ min 2 (p-1) ∧ ∀ r ∈ bad p, r < p) →
      let V := ∏ p ∈ primesTo z, (1 - (bad p).card / (p:ℝ))
      |(((Ioc a b).filter (fun n => ∀ p ∈ primesTo z, (n % (p:ℤ)).toNat ∉ bad p)).card : ℝ)
        - ((b:ℝ)-a)*V| ≤ c*(((b:ℝ)-a)*V*Real.exp (-(Real.log D / Real.log z)) + D*Real.log D) := by
  obtain ⟨c,hc,he⟩ := input.estimate
  refine ⟨c,hc,?_⟩
  intro z D a b hz hD hab bad hbad
  apply he z D _ (Ioc a b) bad hz hD (sub_pos.mpr (by exact_mod_cast hab)) hbad
  intro d hd hdz _
  exact smoothSieve_interval_remainder bad hd (fun p hp => (hbad p
    (Nat.mem_primesLE.mpr ⟨Nat.le_floor (hdz p hp),Nat.prime_of_mem_primeFactors hp⟩)).2) a b hab.le

end
end AllScalesEPSElliott
