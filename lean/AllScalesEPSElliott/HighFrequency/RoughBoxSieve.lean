import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency

open Finset
open scoped BigOperators

private noncomputable def d0 {p : ℕ} (x : ZMod p) : ℝ := if x = 0 then 1 else 0

/-- Allow a residue when it is nonzero; all four rough forms use the same modulus. -/
noncomputable def roughResidue {p : ℕ} (x : ZMod p) : ℝ := 1 - d0 x

private theorem sum_zero_bit {p : ℕ} [NeZero p] : ∑ x : ZMod p, d0 x = 1 := by
  classical
  simp [d0]

private theorem sum_translate_bit {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ z : ZMod p, d0 (a-z) = 1 := by
  classical
  simp [d0, sub_eq_zero]

private theorem two_residues {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ z : ZMod p, roughResidue z * roughResidue (a-z) = (p:ℝ)-2+d0 a := by
  have e (z : ZMod p) : roughResidue z * roughResidue (a-z) =
      1 - d0 z - d0 (a-z) + (if z = 0 then d0 a else 0) := by
    by_cases hz : z = 0 <;> simp [roughResidue, d0, hz]
  simp_rw [e]
  simp [sum_sub_distrib, sum_add_distrib, sum_zero_bit, sum_translate_bit, ZMod.card]
  ring

/-- Exact local number of good residue vectors for `x,y,z,x+y-z`.
It includes the prime 2 and counts all intersections of the four hyperplanes. -/
theorem rough_four_form_local_mass {p : ℕ} [NeZero p] :
    (∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p,
      roughResidue x * roughResidue y * roughResidue z * roughResidue (x+y-z)) =
        (p:ℝ)^3 - 4*p^2 + 6*p - 3 := by
  have sumR : ∑ x : ZMod p, roughResidue x = (p:ℝ)-1 := by
    simp [roughResidue, sum_sub_distrib, sum_zero_bit, ZMod.card]
  have he (x : ZMod p) :
      ∑ y : ZMod p, roughResidue y * d0 (x+y) = roughResidue (-x) := by
    classical
    simp [d0, mul_ite, add_eq_zero_iff_neg_eq]
  have minus (x : ZMod p) : roughResidue (-x) = roughResidue x := by simp [roughResidue, d0]
  have idem (x : ZMod p) : roughResidue x * roughResidue x = roughResidue x := by
    by_cases h : x = 0 <;> simp [roughResidue, d0, h]
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p,
        (roughResidue x * roughResidue y) * ((p:ℝ)-2 + d0 (x+y)) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [← two_residues (x+y), mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = ((p:ℝ)-1)*((p:ℝ)-1)*((p:ℝ)-2) + ((p:ℝ)-1) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      simp_rw [mul_assoc (roughResidue _) (roughResidue _) (d0 _), ← mul_sum, he, minus,
        idem, sumR]
      rw [← sum_mul, sumR]
    _ = _ := by ring

/-- Even truncation of the inclusion-exclusion sum majorizes avoidance at each
point. Here `n` counts the bad primes at that point. -/
theorem bonferroni_even_at_point (n r : ℕ) :
    (if n = 0 then (1:ℤ) else 0) ≤
      ∑ j ∈ range (2*r+1), (-1:ℤ)^j * (n.choose j : ℕ) := by
  cases n with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ n =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_mul]

/-- Total monomial weight beyond the cutoff, controlled by a product moment.
Tilting by two avoids factorial estimates in the sieve remainder. -/
theorem euler_tail_bound {P : Type*} (s : Finset P) (v : P → ℝ)
    (hv : ∀ p ∈ s, 0 ≤ v p) (r : ℕ) :
    (∑ t ∈ s.powerset with r < t.card, ∏ p ∈ t, v p) ≤
      ((2:ℝ)^r)⁻¹ * ∏ p ∈ s, (1+2*v p) := by
  classical
  have hn (t : Finset P) (ht : t ∈ s.powerset) : 0 ≤ ∏ p ∈ t, v p :=
    Finset.prod_nonneg fun p hp => hv p ((mem_powerset.mp ht) hp)
  rw [prod_one_add]
  calc
    _ ≤ ∑ t ∈ s.powerset with r < t.card, ((2:ℝ)^r)⁻¹ * ∏ p ∈ t, (2*v p) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hsub, hcard⟩ := mem_filter.mp ht
      rw [prod_mul_distrib]
      simp only [prod_const]
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (hn t hsub)
      apply (le_inv_mul_iff₀ (by positivity)).mpr
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard.le
    _ ≤ ∑ t ∈ s.powerset, ((2:ℝ)^r)⁻¹ * ∏ p ∈ t, (2*v p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun t ht _ =>
        mul_nonneg (by positivity) (prod_nonneg fun p hp =>
          mul_nonneg (by norm_num) (hv p (mem_powerset.mp ht hp))))
    _ = _ := (mul_sum ..).symm

/-- CRT factors any coordinatewise periodic test on an arbitrary finite-dimensional
residue box, including the product of the four-form bad-event indicators. -/
theorem residue_box_crt {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V] (p : P → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)]
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (test : ∀ i, (V → ZMod (p i)) → ℝ) :
    (∑ x : V → ZMod (∏ i, p i), ∏ i, test i (fun j =>
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) _ (x j))) =
      ∏ i, ∑ y, test i y := by
  classical
  let e := (Equiv.piCongrRight (fun _ : V => (ZMod.prodEquivPi p hp).toEquiv)).trans
    (Equiv.piComm (fun (_ : V) i => ZMod (p i)))
  rw [Fintype.prod_sum]
  rw [← e.sum_comp (fun y => ∏ i, test i (y i))]
  apply sum_congr rfl
  intro x _
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  exact (ZMod.prodEquivPi_apply p hp (x j) i).symm

/-- A bounded test on one periodic coordinate differs from its full-period mean
only on the final incomplete period; `b` is an arbitrary initial residue. -/
theorem one_coord_discrepancy {r : ℕ} [NeZero r] (D : ℕ) (b : ZMod r)
    (f : ZMod r → ℝ) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) :
    |(∑ n ∈ range D, f (b+n)) - (D : ℝ)/r * ∑ x, f x| ≤ r := by
  have hpos : 0 < r := NeZero.pos _
  have hpr : 0 < (r : ℝ) := by exact_mod_cast hpos
  have hperiod : (∑ n ∈ range r, f (b+n)) = ∑ z, f z := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e := (ZMod.finEquiv r).toEquiv.trans (Equiv.addLeft b)
    have he (i : Fin r) : ZMod.finEquiv r i = (i.val : ZMod r) := by
      cases r with
      | zero => exact Fin.elim0 i
      | succ r => exact (Fin.cast_val_eq_self i).symm
    simpa [e, he] using e.sum_comp f
  have blocks (q : ℕ) : (∑ n ∈ range (q*r), f (b+n)) = q * ∑ z, f z := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        Nat.cast_succ, add_mul, one_mul, hperiod]
  have rn : D % r < r := Nat.mod_lt _ hpos
  have hD : D / r * r + D % r = D := Nat.div_add_mod' _ _
  have split : (∑ n ∈ range D, f (b+n)) = (D/r : ℕ) * (∑ z, f z) +
      ∑ n ∈ range (D%r), f (b+n) := by
    conv_lhs => rw [← hD, sum_range_add, blocks]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hcount : (∑ z, f z) ≤ (r : ℝ) := by
    simpa [ZMod.card] using (sum_le_sum (s := univ) (g := fun _ => (1:ℝ))
      (fun i _ => hf' i))
  have hrest : (∑ n ∈ range (D%r), f (b+n)) ≤ (D%r : ℕ) := by
    simpa using (sum_le_sum (s := range (D%r)) (g := fun _ => (1:ℝ))
      (fun i _ => hf' _))
  have hrs : 0 ≤ ∑ n ∈ range (D%r), f (b+n) := sum_nonneg fun _ _ => hf _
  have hnorm : 0 ≤ (∑ z, f z) / r := div_nonneg (sum_nonneg fun z _ => hf z) hpr.le
  have hnorm' := (div_le_one hpr).2 hcount
  have he : (D : ℝ)/r = ((D/r : ℕ) : ℝ) + ((D%r : ℕ) : ℝ)/r := by
    apply (div_eq_iff hpr.ne').2
    rw [add_mul, div_mul_cancel₀ _ hpr.ne']
    exact_mod_cast hD.symm
  rw [split, he]
  have hend : ((D % r : ℕ) : ℝ) ≤ (r:ℝ) := by exact_mod_cast rn.le
  have hpos' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (D%r)) hnorm
  have hupper := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (D%r)) hnorm'
  rw [show ((D / r : ℕ) : ℝ) * (∑ z, f z) + (∑ n ∈ range (D % r), f (b+n)) -
      (((D/r : ℕ) : ℝ) + ((D%r : ℕ) : ℝ)/r) * ∑ z, f z =
      (∑ n ∈ range (D % r), f (b+n)) - ((D%r : ℕ) : ℝ)*((∑ z, f z)/r) by ring]
  apply abs_le.mpr
  constructor <;> linarith only [hend, hrest, hrs, hupper, hpos']

/-- Tensoring the one-dimensional discrepancy costs at most one boundary error
per coordinate. The test may correlate the four linear forms arbitrarily. -/
theorem three_coord_discrepancy {r D : ℕ} [NeZero r] (hD : 0 < D)
    (b : ZMod r) (f : ZMod r → ZMod r → ZMod r → ℝ)
    (hf : ∀ x y z, f x y z ∈ Set.Icc 0 1) :
    |(𝔼 x ∈ range D, 𝔼 y ∈ range D, 𝔼 z ∈ range D, f (b+x) (b+y) (b+z)) -
      (𝔼 x, 𝔼 y, 𝔼 z, f x y z)| ≤ 3 * (r : ℝ) / D := by
  let μ (g : ZMod r → ℝ) := 𝔼 k ∈ range D, g (b+k)
  let ν (g : ZMod r → ℝ) := 𝔼 z, g z
  let ε := (r : ℝ) / D
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hne : (range D).Nonempty := nonempty_range_iff.mpr hD.ne'
  have unitν (g : ZMod r → ℝ) (h : ∀ z, g z ∈ Set.Icc 0 1) : ν g ∈ Set.Icc 0 1 :=
    ⟨expect_nonneg fun z _ => (h z).1, expect_le univ_nonempty fun z _ => (h z).2⟩
  have approx (g : ZMod r → ℝ) (h : ∀ z, g z ∈ Set.Icc 0 1) : |μ g - ν g| ≤ ε := by
    have hd := one_coord_discrepancy D b g (fun z => (h z).1) (fun z => (h z).2)
    simp only [μ, ν, expect_eq_sum_div_card, card_range, card_univ, ZMod.card, ε]
    rw [show (∑ k ∈ range D, g (b+k))/(D:ℝ) - (∑ z, g z)/r =
      ((∑ k ∈ range D, g (b+k)) - (D:ℝ)/r * ∑ z, g z)/D by field_simp]
    rwa [abs_div, abs_of_pos hDr, div_le_div_iff_of_pos_right hDr]
  have contraction (g h : ZMod r → ℝ) {e : ℝ} (hd : ∀ z, |g z - h z| ≤ e) :
      |μ g - μ h| ≤ e := by
    dsimp only [μ]
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le hne fun i _ => hd _)
  let a (x : ZMod r) := μ (fun y => μ (f x y))
  let c (x : ZMod r) := ν (fun y => ν (f x y))
  have hc (x : ZMod r) : |a x - c x| ≤ 2*ε := by
    have h1 := contraction (fun y => μ (f x y)) (fun y => ν (f x y))
      (fun y => approx _ (hf x y))
    have h2 := approx (fun y => ν (f x y)) (fun y => unitν _ (hf x y))
    exact (abs_sub_le ..).trans (by dsimp [a,c]; linarith only [h1,h2])
  change |μ a - ν c| ≤ _
  have h1 := contraction a c hc
  have h2 := approx c fun x => unitν _ fun y => unitν _ (hf x y)
  calc
    _ ≤ |μ a - μ c| + |μ c - ν c| := abs_sub_le _ _ _
    _ ≤ 2*ε+ε := add_le_add h1 h2
    _ = _ := by dsimp [ε]; ring

private theorem alternating_cut {P : Type*} (s : Finset P) (r : ℕ) :
    ∑ t ∈ s.powerset with t.card ≤ r, (-1 : ℤ)^t.card =
      ∑ j ∈ range (r+1), (-1 : ℤ)^j * (s.card.choose j : ℕ) := by
  classical
  let a := s.powerset.filter (fun t => t.card ≤ r)
  have hm (t : Finset P) (ht : t ∈ a) : t.card ∈ range (r+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp ht).2)
  change ∑ t ∈ a, _ = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j hj
  have hset : a.filter (fun t => t.card = j) = s.powersetCard j := by
    ext t
    simp only [a, mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.mp hj
    grind
  rw [hset]
  calc
    _ = ∑ _t ∈ s.powersetCard j, (-1:ℤ)^j := sum_congr rfl fun _ ht =>
      congrArg _ (mem_powersetCard.mp ht).2
    _ = _ := by simp [card_powersetCard, mul_comm]

/-- Bonferroni summed over a finite box of sample points, grouped by the chosen
subset of bad primes. No independence of the samples is used. -/
theorem finite_box_bonferroni {P X : Type*} [DecidableEq P] (primes : Finset P)
    (box : Finset X) (bad : X → Finset P) (hbad : ∀ x ∈ box, bad x ⊆ primes) (r : ℕ) :
    (∑ x ∈ box, if bad x = ∅ then (1:ℝ) else 0) ≤
      ∑ t ∈ primes.powerset with t.card ≤ 2*r,
        (-1:ℝ)^t.card * ((box.filter fun x => t ⊆ bad x).card : ℝ) := by
  classical
  let cut := primes.powerset.filter (fun t => t.card ≤ 2*r)
  have hpoint (x : X) (hx : x ∈ box) : (if bad x = ∅ then (1:ℝ) else 0) ≤
      ∑ t ∈ cut, if t ⊆ bad x then (-1:ℝ)^t.card else 0 := by
    have h0 := bonferroni_even_at_point (bad x).card r
    rw [← alternating_cut (bad x)] at h0
    simp only [card_eq_zero] at h0
    rw [← sum_filter]
    have hf : cut.filter (fun t => t ⊆ bad x) =
        (bad x).powerset.filter (fun t => t.card ≤ 2*r) := by
      ext t
      simp only [cut, mem_filter, mem_powerset]
      exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨ht.1.trans (hbad x hx),ht.2⟩,ht.1⟩⟩
    rw [hf]
    exact_mod_cast h0
  apply (sum_le_sum hpoint).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp [mul_comm]

/-- Transfer from finite box to independent Euler product with two explicit errors:
the CRT count discrepancy and the tilted tail of the product expansion. -/
theorem finite_box_euler_bound {P X : Type*} [DecidableEq P] (primes : Finset P)
    (box : Finset X) (bad : X → Finset P) (hbad : ∀ x ∈ box, bad x ⊆ primes)
    (ν : P → ℝ) (hν : ∀ p ∈ primes, 0 ≤ ν p) (r : ℕ) (ε : ℝ)
    (hcrt : ∀ t ⊆ primes, t.card ≤ 2*r →
      |((box.filter fun x => t ⊆ bad x).card : ℝ) - (box.card : ℝ)*∏ p ∈ t, ν p| ≤ ε) :
    (∑ x ∈ box, if bad x = ∅ then (1:ℝ) else 0) ≤
      (box.card : ℝ) * ((∏ p ∈ primes, (1 - ν p)) +
       ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ primes, (1 + 2*ν p)) +
      ((primes.powerset.filter (fun t => t.card ≤ 2*r)).card : ℝ)*ε := by
  classical
  let cut := primes.powerset.filter (fun t => t.card ≤ 2*r)
  let sign (t : Finset P) := (-1:ℝ)^t.card
  let dens (t : Finset P) := ∏ p ∈ t, ν p
  have hn (t : Finset P) (ht : t ∈ primes.powerset) : 0 ≤ dens t :=
    prod_nonneg fun p hp => hν p (mem_powerset.mp ht hp)
  have hmain : ∑ t ∈ cut, sign t * dens t ≤ (∏ p ∈ primes, (1-ν p)) +
       ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ primes, (1 + 2*ν p) := by
    have hprod : ∑ t ∈ primes.powerset, sign t * dens t = ∏ p ∈ primes, (1-ν p) := by
      simpa [sub_eq_add_neg, sign, dens, Finset.prod_neg] using (prod_one_add (f := fun p => -ν p) primes).symm
    rw [← hprod]
    have split := sum_filter_add_sum_filter_not primes.powerset (fun t => t.card ≤ 2*r)
      (fun t => sign t * dens t)
    simp only [not_le] at split
    have htail := euler_tail_bound primes ν hν (2*r)
    have htail' : -(∑ t ∈ primes.powerset with 2*r < t.card, sign t * dens t) ≤
        ∑ t ∈ primes.powerset with 2*r < t.card, dens t := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro t ht
      calc
        _ ≤ |sign t * dens t| := neg_le_abs _
        _ = _ := by simp [sign, abs_mul, abs_of_nonneg (hn t (mem_filter.mp ht).1)]
    change _ ≤ _ at htail
    change (∑ t ∈ cut, sign t * dens t) + _ = _ at split
    linarith only [htail', htail, split]
  apply (finite_box_bonferroni primes box bad hbad r).trans
  calc
    _ ≤ ∑ t ∈ cut, ((box.card : ℝ)*(sign t*dens t) + ε) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hts, htc⟩ := mem_filter.mp ht
      have he := hcrt t (mem_powerset.mp hts) htc
      have herr : sign t * (((box.filter fun x => t ⊆ bad x).card : ℝ) - box.card*dens t) ≤ ε := by
        apply (le_abs_self _).trans
        simpa [sign, abs_mul] using he
      dsimp only [sign, dens] at herr ⊢
      linarith only [herr]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)) le_rfl

end AllScalesEPSElliott.HighFrequency
