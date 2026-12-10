import AllScalesEPSElliott.HighFrequency.RoughBoxSieve
import AllScalesEPSElliott.HighFrequency.RoughCenteringGrowingL
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Expect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency

open Finset
open scoped BigOperators

private theorem sum_three {R : Type*} [Fintype R] (F : (Fin 3 → R) → ℝ) :
    (∑ x, F x) = ∑ a : R, ∑ b : R, ∑ c : R, F ![a,b,c] := by
  classical
  let e : (R × R × R) ≃ (Fin 3 → R) :=
    { toFun := fun z => ![z.1,z.2.1,z.2.2]
      invFun := fun z => (z 0,z 1,z 2)
      left_inv := fun z => rfl
      right_inv := fun z => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Indicator that one of the four linear forms vanishes at this prime. -/
def fourBad {p : ℕ} (x : Fin 3 → ZMod p) : ℝ :=
  if x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 0 + x 1 - x 2 = 0 then 1 else 0

/-- The exceptional residue density. -/
noncomputable def fourDensity (p : ℕ) : ℝ := (4*(p:ℝ)^2-6*p+3)/(p:ℝ)^3

private theorem roughResidue_eq {p : ℕ} (x : ZMod p) :
    roughResidue x = if x = 0 then 0 else 1 := by
  change 1 - (if x=0 then (1:ℝ) else 0) = _
  split <;> simp_all

theorem sum_fourBad {p : ℕ} [NeZero p] :
    (∑ x : Fin 3 → ZMod p, fourBad x) = (p:ℝ)^3 * fourDensity p := by
  have e (x y z : ZMod p) : fourBad ![x,y,z] = 1 -
      roughResidue x * roughResidue y * roughResidue z * roughResidue (x+y-z) := by
    simp only [fourBad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      roughResidue_eq]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0 <;>
      by_cases hs : x+y-z=0 <;> simp_all
  rw [sum_three]
  simp_rw [e, sum_sub_distrib]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, rough_four_form_local_mass]
  unfold fourDensity
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

/-- Simultaneous bad-prime events have exactly multiplicative density on a full
CRT period for the three box coordinates. -/
theorem fourBad_crt_mass {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    (∑ x : Fin 3 → ZMod (∏ i, p i), ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))) =
      (((∏ i, p i : ℕ) : ℝ)^3) * ∏ i, fourDensity (p i) := by
  rw [residue_box_crt p hc]
  simp only [sum_fourBad, prod_mul_distrib, ← prod_pow, Nat.cast_prod]

/-- Joint bad-prime count on the translated integer cube `[b,b+D)³`. The
discrepancy is uniform in the selected local moduli and in the translation. -/
theorem fourBad_box_intersection {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (b D : ℕ) (hD : 0 < D) :
    |(∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D, ∏ i,
        fourBad (fun j => ((![b+x,b+y,b+z] j : ℕ) : ZMod (p i)))) -
      (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3 * (D:ℝ)^2 * ((∏ i, p i : ℕ):ℝ) := by
  classical
  let R := ∏ i, p i
  let test (x : Fin 3 → ZMod R) := ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))
  have hit (x) : test x ∈ Set.Icc 0 1 := by
    constructor
    · apply prod_nonneg
      intro i _
      dsimp [fourBad]; split <;> norm_num
    · apply prod_le_one₀ <;> intro i _ <;> dsimp [fourBad] <;> split <;> norm_num
  have hperiod := fourBad_crt_mass p hc
  change (∑ x : Fin 3 → ZMod R, test x) = (R:ℝ)^3 * _ at hperiod
  rw [sum_three] at hperiod
  have h := three_coord_discrepancy (r := R) hD (b : ZMod R) (fun x y z => test ![x,y,z])
    (fun x y z => hit _)
  have hRp : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  simp only [expect_eq_sum_div_card, card_range, card_univ, ZMod.card, div_eq_mul_inv, ← sum_mul] at h
  let U := ∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D,
    test ![(b:ZMod R)+x,(b:ZMod R)+y,(b:ZMod R)+z]
  have he : |U/(D:ℝ)^3 - ∏ i, fourDensity (p i)| ≤ 3 * (R:ℝ) / D := by
    rw [hperiod] at h
    change |U*(D:ℝ)⁻¹*(D:ℝ)⁻¹*(D:ℝ)⁻¹ - (R:ℝ)^3*(∏ i, fourDensity (p i))*(R:ℝ)⁻¹*(R:ℝ)⁻¹*(R:ℝ)⁻¹| ≤ _ at h
    convert h using 1 <;> congr 1; field_simp
  have hs : |U - (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3*(D:ℝ)^2*R := by
    have h' := mul_le_mul_of_nonneg_left he (pow_nonneg hDp.le 3)
    rwa [← abs_of_nonneg (pow_nonneg hDp.le 3), ← abs_mul, abs_of_nonneg (pow_nonneg hDp.le 3),
      mul_sub, show (D:ℝ)^3*(U/(D:ℝ)^3) = U by field_simp,
      show (D:ℝ)^3*(3*R/D) = 3*(D:ℝ)^2*R by field_simp] at h'
  convert hs using 1
  congr 2
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  have castAt (a : ℕ) : ((b+a : ℕ) : ZMod (p i)) =
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) _ ((b:ZMod R)+a) := by
    rw [Nat.cast_add, map_add, map_natCast, map_natCast]
  fin_cases j <;> first | exact castAt x | exact castAt y | exact castAt z

def cube (D : ℕ) : Finset (ℕ × ℕ × ℕ) := range D ×ˢ (range D ×ˢ range D)

noncomputable def cubeBadPrimes (P : Finset ℕ) (b : ℕ) (x : ℕ × ℕ × ℕ) : Finset ℕ :=
  P.filter fun p => fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod p)) = 1

private theorem fourDensity_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ fourDensity p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  apply div_nonneg _ (by positivity)
  nlinarith only [h, sq_nonneg ((p:ℝ)-1)]

/-- Finite four-form sieve with no analytic hypotheses. The prime cap controls the
product of any subset occurring in the truncated CRT error. -/
theorem rough_cube_sieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (b D r : ℕ) (hD : 0 < D)
    (y : ℝ) (hy : 1 ≤ y) (hcap : ∀ p ∈ P, (p:ℝ) ≤ y) :
    (∑ x ∈ cube D, if cubeBadPrimes P b x = ∅ then (1:ℝ) else 0) ≤
      (D:ℝ)^3*((∏ p ∈ P, (1-fourDensity p)) +
        ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ P, (1+2*fourDensity p)) +
      ((P.powerset.filter (fun t => t.card ≤ 2*r)).card : ℝ) * (3*(D:ℝ)^2*y^(2*r)) := by
  classical
  have cardC : ((cube D).card : ℝ) = (D:ℝ)^3 := by simp [cube]; ring
  have sub (x) (_ : x ∈ cube D) : cubeBadPrimes P b x ⊆ P := filter_subset .. 
  rw [← cardC]
  apply finite_box_euler_bound P (cube D) (cubeBadPrimes P b) sub fourDensity
    (fun p hh => fourDensity_nonneg (hp p hh)) r
  intro t ht hc
  let p (i : ↥t) := i.val
  have hi (i : ↥t) : (p i).Prime := hp _ (ht i.property)
  have inst (i : ↥t) : NeZero (p i) := ⟨(hi i).ne_zero⟩
  have hp0 : NeZero (∏ i, p i) := ⟨prod_ne_zero_iff.mpr (fun i _ => (hi i).ne_zero)⟩
  have cop : Pairwise (fun i j => (p i).Coprime (p j)) :=
    fun i j hij => (Nat.coprime_primes (hi i) (hi j)).mpr (fun h => hij (Subtype.ext h))
  have hbox := fourBad_box_intersection p cop b D hD
  let bad (x : ℕ × ℕ × ℕ) (i : ↥t) :=
    fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod (p i)))
  have hprod (x) : (if t ⊆ cubeBadPrimes P b x then (1:ℝ) else 0) = ∏ i, bad x i := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      exact (mem_filter.mp (h i.property)).2
    next h =>
      obtain ⟨a, ha, hb⟩ := not_subset.mp h
      have hne : bad x ⟨a,ha⟩ ≠ 1 := fun h1 => hb (mem_filter.mpr ⟨ht ha,h1⟩)
      apply Eq.symm
      apply prod_eq_zero (mem_univ (⟨a,ha⟩ : ↥t))
      have dich {q : ℕ} (v : Fin 3 → ZMod q) : fourBad v = 0 ∨ fourBad v = 1 := by
        unfold fourBad
        split <;> simp
      exact (dich _).resolve_right hne
  have hcount : (((cube D).filter (fun x => t ⊆ cubeBadPrimes P b x)).card : ℝ) =
      ∑ x ∈ cube D, ∏ i, bad x i := by simp_rw [← hprod]; simp
  rw [hcount, cardC, cube, sum_product]
  simp_rw [sum_product]
  have he (F : ℕ → ℝ) : ∏ i : ↥t, F (p i) = ∏ i ∈ t, F i := prod_attach _ _
  have hpN : ((∏ i, p i : ℕ) : ℝ) ≤ y^(2*r) := by
    rw [Nat.cast_prod, he (fun n => (n:ℝ))]
    calc
      _ ≤ ∏ _i ∈ t, y := prod_le_prod₀ (fun i _ => Nat.cast_nonneg i)
        (fun i hi => hcap i (ht hi))
      _ ≤ _ := by simpa using (pow_le_pow_right₀ hy hc)
  rw [← he fourDensity]
  exact hbox.trans (mul_le_mul_of_nonneg_left hpN (by positivity))

/-- A rough additive quadruple injects into the three-dimensional sifted box
by deleting its fourth coordinate. The relation determines that coordinate exactly. -/
theorem rough_energy_le_box (s P : Finset ℕ) (D : ℕ) (hs : s ⊆ Ico D (2*D))
    (hr : ∀ z ∈ s, ∀ p ∈ P, ¬p ∣ z) :
    (shiftEnergy s : ℝ) ≤ ∑ x ∈ cube D, if cubeBadPrimes P D x = ∅ then (1:ℝ) else 0 := by
  classical
  let t := s ×ˢ s
  let quad := (t ×ˢ t).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)
  let good := (cube D).filter (fun x => cubeBadPrimes P D x = ∅)
  have hN : quad.card = shiftEnergy s := by
    simp only [quad, t, shiftEnergy, card_eq_sum_ones, sum_filter, sum_product]
  rw [← hN, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  suffices quad.card ≤ good.card by exact_mod_cast this
  apply card_le_card_of_injOn (fun q => (q.1.1-D,q.1.2-D,q.2.1-D))
  · intro q hq
    obtain ⟨hmem, hsum⟩ := mem_filter.mp hq
    obtain ⟨hab,hcd⟩ := mem_product.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have ha' := mem_Ico.mp (hs ha)
    have hb' := mem_Ico.mp (hs hb)
    have hc' := mem_Ico.mp (hs hc)
    apply mem_filter.mpr
    refine ⟨by simp [cube]; omega, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hm
    obtain ⟨hp,hbad⟩ := mem_filter.mp hm
    have hn (z : ℕ) (hz : z ∈ s) : (z : ZMod p) ≠ 0 :=
      fun h => hr z hz p hp ((ZMod.natCast_eq_zero_iff ..).mp h)
    have rel : (q.1.1 : ZMod p)+q.1.2-q.2.1 = q.2.2 := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm (q.2.2 : ZMod p), ← Nat.cast_add, ← Nat.cast_add, hsum]
    simp [fourBad, Nat.add_sub_of_le ha'.1, Nat.add_sub_of_le hb'.1, Nat.add_sub_of_le hc'.1,
      hn _ ha, hn _ hb, hn _ hc, rel, hn _ hd] at hbad
  · rintro ⟨⟨a,b⟩,c,d⟩ hq ⟨⟨a',b'⟩,c',d'⟩ hq' h
    simp only [quad, t, mem_coe, mem_filter, mem_product] at hq hq'
    have hA := (mem_Ico.mp (hs hq.1.1.1)).1
    have hB := (mem_Ico.mp (hs hq.1.1.2)).1
    have hC := (mem_Ico.mp (hs hq.1.2.1)).1
    have hA' := (mem_Ico.mp (hs hq'.1.1.1)).1
    have hB' := (mem_Ico.mp (hs hq'.1.1.2)).1
    have hC' := (mem_Ico.mp (hs hq'.1.2.1)).1
    simp only [Prod.mk.injEq] at h ⊢
    omega

/-- Cardinality of the even sieve truncation. This retains polynomial dependence
on the number of available primes for each fixed truncation depth. -/
theorem sieve_truncation_card {P : Type*} (s : Finset P) (m : ℕ) :
    (s.powerset.filter (fun u => u.card ≤ m)).card ≤ (m+1)*(s.card+1)^m := by
  classical
  let a := s.powerset.filter (fun u => u.card ≤ m)
  have hmap (u : Finset P) (hu : u ∈ a) : u.card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hu).2)
  change a.card ≤ _
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _j ∈ range (m+1), (s.card+1)^m := by
      apply sum_le_sum
      intro j hj
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hsub : a.filter (fun t => t.card = j) ⊆ s.powersetCard j :=
        fun _ ht => mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1,
          (mem_filter.mp ht).2⟩
      apply (card_le_card hsub).trans
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hj))))
    _ = _ := by simp

end AllScalesEPSElliott.HighFrequency
