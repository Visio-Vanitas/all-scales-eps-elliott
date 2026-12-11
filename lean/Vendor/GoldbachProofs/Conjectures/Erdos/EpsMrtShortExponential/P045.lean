import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.EpsMrtShortExponential.P001
import Conjectures.Erdos.EpsMrtShortExponential.P015
import Conjectures.Erdos.EpsMrtShortExponential.P019
import Conjectures.Erdos.EpsMrtShortExponential.P031
import Conjectures.Erdos.EpsMrtShortExponential.P033
import Conjectures.Erdos.EpsMrtShortExponential.P038
import Conjectures.Erdos.EpsMrtShortExponential.P041
import Conjectures.Erdos.EpsMrtShortExponential.P043
import Conjectures.Erdos.EpsMrtShortExponential.P044

section U45_0
namespace OAI

namespace TwoPointCorrelations

open Complex Finset
open scoped BigOperators Classical

lemma mrt_disk_zero_multiplicity (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros f) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite

variable {q : ℕ} [NeZero q]

lemma mrt_moving_real_zero_mem (χ : DirichletCharacter ℂ q)
    {r t β : ℝ} (hr : 0 < r) (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    mrtMovingRealPoint r β ∈ mrtDiskZeros (mrtMovingLFunction χ r t) := by
  refine ⟨?_, ?_⟩
  · have hn := mrt_moving_real_point_norm hr hβ (show β ≤ 1 + r by linarith)
    simpa using hn.trans (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
  · change DirichletCharacter.LFunction χ
      (mrtMovingPoint r t (mrtMovingRealPoint r β)) / _ = 0
    rw [mrt_moving_real_point hr, hz, zero_div]

lemma mrt_moving_selected_zero_sum (χ : DirichletCharacter ℂ q)
    {r t σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 * r) / (σ - β) ≤
      ∑ ρ ∈ (mrtDiskZeros_finite (mrtMovingLFunction χ r t)
        (mrt_moving_LFunction_analytic χ hr ht) (mrt_moving_LFunction_zero χ hr t)).toFinset,
        (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
          (mrtMovingRealPoint r σ - ρ)).re := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  let w := mrtMovingRealPoint r β
  have hw : w ∈ mrtDiskZeros f := mrt_moving_real_zero_mem χ hr hβ hβ1 hz
  have hm := mrt_disk_zero_multiplicity f hf h0 hw
  have hd : 0 < σ - β := by linarith
  have h3 : 0 < 3 * r := by positivity
  have hdiff : mrtMovingRealPoint r σ - w = (((σ - β) / (3 * r) : ℝ) : ℂ) := by
    dsimp [w, mrtMovingRealPoint]
    push_cast
    ring
  have hterm : (3 * r) / (σ - β) ≤
      (((analyticOrderAt f w).toNat : ℂ) / (mrtMovingRealPoint r σ - w)).re := by
    rw [hdiff]
    change (3 * r) / (σ - β) ≤
      ((((analyticOrderAt f w).toNat : ℝ) : ℂ) / (((σ - β) / (3 * r) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((σ - β) / (3 * r)) := by field_simp [hr.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) (div_pos hd h3).le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
    ((mrtDiskZeros_finite f hf h0).mem_toFinset.mpr hw))

theorem mrt_moving_neg_logderiv_of_zero (χ : DirichletCharacter ℂ q)
    {r t B σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hzn := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hzn hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs := mrt_moving_selected_zero_sum χ hr ht hσ hβ hβ1 hz
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hzn.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  have h3 : 0 < 3 * r := by positivity
  have hdist : σ - β ≠ 0 := ne_of_gt (by linarith)
  have heq : mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) =
      (mrtCharacterLogDerivativeConstant * B - (3 * r) / (σ - β)) / (3 * r) := by
    field_simp [hr.ne', hdist]
  rw [heq]
  apply (le_div_iff₀ h3).mpr
  nlinarith only [hlow, hs]

end TwoPointCorrelations

end OAI
end U45_0

section U45_1
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem mrt_character_nonprincipal_global_zero_free : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨cH, hcH, T, hT, hhigh⟩ := mrt_character_nonprincipal_high_zero_free
  obtain ⟨cL, hcL, hlow⟩ := mrt_quadratic_bounded_height_zero_free T
  obtain ⟨cN, hcN, hnonreal⟩ := mrt_character_nonreal_zero_free
  let c := min cH (min cL cN)
  have hc : 0 < c := lt_min hcH (lt_min hcL hcN)
  refine ⟨c, hc, ?_⟩
  intro q _ χ hχ t beta hbeta
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hH := mrt_character_height_pos q t
  have hden : mrtCharacterHeight q t ≤ (q : ℝ) ^ 2 * mrtCharacterHeight q t := by
    nlinarith
  by_cases ht : T ≤ |t|
  · apply hhigh q χ hχ t beta ht
    have hd : c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ cH / mrtCharacterHeight q t :=
      (div_le_div_of_nonneg_right (min_le_left cH (min cL cN)) (by positivity)).trans
        (div_le_div_of_nonneg_left hcH.le hH hden)
    linarith
  by_cases hs : χ ^ 2 = 1
  · apply hlow q χ hχ hs t beta (le_of_not_ge ht)
    have hd := div_le_div_of_nonneg_right
      ((min_le_right cH (min cL cN)).trans (min_le_left cL cN))
      (by positivity : 0 ≤ (q : ℝ) ^ 2 * mrtCharacterHeight q t)
    linarith
  · apply hnonreal q χ hs t beta
    have hd : c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ cN / mrtCharacterHeight q t :=
      (div_le_div_of_nonneg_right
        ((min_le_right cH (min cL cN)).trans (min_le_right cL cN))
        (by positivity)).trans (div_le_div_of_nonneg_left hcN.le hH hden)
    linarith

end TwoPointCorrelations

end OAI
end U45_1

section U45_2
namespace OAI

namespace J970
open scoped Erdos970

section

namespace ErdosPrimeInputs.AffinePrimeSieve

open Finset
open NumberTheoryLean IntervalBoundingSieve SubsetPrimeSieve PrimeProductOmissions

noncomputable def value (a : ℤ) (q i : ℕ) : ℤ := a + (q:ℤ)*i
noncomputable def survivors (N : ℕ) (a : ℤ) (q : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun i => ∀ p ∈ P, ¬Int.ModEq (p:ℤ) (value a q i) 0)
noncomputable def primeIndices (N : ℕ) (a : ℤ) (q : ℕ) : Finset ℕ :=
  (range N).filter (fun i => (value a q i).natAbs.Prime ∧ 0 ≤ value a q i)
noncomputable def smallPrimeIndices (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) : Finset ℕ :=
  (primeIndices N a q).filter (fun i => ((value a q i).natAbs : ℝ) ≤ u)

theorem exists_coordinate_residues (N : ℕ) (a : ℤ) (q : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, q.Coprime p) :
    ∃ r : ℕ → ℕ, survivors N a q P = residueAvoidingOffsets N (∏ p ∈ P, p) r := by
  classical
  have hc : ∀ p : ℕ, ∃ r : ℕ, p ∈ P → ∀ i : ℕ,
      Int.ModEq (p:ℤ) (value a q i) 0 ↔ Nat.ModEq p i r := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨r,hr⟩ := ProgressionSmallSieve.exists_integer_affine_residue a q 0 (hP p hp) (hcop p hp)
      exact ⟨r,fun _ i => hr i⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose r hr using hc
  refine ⟨r,?_⟩
  ext i
  simp only [survivors,residueAvoidingOffsets,mem_filter,Nat.primeFactors_prod hP]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro p hp
  exact not_congr (hr p hp i)

theorem affine_sieve_error (N : ℕ) (a : ℤ) (q : ℕ) (u s J : ℝ) (P : Finset ℕ)
    (hu : 2 ≤ u) (hs : 480024 ≤ s) (hJ : 0 ≤ J) (hNJ : |(N:ℝ)-J| ≤ 1)
    (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u)
    (hcop : ∀ p ∈ P, q.Coprime p) :
    |((survivors N a q P).card : ℝ) - J*euler P| ≤
      J*euler P*Real.exp (-s/96) + 2*u^s := by
  obtain ⟨r,hr⟩ := exists_coordinate_residues N a q P hP hcop
  rw [hr]
  exact finite_subset_sieve_bound N u s J P r hu hs hJ hNJ hP hsize

lemma natAbs_cast_of_nonneg {x : ℤ} (hx : 0 ≤ x) : (x.natAbs : ℤ) = x := by
  simpa only [abs_of_nonneg hx] using Int.natCast_natAbs x

theorem prime_above_survives (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u)
    {i : ℕ} (hi : i ∈ primeIndices N a q) (hbig : u < ((value a q i).natAbs : ℝ)) :
    i ∈ survivors N a q P := by
  obtain ⟨hiN,hprime,hpos⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hiN,?_⟩
  intro p hp hmod
  have hd : (p:ℤ) ∣ value a q i := Int.modEq_zero_iff_dvd.mp hmod
  rw [← natAbs_cast_of_nonneg hpos] at hd
  have hdN : p ∣ (value a q i).natAbs := Int.natCast_dvd_natCast.mp hd
  have heq : p = (value a q i).natAbs := ((hprime.dvd_iff_eq (hP p hp).ne_one).mp hdN).symm
  have hle := hsize p hp
  rw [heq] at hle
  exact (not_lt_of_ge hle) hbig

theorem value_injective (a : ℤ) {q : ℕ} (hq : 0 < q) : Function.Injective (value a q) := by
  intro m n h
  have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have he : (m:ℤ)=(n:ℤ) := mul_left_cancel₀ hq0 (add_left_cancel h)
  exact_mod_cast he

theorem small_prime_count_le (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (hq : 0 < q) (hu : 0 ≤ u) :
    ((smallPrimeIndices N a q u).card : ℝ) ≤ u := by
  classical
  let S := smallPrimeIndices N a q u
  let f := fun i : ℕ => (value a q i).natAbs
  have hinj : Set.InjOn f S := by
    intro m hm n hn hmn
    have hmpos := ((mem_filter.mp (mem_filter.mp hm).1).2).2
    have hnpos := ((mem_filter.mp (mem_filter.mp hn).1).2).2
    apply value_injective a hq
    rw [← natAbs_cast_of_nonneg hmpos,← natAbs_cast_of_nonneg hnpos]
    exact congrArg (fun v : ℕ => (v:ℤ)) hmn
  have hsub : S.image f ⊆ Icc 1 ⌊u⌋₊ := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hip,hsmall⟩ := mem_filter.mp hi
    have hprime := (mem_filter.mp hip).2.1
    exact mem_Icc.mpr ⟨hprime.pos,(Nat.le_floor_iff hu).mpr hsmall⟩
  have hc : S.card ≤ ⌊u⌋₊ := by
    calc
      _ = (S.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ (Icc 1 ⌊u⌋₊).card := card_le_card hsub
      _ = ⌊u⌋₊ := by simp
  exact (show (S.card:ℝ) ≤ (⌊u⌋₊:ℝ) by exact_mod_cast hc).trans (Nat.floor_le hu)

theorem prime_count_le_sifted_add (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (P : Finset ℕ)
    (hq : 0 < q) (hu : 0 ≤ u) (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u) :
    ((primeIndices N a q).card : ℝ) ≤ ((survivors N a q P).card : ℝ) + u := by
  classical
  have hsub : primeIndices N a q ⊆ survivors N a q P ∪ smallPrimeIndices N a q u := by
    intro i hi
    by_cases hsmall : ((value a q i).natAbs : ℝ) ≤ u
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hsmall⟩))
    · exact mem_union.mpr (Or.inl (prime_above_survives N a q u P hP hsize hi (lt_of_not_ge hsmall)))
  have hc : (primeIndices N a q).card ≤ (survivors N a q P).card + (smallPrimeIndices N a q u).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ ((survivors N a q P).card:ℝ) + ((smallPrimeIndices N a q u).card:ℝ) := by exact_mod_cast hc
    _ ≤ _ := add_le_add le_rfl (small_prime_count_le N a q u hq hu)

end ErdosPrimeInputs.AffinePrimeSieve

end

section

namespace ErdosPrimeInputs.SieveScale

open Filter
open scoped Topology

noncomputable def level : ℝ := 480024
noncomputable def exponent : ℝ := 1 / (2*level)
noncomputable def cutoff (J : ℝ) : ℝ := J ^ exponent

lemma exponent_pos : 0 < exponent := by norm_num [exponent,level]
lemma exponent_le_half : exponent ≤ 1/2 := by norm_num [exponent,level]

lemma cutoff_tendsto : Tendsto cutoff atTop atTop := tendsto_rpow_atTop exponent_pos

lemma cutoff_eventually_ge (u₀ : ℝ) : ∃ J₀ : ℝ, 1 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → u₀ ≤ cutoff J := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (cutoff_tendsto.eventually (eventually_ge_atTop u₀))
  refine ⟨max 2 b,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro J hJ
  exact hb J ((le_max_right _ _).trans hJ)

lemma cutoff_power {J : ℝ} (hJ : 0 ≤ J) : cutoff J ^ level = Real.sqrt J := by
  rw [cutoff,← Real.rpow_mul hJ]
  have h : exponent * level = 1/2 := by norm_num [exponent,level]
  rw [h,Real.sqrt_eq_rpow]

lemma log_cutoff {J : ℝ} (hJ : 0 < J) : Real.log (cutoff J) = exponent * Real.log J :=
  Real.log_rpow hJ exponent

lemma cutoff_le_sqrt {J : ℝ} (hJ : 1 ≤ J) : cutoff J ≤ Real.sqrt J := by
  rw [cutoff,Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hJ exponent_le_half

lemma sqrt_le_log_scale {J : ℝ} (hJ : 1 < J) : Real.sqrt J ≤ 2*J/Real.log J := by
  have hJ0 : 0 < J := by linarith
  have hl0 := Real.log_pos hJ
  have hs0 := Real.sqrt_pos.mpr hJ0
  have hs2 := Real.sq_sqrt hJ0.le
  have hlog : Real.log J ≤ 2 * Real.sqrt J := by
    have h := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hJ0.le] at h
    linarith
  apply (le_div_iff₀ hl0).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlog hs0.le]

end ErdosPrimeInputs.SieveScale

end

end J970

end OAI
end U45_2

section U45_3
namespace OAI

namespace TwoPointCorrelations

open Filter

lemma modFive_half_cutoff_nonnat (N : ℕ) :
    ∀ n : ℕ, (N : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro n he
  have hh : (2 : ℝ) * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
  have hn : 2 * N + 1 = 2 * n := by exact_mod_cast hh
  omega

lemma modFive_half_cutoff_floor (N : ℕ) :
    ⌊(N : ℝ) + 1 / 2⌋₊ = N := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith

lemma modFive_half_cutoff_geometry {x : ℝ} (hx : 4 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 ∧
    (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x ∧
    Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) := by
  have hxp : 0 < x := by linarith
  have hfloor := Nat.floor_le hxp.le
  have hfloorlt := Nat.lt_floor_add_one x
  have htlow : x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 := by linarith
  have hthi : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x := by linarith
  refine ⟨htlow, hthi, ?_⟩
  have htp : 0 < (⌊x⌋₊ : ℝ) + 1 / 2 := by positivity
  have hlogx : 2 * Real.log 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hlogt : Real.log x - Real.log 2 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < x / 2) htlow
    rwa [Real.log_div hxp.ne' (by norm_num)] at hh
  have hlogtnonneg : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) :=
    Real.log_nonneg (by linarith)
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hlogtnonneg, div_pow, Real.sq_sqrt (Real.log_nonneg (by linarith))]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  norm_num
  linarith

theorem modFive_nonprincipal_psi_decay : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      ‖modFiveTwistedPsi χ x‖ ≤ 2 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := modFive_unsmoothed_decay_nonnat
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (2 * X))] with x hx χ hχ
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨htlow, hthi, hroot⟩ := modFive_half_cutoff_geometry hx4
  let t := (⌊x⌋₊ : ℝ) + 1 / 2
  have htX : X ≤ t := by
    have hlarge : 2 * X ≤ x := (le_max_right _ _).trans hx
    dsimp [t]
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : modFiveTwistedPsi χ t = modFiveTwistedPsi χ x := by
    simp only [modFiveTwistedPsi, t, modFive_half_cutoff_floor]
  have hm := hX t htX χ hχ (modFive_half_cutoff_nonnat ⌊x⌋₊)
  rw [hsum] at hm
  have he : Real.exp (-c * Real.sqrt (Real.log t)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le)
    dsimp [t] at *
    nlinarith
  exact hm.trans (mul_le_mul hthi he (Real.exp_pos _).le (by linarith))

end TwoPointCorrelations

end OAI
end U45_3

section U45_4
namespace OAI

namespace TwoPointCorrelations

theorem halasz_quantitative_mean_value : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
    ∀ N : ℕ, 1≤N →
    (halaszVinogradovCount ((10*k+1)*k) k N:ℝ) ≤
      (R₀+k+32:ℝ)^(256*k^4)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := halasz_classical_selected_moment
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk N hN).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast halasz_selected_constant_growth (R₀ := R₀) hk

end TwoPointCorrelations

end OAI
end U45_4

section U45_5
namespace OAI

namespace TwoPointCorrelations

open Complex HurwitzZeta Filter
open scoped Topology

lemma halasz_hurwitz_first_term_differentiable (a : ℝ) :
    Differentiable ℂ (mrtHurwitzFirstTerm a) := by
  intro s
  change DifferentiableAt ℂ (fun z => if a=0 then 0 else (a:ℂ)^(-z)) s
  by_cases ha : a=0
  · simp only [ite_eq_left ha]
    exact differentiableAt_const (c := (0:ℂ))
  · simp only [ite_eq_right ha]
    exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha))

lemma halasz_hurwitz_difference_series_convergent {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    (∑' n,halaszHurwitzDifference a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-mrtHurwitzFirstTerm a s := by
  let f : ℕ → ℂ := fun n => 1/((n:ℝ)+a:ℂ)^s
  have hf := hasSum_hurwitzZeta_of_one_lt_re ha hs
  have hf' : Summable f := hf.summable
  have hshift : Summable (fun n => f (n+1)) := hf'.comp_injective Nat.succ_injective
  have hzero : f 0=mrtHurwitzFirstTerm a s := by
    by_cases ha0 : a=0
    · simp [f,mrtHurwitzFirstTerm,ha0,zero_cpow (ne_zero_of_one_lt_re hs)]
    · simp [f,mrtHurwitzFirstTerm,ha0,cpow_neg]
  have htail : (∑' n,f (n+1))=hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s := by
    have hEq := hf'.tsum_eq_zero_add
    have ht := hf.tsum_eq
    change (∑' n,f n)=_ at ht
    rw [ht,hzero] at hEq
    linear_combination -hEq
  have hg : Summable (fun n : ℕ => 1/((n+1:ℕ):ℂ)^s) :=
    (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  have hzt : (∑' n : ℕ,1/((n+1:ℕ):ℂ)^s)=riemannZeta s := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  calc
    _ = (∑' n,f (n+1))-(∑' n : ℕ,1/((n+1:ℕ):ℂ)^s) := by
      rw [← Summable.tsum_sub hshift hg]
      apply tsum_congr
      intro n
      simp only [halaszHurwitzDifference,f,one_div,cpow_neg]
    _ = _ := by rw [htail,hzt]; ring

theorem halasz_hurwitz_difference_series {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    (∑' n,halaszHurwitzDifference a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-mrtHurwitzFirstTerm a s := by
  let U : Set ℂ := {z | 0<z.re}
  let F : ℂ → ℂ := fun z =>
    hurwitzZeta (a:UnitAddCircle) z-riemannZeta z-mrtHurwitzFirstTerm a z
  let G : ℂ → ℂ := fun z => ∑' n,halaszHurwitzDifference a n z
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have hd : Differentiable ℂ F := by
    intro z
    dsimp only [F]
    rw [← hurwitzZeta_zero]
    exact ((differentiable_hurwitzZeta_sub_hurwitzZeta (a:UnitAddCircle) 0) z).sub
      (halasz_hurwitz_first_term_differentiable a z)
  have hF : AnalyticOnNhd ℂ F U := hd.differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (halasz_hurwitz_difference_tsum_differentiableAt ha hz).differentiableWithinAt
  have heq : F=ᶠ[𝓝 (2:ℂ)] G := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (1:ℝ)<(2:ℂ).re by norm_num)] with z hz
    exact (halasz_hurwitz_difference_series_convergent ha hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re; norm_num) heq hs).symm

end TwoPointCorrelations

end OAI
end U45_5

section U45_6
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

noncomputable def mrtVKWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + Real.log (mrtVKLog t)

lemma mrt_moving_growth_budget {x H C : ℝ} (hx : 1 ≤ x) (hH : 1 ≤ H) (hC : 0 < C) :
    x * (x ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ) ≤
      Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHC : 1 ≤ H ^ C := Real.one_le_rpow hH hC.le
  have hx3 : x ≤ x ^ 3 := by
    have hm := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x * (x + 1) by positivity)
    nlinarith only [hm]
  have hx30 : 0 ≤ x ^ 3 := pow_nonneg hx0.le _
  have ha : x * (x ^ 2 + H ^ C) ≤ 2 * x ^ 3 * H ^ C := by
    have ha1 := mul_le_mul_of_nonneg_left hHC hx30
    have ha2 := mul_le_mul_of_nonneg_right hx3 (Real.rpow_nonneg hH0.le C)
    nlinarith only [ha1, ha2]
  have hxpow : x ^ 3 ≤ x ^ (C + 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  have hHpow : H ^ (C + 2 / 3) ≤ H ^ (C + 4) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hE : 2 ≤ Real.exp (C + 4) := by linarith [Real.add_one_le_exp (C + 4)]
  have he : Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) =
      Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hH0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2 * x ^ 3 * H ^ C) * H ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hH0.le _)
    _ = 2 * x ^ 3 * H ^ (C + 2 / 3) := by rw [Real.rpow_add hH0]; ring
    _ ≤ Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
      exact mul_le_mul (mul_le_mul hE hxpow hx30 (Real.exp_nonneg _)) hHpow
        (Real.rpow_nonneg hH0.le _) (by positivity)
    _ = _ := he.symm

lemma mrt_VKWeight_ge_one {q : ℕ} [NeZero q] {t : ℝ} (hH : 1 ≤ mrtVKLog t) :
    1 ≤ mrtVKWeight q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold mrtVKWeight
  linarith [Real.log_nonneg hq, Real.log_nonneg hH]

theorem MRTWeakHurwitzGrowthInput.normalized_disk (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T r₀ : ℝ, 0 < C ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog t → mrtVKRadius t ≤ r₀ →
      ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction χ (mrtVKRadius t) t z‖ ≤
          Real.exp (C * mrtVKWeight q t) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h.character_disk
  obtain ⟨r₀, hr₀, _, hi⟩ := mrt_moving_center_inverse
  refine ⟨C + 4, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ
  have hH0 : 0 < mrtVKLog t := zero_lt_one.trans_le hH
  have hrpos : 0 < mrtVKRadius t := Real.rpow_pos_of_pos hH0 _
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hpoint := hg t ht (hr.trans (min_le_right _ _)) q χ
  have hinv := hi (mrtVKRadius t) hrpos (hr.trans (min_le_left _ _)) q χ t
  have hbudget := mrt_moving_growth_budget hq hH hC
  have hrinv : (mrtVKRadius t)⁻¹ = (mrtVKLog t) ^ (2 / 3 : ℝ) := by
    rw [mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : ((q : ℝ) * ((q : ℝ) ^ 2 + (mrtVKLog t) ^ C)) /
      mrtVKRadius t ≤ Real.exp ((C + 4) * mrtVKWeight q t) := by
    rw [div_eq_mul_inv, hrinv]
    exact hbudget
  apply mrt_moving_LFunction_growth χ (by positivity)
    (fun z hz => hpoint z (by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith))
    hinv
  simpa only [← div_eq_mul_inv, one_div] using hprod

end TwoPointCorrelations

end OAI
end U45_6

section U45_7
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem mrt_moving_zero_free : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B β : ℝ), 0 < r → r ≤ r₀ → 3 * r < |t| → 1 ≤ B →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction (χ ^ 2) r (2 * t) z‖ ≤ Real.exp B) →
      1 - c * r / B ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + (5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant + 2
  have hC := mrtCharacterLogDerivativeConstant_pos
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hD : 0 < D := zero_lt_one.trans hD1
  refine ⟨1 / (40 * D), min δ₀ 1, by positivity, lt_min hδ₀ zero_lt_one, ?_⟩
  intro q _ χ r t B β hr hrr ht hB hg hg2 hβ hz
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hrδ : r ≤ δ₀ := hrr.trans (min_le_left _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let δ := r / (10 * D * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r / 10 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity : 0 < 10 * D * B) (by norm_num : (0 : ℝ) < 10)).mpr
    have hDB : 1 ≤ D * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1.le) (sub_nonneg.mpr hB)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hDB)]
  have hδsmall : δ < δ₀ := by linarith
  have hδ1 : δ < 1 := by linarith
  have ht2 : 3 * r < |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hβ1 : β < 1 := by
    by_contra! h
    have hn : (β : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro he
      have him := congrArg Complex.im he
      simp at him
      have htp : 0 < |t| := by linarith
      simp [him] at htp
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) (by simpa using h) hz
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have heq : (1 / (40 * D)) * r / B = δ / 4 := by dsimp [δ]; field_simp; ring
  rw [heq] at hβ
  have hεu : ε ≤ δ / 4 := by dsimp [ε]; linarith
  have hβr : 1 - r / 4 ≤ β := by linarith
  have hc := mrt_moving_neg_logderiv_of_zero χ hr ht hBp hg
    (σ := 1 + δ) (by linarith) (by linarith) hβr hβ1.le hz
  have hs := mrt_moving_neg_logderiv (χ ^ 2) hr ht2 hBp hg2
    (σ := 1 + δ) (by linarith) (by linarith)
  have hz0 := hzeta δ hδ hδsmall
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz0
  rw [← hpoint] at hz0
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hBr : 1 ≤ B / r := (le_div_iff₀ hr).mpr (by linarith)
  have hcost : 3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) ≤
      D * (B / r) := by
    have hZbr := mul_le_mul_of_nonneg_left hBr (show 0 ≤ 3 * Z by positivity)
    have hid : 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) =
        ((5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant) * (B / r) := by ring
    rw [hid]
    dsimp [D]
    nlinarith [div_nonneg hBp.le hr.le]
  have hpos : 0 ≤ 3 / δ + D * (B / r) - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have he : 3 * (1 / δ + Z) +
        4 * (mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (δ + ε)) +
        mrtCharacterLogDerivativeConstant * B / (3 * r) =
        3 / δ + (3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r))) -
          4 / (δ + ε) := by ring
    rw [he] at hm
    linarith only [hp.trans hm, hcost]
  have hδeq : δ = 1 / (10 * D * (B / r)) := by dsimp [δ]; field_simp
  exact (not_lt_of_ge hpos)
    (mrt_character_zero_free_arithmetic hD (div_pos hBp hr) hδeq hε hεu)

end TwoPointCorrelations

end OAI
end U45_7

section U45_8
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem mrt_character_logderiv_global_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t sigma : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ sigma →
      sigma ≤ 2 →
      DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := mrt_character_nonprincipal_global_zero_free
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro q _ χ hχ t beta hb
    apply hfree0 q χ hχ t beta
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (mul_nonneg (sq_nonneg (q : ℝ)) (mrt_character_height_pos q t).le)
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (4 * mrtCharacterInverseConstant) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ mrtCharacterInverseConstant := by
      unfold mrtCharacterInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (4 * mrtCharacterInverseConstant) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * mrtCharacterLogDerivativeConstant + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) mrtCharacterLogDerivativeConstant_pos)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro q _ χ hχ t sigma hsigma hsigma2
  let Q : ℝ := (q : ℝ) ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := mrtCharacterHeight q t
  have hH : 0 < H := mrt_character_height_pos q t
  have hHhalf : 1 / 2 ≤ H := mrt_character_log_height_ge_half q t
  have hsigma' : 1 - c / (4 * Q * H) ≤ sigma := by
    change 1 - (c / 4) / (Q * H) ≤ sigma at hsigma
    convert hsigma using 1; ring
  have hsmall : c / (4 * Q * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Q * H)).mpr
    nlinarith
  have hsigmalow : 7 / 8 ≤ sigma := by linarith
  have hne : DirichletCharacter.LFunction χ ((sigma : ℂ) + I * (t : ℂ)) ≠ 0 := by
    apply hfree q χ hχ t sigma
    have hi : c / (4 * Q * H) ≤ c / (Q * H) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    change 1 - c / (Q * H) ≤ sigma
    linarith
  refine ⟨hne, ?_⟩
  let z := mrtCharacterRealDiskPoint sigma
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = mrtCharacterRealDiskPoint sigma from rfl, mrtCharacterRealDiskPoint,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0 := by
    rwa [mrtCharacterPhysicalPoint_real]
  have hn : mrtCharacterNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hf : ∀ v beta : ℝ, (-2 : ℝ) ≤ |v| →
      1 - (c / Q) / mrtCharacterHeight q v ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + I * (v : ℂ)) ≠ 0 := by
    intro v beta _ hb
    apply hfree q χ hχ v beta
    change 1 - c / (Q * mrtCharacterHeight q v) ≤ beta
    convert hb using 1; ring
  have hd : ∀ rho ∈ mrtCharacterNormalizedZeros χ t,
      c / (6 * Q * H) ≤ ‖z - rho‖ := by
    intro rho hrho
    have hh := mrt_character_zero_distance_of_strip (div_pos hc hQ0) χ hf t sigma
      (by linarith [abs_nonneg t]) (by
        change 1 - (c / Q) / (4 * H) ≤ sigma
        convert hsigma' using 1; ring) hrho
    convert hh using 1; ring
  have he := mrt_character_normalized_logderiv_norm χ hχ t hz hn
    (show 0 < c / (6 * Q * H) by positivity) hd
  have hcoef : 0 ≤ mrtCharacterLogDerivativeConstant + P / (c / (6 * Q * H)) := by
    exact add_nonneg mrtCharacterLogDerivativeConstant_pos.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (mrt_character_log_disk_growth q t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * Q * H)) = (6 * P / c) * (Q * H) := by field_simp
  change _ ≤ (mrtCharacterLogDerivativeConstant + P / (c / (6 * Q * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * Q * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le mrtCharacterLogDerivativeConstant_pos.le)
  have htotal' : ‖deriv (mrtCharacterNormalizedLFunction χ t) z /
      mrtCharacterNormalizedLFunction χ t z‖ ≤ C * Q * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [mrtCharacterNormalized_logderiv_eq χ hχ t z hp, norm_mul,
    mrtCharacterPhysicalPoint_real] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'

end TwoPointCorrelations

end OAI
end U45_8

section U45_9
namespace OAI

namespace J970
open scoped Erdos970

section

namespace ErdosPrimeInputs.ProgressionPrimeUpper

open Finset
open NumberTheoryLean.LargePrimeDeletion
open SubsetPrimeSieve PrimeProductOmissions AffinePrimeSieve SieveScale

lemma reduced_coprime {z q p : ℕ} (hq : 0 < q) (hp : p ∈ reducedPrimes z q) : q.Coprime p := by
  obtain ⟨hpz,hpq⟩ := mem_sdiff.mp hp
  have hprime := (mem_cutoffPrimes.mp hpz).1
  apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  exact hpq (Nat.mem_primeFactors.mpr ⟨hprime,hd,Nat.ne_of_gt hq⟩)

lemma modulus_factor_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ (q:ℝ)/q.totient := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ ht).mpr
  simpa only [one_mul] using (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q)

theorem progression_prime_upper : ∃ C J₀ : ℝ, 0 < C ∧ 1 < J₀ ∧
    ∀ (N : ℕ) (a : ℤ) (q : ℕ) (J : ℝ), J₀ ≤ J → 0 < q → |(N:ℝ)-J| ≤ 1 →
      ((primeIndices N a q).card:ℝ) ≤ C * J * ((q:ℝ)/q.totient) / Real.log J := by
  obtain ⟨K,u₀,hK,hu₀,hEuler⟩ := reduced_product_upper
  obtain ⟨J₀,hJ₀,hcut⟩ := cutoff_eventually_ge u₀
  have hα := exponent_pos
  refine ⟨2*K/exponent+6,J₀,by positivity,hJ₀,?_⟩
  intro N a q J hJ hq hNJ
  have hJ1 : 1 < J := hJ₀.trans_le hJ
  have hJ0 : 0 < J := by linarith
  have hlog := Real.log_pos hJ1
  let u := cutoff J
  have huBase : u₀ ≤ u := hcut J hJ
  have hu2 : 2 ≤ u := hu₀.trans huBase
  have hu0 : 0 ≤ u := by linarith
  let P := reducedPrimes ⌊u⌋₊ q
  let R : ℝ := (q:ℝ)/q.totient
  have hR : 1 ≤ R := modulus_factor_ge_one hq
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_cutoffPrimes.mp (mem_sdiff.mp hp).1).1
  have hsize : ∀ p ∈ P, (p:ℝ) ≤ u := by
    intro p hp
    have hh := (mem_cutoffPrimes.mp (mem_sdiff.mp hp).1).2
    exact (show (p:ℝ) ≤ (⌊u⌋₊:ℝ) by exact_mod_cast hh).trans (Nat.floor_le hu0)
  have hcop : ∀ p ∈ P, q.Coprime p := fun p hp => reduced_coprime hq hp
  have hEpos := (euler_pos hP).le
  have hsieve := affine_sieve_error N a q u level J P hu2 (by norm_num [level]) hJ0.le hNJ hP hsize hcop
  have hpow : u ^ level = Real.sqrt J := cutoff_power hJ0.le
  rw [hpow] at hsieve
  have hexp : Real.exp (-level/96) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [level])
  have hsurv : ((survivors N a q P).card:ℝ) ≤ 2*J*euler P + 2*Real.sqrt J := by
    have hh := (abs_le.mp hsieve).2
    have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hJ0.le hEpos)
    nlinarith
  have hcount : ((primeIndices N a q).card:ℝ) ≤ 2*J*euler P + 3*Real.sqrt J := by
    have hh := prime_count_le_sifted_add N a q u P hq hu0 hP hsize
    have hu := cutoff_le_sqrt hJ1.le
    change u ≤ Real.sqrt J at hu
    linarith
  have hEuler' : euler P ≤ K*R/Real.log u := hEuler u huBase q hq
  have hmain : 2*J*euler P ≤ (2*K/exponent)*J*R/Real.log J := by
    calc
      _ ≤ 2*J*(K*R/Real.log u) := mul_le_mul_of_nonneg_left hEuler' (by positivity)
      _ = _ := by
        change 2*J*(K*R/Real.log (cutoff J)) = _
        rw [log_cutoff hJ0]
        field_simp
  have hsqrt : Real.sqrt J ≤ 2*J*R/Real.log J := by
    calc
      _ ≤ 2*J/Real.log J := sqrt_le_log_scale hJ1
      _ = (2*J/Real.log J)*1 := by ring
      _ ≤ (2*J/Real.log J)*R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  have herr : 3*Real.sqrt J ≤ 6*J*R/Real.log J := by
    calc
      _ ≤ 3*(2*J*R/Real.log J) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 2*J*euler P + 3*Real.sqrt J := hcount
    _ ≤ (2*K/exponent)*J*R/Real.log J + 6*J*R/Real.log J := add_le_add hmain herr
    _ = _ := by ring

end ErdosPrimeInputs.ProgressionPrimeUpper

end

end J970

end OAI
end U45_9

section U45_10
namespace OAI

namespace TwoPointCorrelations

open Filter Finset
open scoped BigOperators Classical

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

lemma modFive_character_card : Fintype.card (DirichletCharacter ℂ 5) = 4 := by
  have hh := modFive_character_sum 1
  simp only [Nat.cast_one, map_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
    show 1 % 5 = 1 by decide, ↓reduceIte] at hh
  exact_mod_cast hh

lemma modFive_rate_mono {a b x : ℝ} (hab : a ≤ b) :
    Real.exp (-b * Real.sqrt (Real.log x)) ≤ Real.exp (-a * Real.sqrt (Real.log x)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.sqrt_nonneg _)

theorem modFive_all_character_error : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5,
      ‖modFiveTwistedPsi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨a, ha, hnp⟩ := modFive_nonprincipal_psi_decay
  obtain ⟨b, B, hb, hB, hpr⟩ := modFive_principal_psi_decay
  refine ⟨min a b, B + 2, lt_min ha hb, by positivity, ?_⟩
  filter_upwards [hnp, hpr, eventually_ge_atTop (1 : ℝ)] with x hnp hpr hx χ
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl]
    calc
      _ ≤ B * x * Real.exp (-b * Real.sqrt (Real.log x)) := hpr
      _ ≤ (B + 2) * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 2) (by linarith)
        · exact modFive_rate_mono (min_le_right _ _)
        · exact (Real.exp_pos _).le
        · positivity
  · rw [ite_eq_right hχ, sub_zero]
    calc
      _ ≤ 2 * x * Real.exp (-a * Real.sqrt (Real.log x)) := hnp χ hχ
      _ ≤ (B + 2) * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by linarith : 2 ≤ B + 2) (by linarith)
        · exact modFive_rate_mono (min_le_left _ _)
        · exact (Real.exp_pos _).le
        · positivity

lemma modFive_selected_psi_error {x E : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ 5,
      ‖modFiveTwistedPsi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ E) :
    |modFivePsi true x - x / 4| ≤ E := by
  have he : (4 : ℂ) * ((modFivePsi true x - x / 4 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ 5,
        (modFiveTwistedPsi χ x - (if χ = 1 then (x : ℂ) else 0)) := by
    rw [sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [← modFivePsi_true_character_sum]
    push_cast
    ring
  have hn : 4 * |modFivePsi true x - x / 4| ≤ 4 * E := by
    calc
      _ = ‖(4 : ℂ) * ((modFivePsi true x - x / 4 : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      _ ≤ ∑ χ : DirichletCharacter ℂ 5,
          ‖modFiveTwistedPsi χ x - (if χ = 1 then (x : ℂ) else 0)‖ := by
        rw [he]
        exact norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ 5, E := sum_le_sum fun χ _ => h χ
      _ = _ := by simp [modFive_character_card]
  linarith

theorem modFive_eventual_psi : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, ∀ one : Bool,
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨a, A, ha, hA, hchars⟩ := modFive_all_character_error
  obtain ⟨b, B, hb, hB, hzeta⟩ := modFive_zeta_psi_decay
  refine ⟨min a b, A + B, lt_min ha hb, by positivity, ?_⟩
  filter_upwards [hchars, hzeta, eventually_ge_atTop (1 : ℝ)] with x hchars hzeta hx one
  have htrue : |modFivePsi true x - (1 / 4) * x| ≤
      A * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
    have hh := modFive_selected_psi_error hchars
    have he : x / 4 = (1 / 4 : ℝ) * x := by ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (modFive_rate_mono (min_le_left _ _))
      (by positivity))
  have hz : |Chebyshev.psi x - x| ≤
      B * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) :=
    hzeta.trans (mul_le_mul_of_nonneg_left (modFive_rate_mono (min_le_right _ _))
      (by positivity))
  cases one
  · have he : modFivePsi false x - (3 / 4) * x =
        (Chebyshev.psi x - x) - (modFivePsi true x - (1 / 4) * x) := by
      linear_combination modFivePsi_complement x
    change |modFivePsi false x - (3 / 4) * x| ≤ _
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hz htrue).trans_eq (by ring))
  · change |modFivePsi true x - (1 / 4) * x| ≤ _
    exact htrue.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ A + B) (by linarith))
      (Real.exp_pos _).le)

theorem modFiveThetaInput : ModFiveThetaInput := by
  obtain ⟨c, C, hc, hC, h⟩ := modFive_eventual_psi
  exact modFiveThetaInput_of_eventual_psi c C hc hC h

end TwoPointCorrelations

end OAI
end U45_10

section U45_11
namespace OAI

namespace TwoPointCorrelations

lemma halasz_low_height_degree_margin {lam : ℝ}
    (hlo : 49/100≤lam) (hhi : lam≤9/10) :
    (1:ℝ)/16+(6:ℝ)^2/1024≤min (1/3:ℝ) (min (1-lam) (lam-1/3)) := by
  apply le_min
  · norm_num
  · apply le_min <;> linarith

lemma halasz_medium_degree_margin {lam : ℝ} (hlo : 9/10≤lam) (hhi : lam≤48) :
    (1:ℝ)/32≤lam/2-1/3-(3*lam+6)^2/1024 := by
  have hprod : 0≤(lam-9/10)*(48-lam) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma halasz_small_degree_margin {lam : ℝ} (hlo : 19/20≤lam) (hhi : lam≤48) :
    (1:ℝ)/16≤lam/2-1/3-(3*lam+6)^2/1024 := by
  have hprod : 0≤(lam-19/20)*(48-lam) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma halasz_small_degree_saving {lam k j : ℝ}
    (hlo : 19/20≤lam) (hhi : lam≤48) (hk0 : 0≤k) (hk : k≤3*lam+6)
    (hjlo : 3*lam/2≤j) (hjhi : j≤3*lam/2+1) :
    (1:ℝ)/16+k^2/1024≤min (j/3) (min (j-lam) (lam-j/3)) := by
  have hm := halasz_small_degree_margin hlo hhi
  have hk2 : k^2≤(3*lam+6)^2 := by nlinarith
  apply le_min
  · nlinarith
  · apply le_min <;> nlinarith

lemma halasz_large_degree_margin {m : ℝ} (hm : 8≤m) :
    m^2/4≤(2*m+1)*(m-6)-(12*m)^2/1024 := by
  have hh : 0≤m*(m-8) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma halasz_large_degree_saving {m lam j : ℝ} (hm : 8≤m)
    (hlamlo : 6*m-6≤lam) (hlamhi : lam≤6*m)
    (hjlo : 8*m≤j) (hjhi : j≤10*m) :
    m-6≤min (j/4) (min (j-lam) (lam-j/2)) := by
  apply le_min
  · linarith
  · apply le_min <;> linarith

lemma halasz_small_taylor_exponent {lam k : ℝ} (hk : 3*lam+3≤k) :
    lam-(k+1)/3≤-(4/3:ℝ) := by linarith

lemma halasz_large_taylor_exponent {lam m : ℝ} (hlam : lam≤6*m) :
    lam-(12*m+1)/2≤-(1/2:ℝ) := by linarith

end TwoPointCorrelations

end OAI
end U45_11

section U45_12
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_coordinate_degree (k : ℕ) :
    (∑ j : Fin k, ((j.val+1:ℕ):ℝ))=(k:ℝ)*(k+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma halasz_coordinate_total_degree {k : ℕ} (hk : 0<k) :
    ((∑ j : Fin k, (j.val+1):ℕ):ℝ)=(halaszTotalDegree k:ℝ) := by
  rw [halasz_total_degree_cast hk]
  simpa only [Nat.cast_sum] using halasz_coordinate_degree k

lemma halasz_normalized_weight_nonneg {k r M : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤halaszNormalizedWeight r M γ j := by
  unfold halaszNormalizedWeight
  positivity

lemma halasz_double_weight_nonneg {k r s M₁ M₂ : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤halaszDoubleWeight r s M₁ M₂ γ j := by
  unfold halaszDoubleWeight halaszDoubleWindow
  positivity

theorem halasz_normalized_double_moment {k r M : ℕ} (hr : 1≤r) (hM : 1≤M)
    (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) {C ε : ℝ}
    (hJ : (halaszVinogradovCount r k M:ℝ)≤
      C*(M:ℝ)^(2*(r:ℝ)-((∑ j : Fin k,(j.val+1):ℕ):ℝ)+ε)) :
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*
        ∏ j,halaszNormalizedWeight r M γ j := by
  let K := ∑ j : Fin k,(j.val+1)
  let e : ℝ := 2*(r:ℝ)-(K:ℝ)+ε
  let W := ∏ j,halaszNormalizedWeight r M γ j
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hW0 : 0≤W := prod_nonneg (fun j _ => halasz_normalized_weight_nonneg γ j)
  have hweights : (∏ j,halaszDoubleWeight r r M M γ j)≤(M:ℝ)^K*W := by
    calc
      _ ≤ ∏ j : Fin k,(M:ℝ)^(j.val+1)*halaszNormalizedWeight r M γ j :=
        prod_le_prod₀ (fun j _ => halasz_double_weight_nonneg γ j)
          (fun j _ => halasz_weight_normalized hr hM γ hγ j)
      _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have hJ2 : (halaszVinogradovCount r k M:ℝ)^2≤(C*(M:ℝ)^e)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  have hbase := halasz_double_specialized k M M r r hr hr hM γ hγ
  have hbound :
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
        (C*(M:ℝ)^e)^2*((M:ℝ)^K*W) := by
    apply hbase.trans
    calc
      _ = (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          (halaszVinogradovCount r k M:ℝ)^2*(∏ j,halaszDoubleWeight r r M M γ j) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hJ2 (by positivity)) hweights
        (prod_nonneg (fun j _ => halasz_double_weight_nonneg γ j)) (by positivity)
  apply hbound.trans_eq
  have hr2 : 2≤2*r := by omega
  have hexp : (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+2*e+(K:ℝ)=
      4*(r:ℝ)^2+2*ε := by
    dsimp only [e]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hr2]
    ring
  calc
    _ = (32*(r:ℝ))^k*C^2*
        ((M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          ((M:ℝ)^e)^2*(M:ℝ)^K)*W := by ring
    _ = (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*W := by
      rw [← Real.rpow_natCast (M:ℝ) K,← Real.rpow_natCast (M:ℝ) ((r-1)*(2*r)),
        ← Real.rpow_natCast (M:ℝ) (r*(2*r-2)),
        ← Real.rpow_natCast ((M:ℝ)^e) 2,← Real.rpow_mul hM0.le]
      rw [← Real.rpow_add hM0,← Real.rpow_add hM0,← Real.rpow_add hM0,
        ← Real.rpow_add hM0]
      norm_num only [Nat.cast_ofNat]
      rw [show (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+e*2+(K:ℝ)=
        4*(r:ℝ)^2+2*ε by nlinarith only [hexp]]

end TwoPointCorrelations

end OAI
end U45_12

section U45_13
namespace OAI

namespace TwoPointCorrelations

open Complex HurwitzZeta Filter MeasureTheory Finset
open scoped Topology

lemma halasz_hurwitz_difference_tail {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0<s.re) {N : ℕ} (hN : 1≤N) :
    ‖∑' n,halaszHurwitzDifference a (n+N) s‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : -(s.re+1)< -1 := by linarith
  have hp : Summable (fun n : ℕ => ((n+N+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr he).comp_injective (fun _ _ h => by omega)
  have hanti : AntitoneOn (fun x : ℝ => x^(-(s.re+1))) (Set.Ici (N:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN0 hx) hxy (by linarith)
  have ht := hanti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt he hN0)
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans hN0 hx)) _)
  have hi : (∫ x in Set.Ioi (N:ℝ),x^(-(s.re+1)))=(N:ℝ)^(-s.re)/s.re := by
    rw [integral_Ioi_rpow_of_lt he hN0]
    rw [show -(s.re+1)+1= -s.re by ring]
    exact neg_div_neg_eq _ _
  calc
    _ ≤ ∑' n : ℕ,‖s‖*((n+N+1:ℕ):ℝ)^(-(s.re+1)) :=
      tsum_of_norm_bounded (hp.mul_left ‖s‖).hasSum
        (fun n => halasz_hurwitz_difference_norm ha (n+N) hs)
    _ = ‖s‖*(∑' n : ℕ,((n+N+1:ℕ):ℝ)^(-(s.re+1))) := tsum_mul_left
    _ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re) :=
      mul_le_mul_of_nonneg_left (ht.trans_eq hi) (norm_nonneg s)
    _ = _ := by ring

theorem halasz_hurwitz_cutoff_transfer {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0<s.re) {N : ℕ} (hN : 1≤N) {E : ℝ}
    (hE : ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤E) :
    ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      E+‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hd := halasz_hurwitz_difference_series ha hs
  have hsplit := (halasz_hurwitz_difference_summable ha hs).sum_add_tsum_nat_add N
  have heq : hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)) =
      (riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s)))+
        ∑' n,halaszHurwitzDifference a (n+N) s := by
    rw [hd] at hsplit
    simp only [halaszHurwitzDifference,sum_sub_distrib,Complex.ofReal_natCast] at hsplit ⊢
    linear_combination -hsplit
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hE (halasz_hurwitz_difference_tail ha hs hN))

end TwoPointCorrelations

end OAI
end U45_13

section U45_14
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

lemma mrt_VKLog_pos (t : ℝ) : 0 < mrtVKLog t :=
  Real.log_pos (by linarith [abs_nonneg t])

lemma mrt_VKLog_double (t : ℝ) : mrtVKLog t ≤ mrtVKLog (2 * t) := by
  apply Real.log_le_log (by positivity : 0 < |t| + 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg t]

lemma mrt_VKRadius_double (t : ℝ) : mrtVKRadius (2 * t) ≤ mrtVKRadius t := by
  exact Real.rpow_le_rpow_of_nonpos (mrt_VKLog_pos t) (mrt_VKLog_double t) (by norm_num)

lemma mrt_moving_shifted_region {r R v t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hshift : 3 * r + |v - t| ≤ 3 * R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - R ≤ (mrtMovingPoint r v z).re ∧
      (mrtMovingPoint r v z).re ≤ 1 + 5 * R ∧
      |(mrtMovingPoint r v z).im - t| ≤ 3 * R := by
  have hreg := mrt_moving_point_region (t := v) hr hz
  refine ⟨by linarith [hreg.1], by linarith [hreg.2.1], ?_⟩
  calc
    _ = |((mrtMovingPoint r v z).im - v) + (v - t)| := by congr 1; ring
    _ ≤ |(mrtMovingPoint r v z).im - v| + |v - t| := abs_add_le _ _
    _ ≤ 3 * r + |v - t| := add_le_add_left hreg.2.2 _
    _ ≤ _ := hshift

theorem MRTWeakHurwitzGrowthInput.local_disks (h : MRTWeakHurwitzGrowthInput) :
    ∃ D T r₀ : ℝ, 1 ≤ D ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog (2 * t) →
        mrtVKRadius (2 * t) / 16 ≤ r₀ →
        ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
        ∀ v : ℝ, |v - t| ≤ 3 * (mrtVKRadius (2 * t) / 16) →
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction χ (mrtVKRadius (2 * t) / 16) v z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction (χ ^ 2) (mrtVKRadius (2 * t) / 16) (2 * v) z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  obtain ⟨r₀, hr₀, _, hi⟩ := mrt_moving_center_inverse
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨C + 4 + Real.log 16, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ v hv
  let H := mrtVKLog (2 * t)
  let r := mrtVKRadius (2 * t) / 16
  let A := (q : ℝ) * ((q : ℝ) ^ 2 + H ^ C)
  have hH0 : 0 < H := mrt_VKLog_pos (2 * t)
  have hrp : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrsmall : r ≤ 1 / 5 := hr.trans (min_le_right _ _)
  have hrR2 : r ≤ mrtVKRadius (2 * t) := by
    have hR : 0 < mrtVKRadius (2 * t) := Real.rpow_pos_of_pos hH0 _
    dsimp [r]
    linarith
  have hrR : r ≤ mrtVKRadius t := hrR2.trans (mrt_VKRadius_double t)
  have ht2 : T ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hraw (ψ : DirichletCharacter ℂ q) (w u : ℝ)
      (hu : T ≤ |u|) (hru : r ≤ mrtVKRadius u)
      (hshift : 3 * r + |w - u| ≤ 3 * mrtVKRadius u)
      (hHu : mrtVKLog u ≤ H) :
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖DirichletCharacter.LFunction ψ (mrtMovingPoint r w z)‖ ≤ A := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith
    have hreg := mrt_moving_shifted_region hrp.le hru hshift hzn
    have hown := mrt_moving_point_region (t := w) hrp.le hzn
    apply mrt_character_of_hurwitz_growth ψ (by linarith [hown.1])
      (by linarith [hown.2.1])
    intro a ha
    exact (hg u hu a ha _ hreg.1 hreg.2.1 hreg.2.2).trans
      (Real.rpow_le_rpow (mrt_VKLog_pos u).le hHu hC.le)
  have hraw1 := hraw χ v t ht hrR (by
    change |v - t| ≤ 3 * r at hv
    have hRR := mrt_VKRadius_double t
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith) (mrt_VKLog_double t)
  have hshift2 : 3 * r + |2 * v - 2 * t| ≤ 3 * mrtVKRadius (2 * t) := by
    have he : 2 * v - 2 * t = 2 * (v - t) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |v - t| ≤ 3 * r at hv
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith
  have hraw2 := hraw (χ ^ 2) (2 * v) (2 * t) ht2 hrR2 hshift2 le_rfl
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget := mrt_moving_growth_budget hq hH hC
  have hrinv : r⁻¹ = 16 * H ^ (2 / 3 : ℝ) := by
    change (mrtVKRadius (2 * t) / 16)⁻¹ = _
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : A * (1 / r) ≤
      Real.exp ((C + 4 + Real.log 16) * mrtVKWeight q (2 * t)) := by
    rw [one_div, hrinv]
    calc
      _ = 16 * ((q : ℝ) * ((q : ℝ) ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ)) := by dsimp [A]; ring
      _ ≤ 16 * Real.exp ((C + 4) * mrtVKWeight q (2 * t)) := by
        exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = Real.exp (Real.log 16 + (C + 4) * mrtVKWeight q (2 * t)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hl16 (sub_nonneg.mpr hw)])
  constructor
  · exact mrt_moving_LFunction_growth χ (by dsimp [A]; positivity) hraw1
      (hi r hrp (hr.trans (min_le_left _ _)) q χ v) hprod
  · exact mrt_moving_LFunction_growth (χ ^ 2) (by dsimp [A]; positivity) hraw2
      (hi r hrp (hr.trans (min_le_left _ _)) q (χ ^ 2) (2 * v)) hprod

end TwoPointCorrelations

end OAI
end U45_14

section U45_15
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped BigOperators Classical

theorem mrt_moving_local_logderiv : ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 < σ → σ ≤ 1 + r →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c, r₀, hc, hr₀, hstrip⟩ := mrt_moving_zero_free
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let K := mrtCharacterLogDerivativeConstant / 3 + P / c
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos mrtCharacterLogDerivativeConstant_pos (by norm_num)) (div_pos hP hc)
  refine ⟨K, r₀, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hsep : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t),
      c / (3 * B) ≤ ‖mrtMovingRealPoint r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact mrt_moving_zero_physical χ hr hρ
    have hgap : c * r / B ≤ σ - (mrtMovingPoint r t ρ).re := by linarith
    have hre : (mrtMovingRealPoint r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = (c * r / B) / (3 * r) := by field_simp
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (mrtMovingRealPoint r σ - ρ).re := hre.symm
      _ ≤ |(mrtMovingRealPoint r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := mrt_moving_logderiv_norm χ hr ht3 hBp hlocal.1 hz hn
    (show 0 < c / (3 * B) by positivity) hsep
  rw [mrt_moving_real_point hr] at hh
  apply hh.trans
  change ((mrtCharacterLogDerivativeConstant + P / (c / (3 * B))) * B) / (3 * r) ≤ _
  have hmul : mrtCharacterLogDerivativeConstant * B ≤ mrtCharacterLogDerivativeConstant * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) mrtCharacterLogDerivativeConstant_pos.le
  have heq : P / (c / (3 * B)) = 3 * P * B / c := by field_simp
  rw [heq]
  have halg : (mrtCharacterLogDerivativeConstant + 3 * P * B / c) * B / (3 * r) =
      (mrtCharacterLogDerivativeConstant * B / 3 + (P / c) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]

end TwoPointCorrelations

end OAI
end U45_15

section U45_16
namespace OAI

namespace TwoPointCorrelations

open Set
open scoped Classical 

theorem mrt_character_global_prime_tail : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X →
      (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨c, C, hc, hC, hstrip⟩ := mrt_character_logderiv_global_bound
  refine ⟨24 + 20 * halaszMertensConstant + C,
    by linarith [halaszMertensConstant_nonneg], ?_⟩
  intro q _ χ hχ t Y X hY hYX hheight
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hLY : 0 < Real.log (Y : ℝ) := by linarith
  have hh : mrtCharacterHeight q (-t) = mrtCharacterHeight q t := by
    simp [mrtCharacterHeight]
  have hbound : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hsigma1 : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hsigma2 : sigma ≤ 2 := by
      have hi : 1 / Real.log (Y : ℝ) ≤ 1 := (div_le_iff₀ hLY).mpr (by linarith)
      linarith [hsigma.2]
    have hleft : 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q (-t)) ≤ sigma := by
      have hd : 0 ≤ c / ((q : ℝ) ^ 2 * mrtCharacterHeight q (-t)) :=
        div_nonneg hc.le (mul_nonneg (sq_nonneg (q : ℝ))
          (mrt_character_height_pos q (-t)).le)
      linarith
    have hnorm := (hstrip q χ hχ (-t) sigma hleft hsigma2).2
    rw [hh] at hnorm
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hnorm
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hsigma1
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hnorm
    have hscale : C * (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ C * Real.log (Y : ℝ) := by
      calc
        _ = C * ((q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hheight hC.le
    exact hnorm.trans hscale
  have hr := mrt_character_LSeries_sigma_ratio χ (NeZero.pos q) t hY hYX hC.le hbound
  have he := mrt_character_prime_tail_LSeries_ratio χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith

end TwoPointCorrelations

end OAI
end U45_16

section U45_17
namespace OAI

namespace J970
open scoped Erdos970

section

namespace ErdosPrimeInputs.RealProgressionCoordinates

open AffinePrimeSieve

theorem exists_coordinates (x H : ℝ) (q : ℕ) (r : ℤ) (hq : 0 < q) (hH : 0 ≤ H) :
    ∃ (N : ℕ) (a : ℤ) (index : ℤ → ℕ),
      |(N:ℝ)-H/q| ≤ 1 ∧
      ∀ z : ℤ, x < (z:ℝ) → (z:ℝ) ≤ x+H → Int.ModEq (q:ℤ) z r →
        index z < N ∧ value a q (index z) = z := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  let low : ℝ := (x-r)/q
  let high : ℝ := (x+H-r)/q
  let L : ℤ := ⌊low⌋
  let U : ℤ := ⌊high⌋
  have hLH : low ≤ high := div_le_div_of_nonneg_right (by linarith) hqR.le
  have hLU : L ≤ U := Int.floor_mono hLH
  let N : ℕ := (U-L).toNat
  let a : ℤ := r+(q:ℤ)*(L+1)
  let index : ℤ → ℕ := fun z => ((z-r)/(q:ℤ)-(L+1)).toNat
  have hN : (N:ℤ)=U-L := Int.toNat_of_nonneg (sub_nonneg.mpr hLU)
  have hNR : (N:ℝ)=(U:ℝ)-(L:ℝ) := by
    have hh := congrArg (fun t : ℤ => (t:ℝ)) hN
    push_cast at hh
    exact hh
  have hlength : high-low=H/q := by dsimp [high,low]; ring
  have hcount : |(N:ℝ)-H/q| ≤ 1 := by
    have hL := Int.floor_le low
    have hL' := Int.lt_floor_add_one low
    have hU := Int.floor_le high
    have hU' := Int.lt_floor_add_one high
    change (L:ℝ) ≤ low at hL
    change low < (L:ℝ)+1 at hL'
    change (U:ℝ) ≤ high at hU
    change high < (U:ℝ)+1 at hU'
    rw [hNR,← hlength,abs_le]
    constructor <;> linarith
  refine ⟨N,a,index,hcount,?_⟩
  intro z hzlo hzhi hzmod
  let k : ℤ := (z-r)/(q:ℤ)
  have hdiv : (q:ℤ) ∣ z-r := Int.modEq_iff_dvd.mp hzmod.symm
  have hk : z=r+(q:ℤ)*k := by
    have hh := Int.ediv_mul_cancel hdiv
    change k*(q:ℤ)=z-r at hh
    nlinarith
  have hkR : (z:ℝ)=(r:ℝ)+(q:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hlow : low < (k:ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    linarith
  have hhigh : (k:ℝ) ≤ high := by
    apply (le_div_iff₀ hqR).mpr
    linarith
  have hLk : L < k := Int.floor_lt.mpr hlow
  have hkU : k ≤ U := Int.le_floor.mpr hhigh
  have hnonneg : 0 ≤ k-(L+1) := by omega
  have hi : (index z : ℤ)=k-(L+1) := Int.toNat_of_nonneg hnonneg
  constructor
  · have hh : (index z : ℤ) < (N:ℤ) := by rw [hi,hN]; omega
    exact_mod_cast hh
  · calc
      value a q (index z) = r+(q:ℤ)*k := by
        dsimp [value,a]
        rw [hi]
        ring
      _ = z := hk.symm

end ErdosPrimeInputs.RealProgressionCoordinates

end

end J970

end OAI
end U45_17

section U45_18
namespace OAI

namespace TwoPointCorrelations

open Finset

lemma halasz_log_weight_identity {k r M : ℕ} (hr : 1≤r) (hM : 1≤M)
    {t z : ℝ} (ht : t≠0) (hz : 0<z) (j : Fin k) :
    halaszNormalizedWeight r M (halaszLogCoefficient t z) j =
      min (2*(r:ℝ)+1)
        ((5/2:ℝ)/(M:ℝ)^(j.val+1)+
          (r:ℝ)*|t|/(Real.pi*(j.val+1)*z^(j.val+1))+
          Real.pi*(j.val+1)*z^(j.val+1)/
            ((r:ℝ)*((M:ℝ)^(j.val+1))^2*|t|)) := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hj0 : (j.val:ℝ)+1≠0 := by positivity
  have ht0 : |t|≠0 := abs_ne_zero.mpr ht
  unfold halaszNormalizedWeight
  rw [halasz_log_coefficient_abs,abs_of_pos hz]
  congr 1
  field_simp [hr0,hM0,hj0,ht0,hz.ne',Real.pi_ne_zero]

lemma halasz_normalized_weight_product {k r M : ℕ} (γ : Fin k → ℝ)
    {C : ℝ} (w : Fin k → ℝ)
    (hw : ∀ j,halaszNormalizedWeight r M γ j≤C*(M:ℝ)^(-w j))
    (hM : 0<M) :
    (∏ j,halaszNormalizedWeight r M γ j)≤C^k*(M:ℝ)^(-(∑ j,w j)) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ ∏ j,C*(M:ℝ)^(-w j) :=
      prod_le_prod₀ (fun j _ => halasz_normalized_weight_nonneg γ j) (fun j _ => hw j)
    _ = C^k*(M:ℝ)^(-(∑ j,w j)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        ← Real.rpow_sum_of_pos hM0, sum_neg_distrib]

end TwoPointCorrelations

end OAI
end U45_18

section U45_19
namespace OAI

namespace TwoPointCorrelations

open Finset

def halaszSelectedMoment (k : ℕ) : ℕ := (10*k+1)*k

lemma halasz_selected_moment_pos {k : ℕ} (hk : 2≤k) : 1≤halaszSelectedMoment k := by
  unfold halaszSelectedMoment
  nlinarith

theorem halasz_selected_double_moment : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤k →
    ∀ M : ℕ, 1≤M → ∀ γ : Fin k → ℝ, (∀ j,γ j≠0) →
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^
        (2*halaszSelectedMoment k*halaszSelectedMoment k) ≤
      (32*(halaszSelectedMoment k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
        (M:ℝ)^(4*(halaszSelectedMoment k:ℝ)^2+(k:ℝ)^2/1024)*
          ∏ j,halaszNormalizedWeight (halaszSelectedMoment k) M γ j := by
  obtain ⟨R₀,hR⟩ := halasz_quantitative_mean_value
  refine ⟨R₀,?_⟩
  intro k hk M hM γ hγ
  have hJ := hR k hk M hM
  rw [← halasz_coordinate_total_degree (by omega : 0<k)] at hJ
  have h := halasz_normalized_double_moment (halasz_selected_moment_pos hk) hM γ hγ
    (C := (R₀+k+32:ℝ)^(256*k^4)) (ε := (k:ℝ)^2/2048) hJ
  convert h using 1
  have he : 2*((k:ℝ)^2/2048)=(k:ℝ)^2/1024 := by ring
  rw [he,← pow_mul,show (256*k^4)*2=512*k^4 by omega]

end TwoPointCorrelations

end OAI
end U45_19

section U45_20
namespace OAI

namespace TwoPointCorrelations

open Complex HurwitzZeta MeasureTheory Finset Erdos970

lemma halasz_zeta_cutoff {s : ℂ} (hs : 0<s.re) (hs1 : s≠1)
    {N : ℕ} (hN : 1≤N) :
    ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0<N := by omega
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN0
  have hs0 : s≠0 := fun h => by subst s; simp at hs
  have hsum : (∑ n∈range (N+1),1/(n:ℂ)^s)=
      ∑ n∈range N,((n+1:ℕ):ℂ)^(-s) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_cpow hs0,div_zero,add_zero,one_div,cpow_neg]
  have hint : ‖s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
    have hi := ZetaBnd_aux1b N hN hs (t := s.im)
    rw [s.re_add_im] at hi
    rw [norm_mul]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hi (norm_nonneg s)
  have hpower : ‖(-(N:ℂ)^(1-s))/(1-s)‖=(N:ℝ)^(1-s.re)/‖1-s‖ := by
    rw [norm_div,norm_neg]
    congr 1
    simpa only [Complex.sub_re,Complex.one_re,Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hNR (1-s)
  have hhalf : ‖(-(N:ℂ)^(-s))/2‖=(N:ℝ)^(-s.re)/2 := by
    rw [norm_div,norm_neg]
    simp only [Complex.norm_ofNat]
    congr 1
    simpa only [Complex.neg_re,Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hNR (-s)
  rw [← Zeta0EqZeta hN0 hs hs1,riemannZeta0,hsum]
  have heq : ((∑ n∈range N,((n+1:ℕ):ℂ)^(-s))+
      (-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2+
      s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1))-
      (∑ n∈range N,((n+1:ℕ):ℂ)^(-s)) =
      ((-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2)+
        s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [hpower,hhalf])) hint)

theorem halasz_hurwitz_cutoff {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) {N : ℕ} (hN : 1≤N) :
    ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        2*‖s‖*(N:ℝ)^(-s.re)/s.re := by
  apply (halasz_hurwitz_cutoff_transfer ha hs hN (halasz_zeta_cutoff hs hs1 hN)).trans_eq
  ring

end TwoPointCorrelations

end OAI
end U45_20

section U45_21
namespace OAI

namespace TwoPointCorrelations

open Complex
open scoped Classical

theorem mrt_moving_strip_logderiv : ∃ c K r₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 - c * r / B ≤ σ → σ ≤ 1 + r →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c₀, r₀, hc₀, hr₀, hstrip⟩ := mrt_moving_zero_free
  let d := min c₀ (1 / 2)
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  let K := mrtCharacterLogDerivativeConstant / 3 + 2 * P / d
  have hd : 0 < d := lt_min hc₀ (by norm_num)
  have hdc : d ≤ c₀ := min_le_left _ _
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos mrtCharacterLogDerivativeConstant_pos (by norm_num)) (by positivity)
  refine ⟨d / 2, K, r₀, by positivity, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hdelt : (d / 2) * r / B = (d * r / B) / 2 := by ring
  have hdcost : d * r / B ≤ c₀ * r / B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdc hr.le) hBp.le
  have hdz : 0 ≤ d * r / B := by positivity
  have hn : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hstrip q χ r t B σ hr hrr ht3 hB hlocal.1 hlocal.2
    rw [hdelt] at hσ
    linarith
  have hrad : (d / 2) * r / B ≤ r / 4 := by
    have hnumer : (d / 2) * r ≤ r / 4 := by nlinarith
    exact (div_le_div_of_nonneg_right hnumer hBp.le).trans
      (div_le_self (by positivity) hB)
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn' : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rwa [mrt_moving_real_point hr]
  have hsep : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t),
      d / (6 * B) ≤ ‖mrtMovingRealPoint r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c₀ * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact mrt_moving_zero_physical χ hr hρ
    have hgap : (d * r / B) / 2 ≤ σ - (mrtMovingPoint r t ρ).re := by
      rw [hdelt] at hσ
      linarith
    have hre : (mrtMovingRealPoint r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = ((d * r / B) / 2) / (3 * r) := by field_simp; norm_num
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (mrtMovingRealPoint r σ - ρ).re := hre.symm
      _ ≤ |(mrtMovingRealPoint r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := mrt_moving_logderiv_norm χ hr ht3 hBp hlocal.1 hz hn'
    (show 0 < d / (6 * B) by positivity) hsep
  rw [mrt_moving_real_point hr] at hh
  refine ⟨hn, hh.trans ?_⟩
  change ((mrtCharacterLogDerivativeConstant + P / (d / (6 * B))) * B) / (3 * r) ≤ _
  have hmul : mrtCharacterLogDerivativeConstant * B ≤ mrtCharacterLogDerivativeConstant * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) mrtCharacterLogDerivativeConstant_pos.le
  have heq : P / (d / (6 * B)) = 6 * P * B / d := by field_simp
  rw [heq]
  have halg : (mrtCharacterLogDerivativeConstant + 6 * P * B / d) * B / (3 * r) =
      (mrtCharacterLogDerivativeConstant * B / 3 + (2 * P / d) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]

end TwoPointCorrelations

end OAI
end U45_21

section U45_22
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped Classical Topology

theorem MRTWeakHurwitzGrowthInput.logderiv (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 < σ → σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨K, r₂, hK, hr₂, hb⟩ := mrt_moving_local_logderiv
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨16 * K * D ^ 2, T₀, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth hσ hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  calc
    _ ≤ K * (D * mrtVKWeight q (2 * t)) ^ 2 / r := hh
    _ = _ := by rw [div_eq_mul_inv, hrinv]; ring

end TwoPointCorrelations

end OAI
end U45_22

section U45_23
namespace OAI

namespace TwoPointCorrelations

open Finset
open J970.ErdosPrimeInputs

theorem halasz_prime_interval_bound : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧
    ∀ (x H : ℝ) (P : Finset ℕ), B ≤ H →
      (∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + H) →
      (P.card : ℝ) ≤ C * H / Real.log H := by
  classical
  obtain ⟨C, B, hC, hB, hupper⟩ := ProgressionPrimeUpper.progression_prime_upper
  refine ⟨C, B, hC, hB, ?_⟩
  intro x H P hBH hP
  have hH : 0 < H := lt_trans zero_lt_one (hB.trans_le hBH)
  obtain ⟨N, a, index, hcount, hcoord⟩ :=
    RealProgressionCoordinates.exists_coordinates x H 1 0 (by norm_num) hH.le
  let f : ℕ → ℕ := fun p => index (p : ℤ)
  have hdata : ∀ p ∈ P, f p < N ∧ AffinePrimeSieve.value a 1 (f p) = (p : ℤ) := by
    intro p hp
    obtain ⟨_, hlo, hhi⟩ := hP p hp
    exact hcoord (p : ℤ) (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by
      rw [Int.modEq_iff_dvd]
      exact one_dvd _)
  have hinj : Set.InjOn f P := by
    intro p hp t ht heq
    have hz : (p : ℤ) = (t : ℤ) := (hdata p hp).2.symm.trans
      ((congrArg (AffinePrimeSieve.value a 1) heq).trans (hdata t ht).2)
    exact_mod_cast hz
  have hsub : P.image f ⊆ AffinePrimeSieve.primeIndices N a 1 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hdata p hp).1, ?_⟩
    rw [(hdata p hp).2]
    simpa only [Int.natAbs_natCast] using And.intro (hP p hp).1 (Int.natCast_nonneg p)
  have hc : P.card ≤ (AffinePrimeSieve.primeIndices N a 1).card := by
    calc
      _ = (P.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ _ := card_le_card hsub
  calc
    (P.card : ℝ) ≤ ((AffinePrimeSieve.primeIndices N a 1).card : ℝ) := by exact_mod_cast hc
    _ ≤ C * H / Real.log H := by
      simpa using hupper N a 1 H hBH (by norm_num) (by simpa using hcount)

end TwoPointCorrelations

end OAI
end U45_23

section U45_24
namespace OAI

namespace TwoPointCorrelations

lemma halasz_log_weight_bound {k r M : ℕ} (hr : 1≤r) (hM : 1≤M)
    {t z N A B E η : ℝ} (ht : t≠0) (hz : 0<z) (j : Fin k)
    (h₁ : 1/(M:ℝ)^(j.val+1)≤A*N^(-η))
    (h₂ : |t|/z^(j.val+1)≤B*N^(-η))
    (h₃ : z^(j.val+1)/(((M:ℝ)^(j.val+1))^2*|t|)≤E*N^(-η)) :
    halaszNormalizedWeight r M (halaszLogCoefficient t z) j ≤
      ((5/2:ℝ)*A+(r:ℝ)/(Real.pi*(j.val+1))*B+
        Real.pi*(j.val+1)/(r:ℝ)*E)*N^(-η) := by
  have hr0 : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hj0 : 0<(j.val:ℝ)+1 := by positivity
  rw [halasz_log_weight_identity hr hM ht hz]
  apply (min_le_right _ _).trans
  have hh := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤5/2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(r:ℝ)/(Real.pi*(j.val+1)))))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤Real.pi*(j.val+1)/(r:ℝ)))
  convert hh using 1
  · field_simp
  · ring

lemma halasz_three_degree_rates {N α lam d η : ℝ} (hN : 1≤N)
    (h₁ : η≤α*d) (h₂ : η≤d-lam) (h₃ : η≤lam-d+2*α*d) :
    N^(-α*d)≤N^(-η) ∧ N^(lam-d)≤N^(-η) ∧
      N^(d-2*α*d-lam)≤N^(-η) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)⟩

end TwoPointCorrelations

end OAI
end U45_24

section U45_25
namespace OAI

namespace TwoPointCorrelations

lemma halasz_moment_root {x B M N d : ℝ} {p : ℕ}
    (hp : 0<p) (hx : 0≤x) (hB : 0≤B) (hM : 0<M) (hN : 0<N)
    (h : x^p≤B*M^(2*p)*N^d) :
    x/M^2≤B^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hden : 0<(M^2)^p := pow_pos (pow_pos hM 2) p
  have hn : (x/M^2)^p≤B*N^d := by
    rw [div_pow]
    apply (div_le_iff₀ hden).mpr
    convert h using 1
    rw [← pow_mul]
    ring
  have hroot : x/M^2≤(B*N^d)^((p:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity : 0≤x/M^2)
      (mul_nonneg hB (Real.rpow_nonneg hN.le _)) hpR).mpr
    simpa only [Real.rpow_natCast] using hn
  apply hroot.trans_eq
  rw [Real.mul_rpow hB (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le]
  rw [div_eq_mul_inv]

lemma halasz_moment_transfer {x A D M N ε σ d : ℝ} {p : ℕ}
    (hp : 0<p) (hx : 0≤x) (hA : 0≤A) (hD : 0≤D)
    (hM : 1≤M) (hMN : M≤N) (hε : 0≤ε) (hδ : ε-σ≤d)
    (h : x^p≤A*M^(((2*p:ℕ):ℝ)+ε)*D*N^(-σ)) :
    x/M^2≤(A*D)^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hM0 : 0<M := by linarith
  have hN : 1≤N := hM.trans hMN
  have hN0 : 0<N := hM0.trans_le hMN
  apply halasz_moment_root hp hx (mul_nonneg hA hD) hM0 hN0
  apply h.trans
  have hscale : M^ε*N^(-σ)≤N^d := by
    calc
      _ ≤ N^ε*N^(-σ) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hM0.le hMN hε) (Real.rpow_nonneg hN0.le _)
      _ = N^(ε-σ) := by rw [← Real.rpow_add hN0]; rfl
      _ ≤ N^d := Real.rpow_le_rpow_of_exponent_le hN hδ
  rw [Real.rpow_add hM0,Real.rpow_natCast]
  calc
    _ = (A*D*M^(2*p))*(M^ε*N^(-σ)) := by ring
    _ ≤ (A*D*M^(2*p))*N^d :=
      mul_le_mul_of_nonneg_left hscale (by positivity)

end TwoPointCorrelations

end OAI
end U45_25

section U45_26
namespace OAI

namespace TwoPointCorrelations

open Complex

lemma halasz_cutoff_remainder {N E : ℝ} (hE : 1≤ E)
    (hNlo : E^2≤ N) (hNhi : N≤4*E^2) {s : ℂ}
    (hσ : 2/3≤ s.re) (hσhi : s.re≤2) (ht : |s.im|=E) :
    N^(1-s.re)/‖1-s‖+N^(-s.re)/2+2*‖s‖*N^(-s.re)/s.re≤15 := by
  have hE0 : 0<E := by linarith
  have hN : 1≤ N := by nlinarith
  have hN0 : 0<N := by linarith
  have hσ0 : 0<s.re := by linarith
  have hden : E≤‖1-s‖ := by
    have hh := Complex.abs_im_le_norm (1-s)
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,ht] using hh
  have hden0 : 0<‖1-s‖ := hE0.trans_le hden
  have hnorm : ‖s‖≤3*E := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hσ0.le,ht] at hh
    linarith
  have hrootlo : E≤ Real.sqrt N := (Real.le_sqrt hE0.le hN0.le).mpr hNlo
  have hroothi : Real.sqrt N≤2*E := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hneg : N^(-s.re)≤1/E := by
    calc
      _ ≤ N^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1/Real.sqrt N := by rw [Real.rpow_neg hN0.le,← Real.sqrt_eq_rpow]; simp only [one_div]
      _ ≤ _ := one_div_le_one_div_of_le hE0 hrootlo
  have hpos : N^(1-s.re)≤2*E := by
    calc
      _ ≤ N^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
      _ ≤ _ := hroothi
  have hfirst : N^(1-s.re)/‖1-s‖≤2 := by
    apply (div_le_iff₀ hden0).mpr
    linarith
  have hsecond : N^(-s.re)/2≤1/2 := by
    have hh : 1/E≤1 := (div_le_one hE0).mpr hE
    linarith
  have hthird : 2*‖s‖*N^(-s.re)/s.re≤12 := by
    apply (div_le_iff₀ hσ0).mpr
    have hmul := mul_le_mul hnorm hneg (Real.rpow_nonneg hN0.le _) (by positivity : 0≤3*E)
    have heq : (3*E)*(1/E)=3 := by field_simp
    rw [heq] at hmul
    linarith
  linarith

end TwoPointCorrelations

end OAI
end U45_26

section U45_27
namespace OAI

namespace TwoPointCorrelations

open Complex Filter
open scoped Classical Topology

theorem MRTWeakHurwitzGrowthInput.strip_logderiv (h : MRTWeakHurwitzGrowthInput) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 - c * mrtVKRadius (2 * t) / mrtVKWeight q (2 * t) ≤ σ →
      σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨c, K, r₂, hc, hK, hr₂, hb⟩ := mrt_moving_strip_logderiv
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨c / (16 * D), 16 * K * D ^ 2, T₀, by positivity, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth (by
      convert hσ using 1
      dsimp [r]
      congr 1
      ring) hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply le_of_eq
  rw [div_eq_mul_inv, hrinv]
  ring

end TwoPointCorrelations

end OAI
end U45_27

section U45_28
namespace OAI

namespace TwoPointCorrelations

open Set
open scoped Classical 

theorem MRTWeakHurwitzGrowthInput.prime_tail (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X → T ≤ |t| →
      1 / Real.log (Y : ℝ) ≤ mrtVKRadius (2 * t) / 16 →
      (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, hbound⟩ := h.logderiv
  refine ⟨24 + 20 * halaszMertensConstant + C, T,
    by linarith [halaszMertensConstant_nonneg], hT, ?_⟩
  intro q _ χ t Y X hY hYX ht hwidth hcost
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hHneg : mrtVKLog (2 * -t) = mrtVKLog (2 * t) := by
    unfold mrtVKLog
    rw [mul_neg, abs_neg]
  have hRneg : mrtVKRadius (2 * -t) = mrtVKRadius (2 * t) := by
    unfold mrtVKRadius
    rw [hHneg]
  have hWneg : mrtVKWeight q (2 * -t) = mrtVKWeight q (2 * t) := by
    unfold mrtVKWeight
    rw [hHneg]
  have hb : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ => (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hσ : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hσr : sigma ≤ 1 + mrtVKRadius (2 * -t) / 16 := by
      rw [hRneg]
      linarith [hsigma.2]
    have hh := hbound q χ (-t) sigma (by simpa using ht) hσ hσr
    rw [hHneg, hWneg] at hh
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hh
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hσ
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hh
    apply hh.trans
    calc
      _ = C * ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hC.le
  have hr := mrt_character_LSeries_sigma_ratio χ (NeZero.pos q) t hY hYX hC.le hb
  have he := mrt_character_prime_tail_LSeries_ratio χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ => (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith

end TwoPointCorrelations

end OAI
end U45_28

section U45_29
namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped BigOperators

lemma halasz_exp_reciprocal_bound {T : ℝ} (hT : 2 ≤ T) :
    Real.exp (1 / T) ≤ 1 + 2 / T := by
  have hTp : 0 < T := by linarith
  have hinv : 0 ≤ 1 / T := by positivity
  have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
  have he := Real.abs_exp_sub_one_le (x := 1 / T) (by rwa [abs_of_nonneg hinv])
  rw [abs_of_nonneg hinv] at he
  have hh := (le_abs_self (Real.exp (1 / T) - 1)).trans he
  simp only [div_eq_mul_inv, one_mul] at hh ⊢
  linarith

lemma halasz_prime_window_log_length {T u : ℝ} (hT : 2 ≤ T)
    (hscale : T ^ 2 ≤ Real.exp u) :
    u / 2 ≤ Real.log (4 * Real.exp u / T) := by
  have hTp : 0 < T := by linarith
  have hl := Real.log_le_log (sq_pos_of_pos hTp) hscale
  rw [Real.log_pow, Real.log_exp] at hl
  norm_num at hl
  rw [Real.log_div (by positivity) hTp.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp]
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

theorem halasz_prime_log_window_bound : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T u : ℝ) (P : Finset ℕ), B ≤ T → 1 ≤ u → T ^ 2 ≤ Real.exp u →
      (∀ p ∈ P, p.Prime ∧ u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T) →
      (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  obtain ⟨C, B, hC, hB, hcount⟩ := halasz_prime_interval_bound
  refine ⟨16 * C, max 2 B, by positivity, le_max_left _ _, ?_⟩
  intro T u P hBT hu hscale hP
  have hT : 2 ≤ T := (le_max_left _ _).trans hBT
  have hTB : B ≤ T := (le_max_right _ _).trans hBT
  have hTp : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have he : 0 < Real.exp u := Real.exp_pos _
  let H := 4 * Real.exp u / T
  have hHT : T ≤ H := by
    dsimp [H]
    apply (le_div_iff₀ hTp).mpr
    nlinarith
  have hlog : u / 2 ≤ Real.log H := halasz_prime_window_log_length hT hscale
  have hlogp : 0 < Real.log H := lt_of_lt_of_le (by positivity) hlog
  have hupper : Real.exp (u + 1 / T) ≤ Real.exp u + 2 * Real.exp u / T := by
    rw [Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (halasz_exp_reciprocal_bound hT) he.le
    calc
      _ ≤ Real.exp u * (1 + 2 / T) := hh
      _ = _ := by ring
  have hp_bounds (p : ℕ) (hp : p ∈ P) :
      Real.exp u ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (u + 1 / T) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    constructor
    · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hP p hp).2.1
    · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hP p hp).2.2
  have hcard : (P.card : ℝ) ≤ C * H / Real.log H := by
    apply hcount (Real.exp u - Real.exp u / T) H P (hTB.trans hHT)
    intro p hp
    have hb := hp_bounds p hp
    refine ⟨(hP p hp).1, ?_, ?_⟩
    · have hdiv : 0 < Real.exp u / T := div_pos he hTp
      linarith
    · dsimp [H]
      have hh := hb.2.trans hupper
      simp only [div_eq_mul_inv] at hh ⊢
      nlinarith [inv_pos.mpr hTp]
  have hweight : (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
      (P.card : ℝ) * ((u + 1 / T) / Real.exp u) := by
    calc
      _ ≤ ∑ _p ∈ P, (u + 1 / T) / Real.exp u := by
        apply sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
        calc
          _ ≤ (u + 1 / T) / (p : ℝ) :=
            div_le_div_of_nonneg_right (hP p hp).2.2 hp0.le
          _ ≤ (u + 1 / T) / Real.exp u :=
            div_le_div_of_nonneg_left (by positivity) he (hp_bounds p hp).1
      _ = _ := by simp
  have hiu : 1 / T ≤ u := by
    have hi1 : 1 / T ≤ 1 := (div_le_one hTp).mpr (by linarith)
    exact hi1.trans hu
  have hratio : (u + 1 / T) / Real.log H ≤ 4 := by
    apply (div_le_iff₀ hlogp).mpr
    linarith
  calc
    _ ≤ (P.card : ℝ) * ((u + 1 / T) / Real.exp u) := hweight
    _ ≤ (C * H / Real.log H) * ((u + 1 / T) / Real.exp u) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * C / T) * ((u + 1 / T) / Real.log H) := by dsimp [H]; field_simp
    _ ≤ (4 * C / T) * 4 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 16 * C / T := by ring

theorem halasz_prime_windows_above_square : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (T : ℝ) (P : Finset ℕ), B ≤ T →
      (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) → ∀ u : ℝ,
      (∑ p ∈ P.filter (fun (p : ℕ) =>
        u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ u + 1 / T),
          Real.log (p : ℝ) / (p : ℝ)) ≤ C / T := by
  classical
  obtain ⟨C, B, hC, hB, hwindow⟩ := halasz_prime_log_window_bound
  refine ⟨C, B, hC, hB, ?_⟩
  intro T P hBT hP u
  have hT : 2 ≤ T := hB.trans hBT
  have hTp : 0 < T := by linarith
  have hi : 1 / T ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hT
  have hl := Real.one_sub_inv_le_log_of_pos hTp
  have hl1 : 1 ≤ 2 * Real.log T := by
    rw [← one_div] at hl
    linarith
  let v := max u (2 * Real.log T)
  have hv : 1 ≤ v := hl1.trans (le_max_right _ _)
  have hscale : T ^ 2 ≤ Real.exp v := by
    calc
      T ^ 2 = Real.exp (Real.log (T ^ 2)) := (Real.exp_log (sq_pos_of_pos hTp)).symm
      _ = Real.exp (2 * Real.log T) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.exp v := Real.exp_le_exp.mpr (le_max_right _ _)
  apply hwindow T v _ hBT hv hscale
  intro p hp
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  have hlog := Real.log_le_log (sq_pos_of_pos hTp) (hP p hpP).2
  rw [Real.log_pow] at hlog
  refine ⟨(hP p hpP).1, max_le hlo hlog, ?_⟩
  exact hhi.trans (add_le_add (le_max_left _ _) le_rfl)

end TwoPointCorrelations

end OAI
end U45_29
