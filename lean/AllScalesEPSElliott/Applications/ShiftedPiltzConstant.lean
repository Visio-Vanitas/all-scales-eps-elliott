import AllScalesEPSElliott.Applications.PiltzConstant
import AllScalesEPSElliott.Applications.FixedBadPrimeSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Local probability constant `cPiltzShiftAP k h l b` for the shifted `k`-fold Piltz divisor
equation `d_k(n) = d_k(n + h)` on an arithmetic progression `n ≡ b [ZMOD l]` (`k ≥ 2`, `h ≥ 1`, `l ≥ 1`).

Establishes:
1. Exact splitting of `d_k(smoothPart w n)` into `badPiltzProd k l h a * d_k(smoothPartOn (shiftedPrimes w l h) n)`.
2. Summability and exact total weight `∑' ac, badProfileWeight l h b ac.1 ac.2 = 1 / l`.
3. Conditional constant `cPiltzCond k l h a c` with truncation error `≤ 2 / w` and jump-law identification.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical

noncomputable section

/-- Local `d_k` product over the fixed bad primes `badPrimes l h` with exponent profile `a`. -/
def badPiltzProd (k l h : ℕ) (a : badPrimes l h → ℕ) : ℕ :=
  ∏ p : badPrimes l h, Nat.choose (a p + k - 1) (k - 1)

theorem badPiltzProd_pos {k l h : ℕ} (hk : 1 ≤ k) (a : badPrimes l h → ℕ) :
    0 < badPiltzProd k l h a :=
  Finset.prod_pos fun _ _ => Nat.choose_pos (by omega)

/-- Finite product of local `d_k(p^e)` values on good primes `p ∈ shiftedPrimes w l h`. -/
def piltzGoodProduct (k l h w : ℕ) (u : ℕ → ↑unitInterval) (reflected : Bool) : ℕ :=
  ∏ p ∈ shiftedPrimes w l h,
    Nat.choose (valuationQuantile p (if reflected then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)

theorem piltzGoodProduct_pos {k l h w : ℕ} (hk : 1 ≤ k) (u : ℕ → ↑unitInterval) (b : Bool) :
    0 < piltzGoodProduct k l h w u b :=
  Finset.prod_pos fun _ _ => Nat.choose_pos (by omega)

/-- Truncated conditional probability of `k`-core match given `Q`-profile `(a, c)`. -/
def cPiltzCondCut (k l h w : ℕ) (a c : badPrimes l h → ℕ) : ℝ :=
  tauProductLaw.real {u |
    kCore k (badPiltzProd k l h a * piltzGoodProduct k l h w u false) =
    kCore k (badPiltzProd k l h c * piltzGoodProduct k l h w u true)}

/-- Conditional limiting probability of `k`-core match given `Q`-profile `(a, c)`. -/
def cPiltzCond (k l h : ℕ) (a c : badPrimes l h → ℕ) : ℝ :=
  tauProductLaw.real {u | ∃ w₀ : ℕ, ∀ w ≥ w₀,
    kCore k (badPiltzProd k l h a * piltzGoodProduct k l h w u false) =
    kCore k (badPiltzProd k l h c * piltzGoodProduct k l h w u true)}

/-- Exact limiting constant `c_{d_k}(h; l, b)` for `d_k(n) = d_k(n + h)` on `n ≡ b [ZMOD l]`. -/
def cPiltzShiftAP (k h l : ℕ) (b : ℤ) : ℝ :=
  (l : ℝ) * ∑' ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ),
    badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2

theorem smoothPartOn_pos' (P : Finset ℕ) (n : ℕ) : 0 < smoothPartOn P n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos _

/-- Smooth-part splitting into `badPrimes l h` and `shiftedPrimes w l h` once `l * h ≤ w`. -/
theorem smoothPart_eq_bad_mul_good {w l h m : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (hw : l * h ≤ w) (hm : m ≠ 0) :
    smoothPart w m = smoothPartOn (badPrimes l h) m * smoothPartOn (shiftedPrimes w l h) m ∧
    (smoothPartOn (badPrimes l h) m).Coprime (smoothPartOn (shiftedPrimes w l h) m) := by
  have hdisj : Disjoint (badPrimes l h) (shiftedPrimes w l h) :=
    Finset.disjoint_left.mpr fun _ hp1 hp2 => (mem_filter.mp hp2).2 (Nat.dvd_of_mem_primeFactors hp1)
  have hunion : Nat.primesLE w = badPrimes l h ∪ shiftedPrimes w l h := by
    ext p; simp only [Finset.mem_union, badPrimes, shiftedPrimes, Finset.mem_filter,
      Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpw, hpr⟩
      by_cases hd : p ∣ l * h
      · exact Or.inl ⟨hpr, hd, (Nat.mul_pos hl hh).ne'⟩
      · exact Or.inr ⟨⟨hpw, hpr⟩, hd⟩
    · rintro (⟨hpr, hd, _⟩ | ⟨⟨hpw, hpr⟩, _⟩)
      · exact ⟨(Nat.le_of_dvd (Nat.mul_pos hl hh) hd).trans hw, hpr⟩
      · exact ⟨hpw, hpr⟩
  have hsp : smoothPart w m = smoothPartOn (Nat.primesLE w) m := by
    unfold smoothPart smoothPartOn
    apply Finset.prod_congr _ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_inter, Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpr, hd, hm'⟩, hpw⟩; exact ⟨⟨hpr, hd, hm'⟩, hpw, hpr⟩
    · rintro ⟨⟨hpr, hd, hm'⟩, hpw, _⟩; exact ⟨⟨hpr, hd, hm'⟩, hpw⟩
  refine ⟨?_, ?_⟩
  · rw [hsp, hunion]; unfold smoothPartOn
    rw [Finset.inter_union_distrib_left]
    exact Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.disjoint_left.mp hdisj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
  · rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hpr, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp (by rwa [Nat.coprime_iff_gcd_eq_one])
    have hp_b : p ∈ badPrimes l h := by
      have hpos : 0 < (smoothPartOn (badPrimes l h) m).factorization p :=
        (hpr.pow_dvd_iff_le_factorization (smoothPartOn_pos' _ _).ne').mp (by simpa using hp1)
      rw [smoothPartOn_factorization hm] at hpos
      by_contra hnb; simp [hnb] at hpos
    have hp_g : p ∈ shiftedPrimes w l h := by
      have hpos : 0 < (smoothPartOn (shiftedPrimes w l h) m).factorization p :=
        (hpr.pow_dvd_iff_le_factorization (smoothPartOn_pos' _ _).ne').mp (by simpa using hp2)
      rw [smoothPartOn_factorization hm] at hpos
      by_contra hng; simp [hng] at hpos
    exact Finset.disjoint_left.mp hdisj hp_b hp_g

theorem piltzDivisor_smoothPartOn_bad {k l h m : ℕ} (hm : m ≠ 0) (a : badPrimes l h → ℕ)
    (ha : ∀ p : badPrimes l h, m.factorization (p : ℕ) = a p) :
    piltzDivisor k (smoothPartOn (badPrimes l h) m) = badPiltzProd k l h a := by
  have hpos := smoothPartOn_pos' (badPrimes l h) m
  rw [piltzDivisor, ite_eq_right hpos.ne']
  have hsub : (smoothPartOn (badPrimes l h) m).primeFactors ⊆ badPrimes l h := by
    intro q hq
    have hq0 : (smoothPartOn (badPrimes l h) m).factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [smoothPartOn_factorization hm] at hq0
    by_contra hnot; simp [hnot] at hq0
  rw [Finset.prod_subset hsub (fun q _ hnot => by
    have h0 : (smoothPartOn (badPrimes l h) m).factorization q = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0])]
  rw [badPiltzProd, ← Finset.prod_coe_sort (badPrimes l h)]
  apply Finset.prod_congr rfl; intro p _
  rw [smoothPartOn_factorization hm, ite_eq_left p.2, ha p]

theorem piltzDivisor_smooth_bad_good {k w l h m : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (hw : l * h ≤ w)
    (hm : m ≠ 0) (a : badPrimes l h → ℕ) (ha : ∀ p : badPrimes l h, m.factorization (p : ℕ) = a p) :
    piltzDivisor k (smoothPart w m) =
      badPiltzProd k l h a * piltzDivisor k (smoothPartOn (shiftedPrimes w l h) m) := by
  obtain ⟨hmul, hcop⟩ := smoothPart_eq_bad_mul_good hl hh hw hm
  rw [hmul, piltzDivisor_mul_of_coprime (smoothPartOn_pos' _ _).ne' (smoothPartOn_pos' _ _).ne' hcop,
    piltzDivisor_smoothPartOn_bad hm a ha]

/-! ### Exact summability and mass of `badProfileWeight` -/

private theorem finset_subset_badProfiles (l h : ℕ)
    (F : Finset ((badPrimes l h → ℕ) × (badPrimes l h → ℕ))) :
    ∃ T : ℕ, 1 ≤ T ∧ F ⊆ badProfiles l h T := by
  let T : ℕ := 1 + F.sup fun ac => Finset.univ.sup fun p : badPrimes l h => (p : ℕ) ^ max (ac.1 p) (ac.2 p)
  refine ⟨T, by omega, fun ac hac => ?_⟩
  simp only [badProfiles, Finset.mem_product, badExps, Fintype.mem_piFinset, Finset.mem_Iic]
  have hle (p : badPrimes l h) : (p : ℕ) ^ max (ac.1 p) (ac.2 p) ≤ T := by
    have h1 : (p : ℕ) ^ max (ac.1 p) (ac.2 p) ≤
        Finset.univ.sup (fun q : badPrimes l h => (q : ℕ) ^ max (ac.1 q) (ac.2 q)) :=
      Finset.le_sup (f := fun q : badPrimes l h => (q : ℕ) ^ max (ac.1 q) (ac.2 q)) (mem_univ p)
    have h2 := Finset.le_sup (f := fun ac' : (badPrimes l h → ℕ) × (badPrimes l h → ℕ) =>
      Finset.univ.sup fun q : badPrimes l h => (q : ℕ) ^ max (ac'.1 q) (ac'.2 q)) hac
    omega
  exact ⟨fun p => Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors p.2).one_lt
      ((Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.2).pos (le_max_left ..)).trans (hle p)),
    fun p => Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors p.2).one_lt
      ((Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.2).pos (le_max_right ..)).trans (hle p))⟩

theorem summable_badProfileWeight {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (b : ℤ) :
    Summable (fun ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ) => badProfileWeight l h b ac.1 ac.2) := by
  refine summable_of_sum_le (fun _ => badProfileWeight_nonneg ..) (c := (1 : ℝ) / l) fun F => ?_
  obtain ⟨T, hT1, hsub⟩ := finset_subset_badProfiles l h F
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ac => badProfileWeight l h b ac.1 ac.2)
    hsub fun _ _ _ => badProfileWeight_nonneg ..
  linarith only [h1, (sum_badProfileWeight_bounds hl hh hT1 b).1]

theorem tsum_badProfileWeight {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (b : ℤ) :
    (∑' ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ), badProfileWeight l h b ac.1 ac.2) = (1 : ℝ) / l := by
  have hs := summable_badProfileWeight hl hh b
  apply le_antisymm
  · refine hs.tsum_le_of_sum_le fun F => ?_
    obtain ⟨T, hT1, hsub⟩ := finset_subset_badProfiles l h F
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ac => badProfileWeight l h b ac.1 ac.2)
      hsub fun _ _ _ => badProfileWeight_nonneg ..
    linarith only [h1, (sum_badProfileWeight_bounds hl hh hT1 b).1]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let T : ℕ := ⌈4 * ((badPrimes l h).card : ℝ) / ε⌉₊ + 1
    have hT1 : 1 ≤ T := by omega
    have hTgt : 4 * ((badPrimes l h).card : ℝ) / ε < (T : ℝ) := by
      have := Nat.le_ceil (4 * ((badPrimes l h).card : ℝ) / ε); push_cast [T]; linarith
    have htail : 4 * ((badPrimes l h).card : ℝ) / (T : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < T)]
      have h1 := (div_lt_iff₀ hε).mp hTgt; linarith
    have hbd := (sum_badProfileWeight_bounds hl hh hT1 b).2
    have hsum := hs.sum_le_tsum (badProfiles l h T) fun _ _ => badProfileWeight_nonneg ..
    linarith only [htail, hbd, hsum]

theorem cPiltzCond_nonneg (k l h : ℕ) (a c : badPrimes l h → ℕ) : 0 ≤ cPiltzCond k l h a c :=
  measureReal_nonneg

theorem cPiltzCond_le_one (k l h : ℕ) (a c : badPrimes l h → ℕ) : cPiltzCond k l h a c ≤ 1 := by
  rw [cPiltzCond, ← probReal_univ (μ := tauProductLaw)]
  exact measureReal_mono (Set.subset_univ _)

theorem summable_badProfileWeight_mul_cPiltzCond {k l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (b : ℤ) :
    Summable (fun ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ) =>
      badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) :=
  (summable_badProfileWeight hl hh b).of_nonneg_of_le
    (fun _ => mul_nonneg (badProfileWeight_nonneg ..) (cPiltzCond_nonneg ..))
    (fun _ => mul_le_of_le_one_right (badProfileWeight_nonneg ..) (cPiltzCond_le_one ..))

theorem cPiltzShiftAP_trunc_bound {k h l T : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) (hT : 1 ≤ T) (b : ℤ) :
    0 ≤ cPiltzShiftAP k h l b / (l : ℝ) -
        ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2 ∧
    cPiltzShiftAP k h l b / (l : ℝ) -
        ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2 ≤
      4 * ((badPrimes l h).card : ℝ) / (T : ℝ) := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have hdiv : cPiltzShiftAP k h l b / (l : ℝ) =
      ∑' ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ),
        badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2 := by
    unfold cPiltzShiftAP; field_simp [hl0]
  rw [hdiv]
  let P := (badPrimes l h → ℕ) × (badPrimes l h → ℕ)
  let sC : Set P := ((badProfiles l h T : Set P))ᶜ
  have hs1 := summable_badProfileWeight_mul_cPiltzCond (k := k) hl hh b
  have hs0 := summable_badProfileWeight hl hh b
  rw [← hs1.sum_add_tsum_compl (s := badProfiles l h T), add_sub_cancel_left]
  refine ⟨tsum_nonneg fun x => mul_nonneg (badProfileWeight_nonneg ..) (cPiltzCond_nonneg ..), ?_⟩
  have hle : (∑' x : sC, badProfileWeight l h b x.1.1 x.1.2 * cPiltzCond k l h x.1.1 x.1.2) ≤
      ∑' x : sC, badProfileWeight l h b x.1.1 x.1.2 :=
    (hs1.subtype (· ∈ sC)).tsum_le_tsum (fun x => mul_le_of_le_one_right (badProfileWeight_nonneg ..) (cPiltzCond_le_one ..)) (hs0.subtype (· ∈ sC))
  have hcompl : (∑' x : sC, badProfileWeight l h b x.1.1 x.1.2) =
      (1 : ℝ) / l - ∑ ac ∈ badProfiles l h T, badProfileWeight l h b ac.1 ac.2 := by
    have h := hs0.sum_add_tsum_compl (s := badProfiles l h T)
    rw [tsum_badProfileWeight hl hh b] at h; linarith only [h]
  exact hle.trans (hcompl.le.trans (sum_badProfileWeight_bounds hl hh hT b).2)

/-! ### Conditional constant truncation and jump-law identification -/

private def extremeS (p : ℕ) : Set (ℕ → ↑unitInterval) :=
  {u | 2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))}

private def badAfterS (w : ℕ) : Set (ℕ → ↑unitInterval) := ⋃ j : ℕ, extremeS (w + j + 1)

private theorem extremeS_measure {p : ℕ} (hp : 1 < p) :
    tauProductLaw (extremeS p) ≤ ENNReal.ofReal (2 / (p : ℝ) ^ 2) := by
  let bnd : ↑unitInterval := ⟨((p : ℝ) ^ 2)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.le))⟩
  let s := Set.Ioc (0 : ↑unitInterval) bnd
  have he : MeasurePreserving (fun u : ℕ → ↑unitInterval => u p) tauProductLaw volume :=
    measurePreserving_eval_infinitePi _ _
  have hse := unitInterval.measurePreserving_symm.comp he
  have hset : extremeS p = (fun u => u p) ⁻¹' s ∪ (unitInterval.symm ∘ fun u => u p) ⁻¹' s := by
    have hh := valuationQuantile_tail (p := p) (j := 2) hp (by decide)
    ext u; change (2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))) ↔ _
    change _ ↔ u p ∈ s ∨ unitInterval.symm (u p) ∈ s
    have hs_eq : s = {v : ↑unitInterval | 2 ≤ valuationQuantile p v} := hh.symm
    rw [hs_eq]; rfl
  rw [hset]; refine (measure_union_le _ _).trans ?_
  rw [he.measure_preimage measurableSet_Ioc.nullMeasurableSet,
    hse.measure_preimage measurableSet_Ioc.nullMeasurableSet]
  change volume (Set.Ioc (0 : ↑unitInterval) bnd) + volume (Set.Ioc (0 : ↑unitInterval) bnd) ≤ _
  rw [unitInterval.volume_Ioc]
  change ENNReal.ofReal (((p : ℝ) ^ 2)⁻¹ - 0) + ENNReal.ofReal (((p : ℝ) ^ 2)⁻¹ - 0) ≤ _
  rw [sub_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

private theorem badAfterS_measure {w : ℕ} (hw : 0 < w) :
    tauProductLaw.real (badAfterS w) ≤ 2 / (w : ℝ) := by
  have hle : tauProductLaw (badAfterS w) ≤ ENNReal.ofReal (2 / (w : ℝ)) := by
    apply (measure_iUnion_le _).trans; apply ENNReal.tsum_le_of_sum_range_le; intro n
    apply (sum_le_sum fun i _ => extremeS_measure (p := w + i + 1) (by omega)).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]; apply ENNReal.ofReal_le_ofReal
    have hp (N : ℕ) : (∑ i ∈ range N, 2 / ((w + i + 1 : ℕ) : ℝ) ^ 2) ≤ 2 / (w : ℝ) - 2 / ((w + N : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]; apply (add_le_add_left ih _).trans
        have hwN : 0 < ((w + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < w + N by omega)
        push_cast at *; field_simp; nlinarith only [sq_nonneg ((w : ℝ) + N), hwN]
    exact (hp n).trans (sub_le_self _ (by positivity))
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by rw [ENNReal.toReal_ofReal (by positivity)])

private theorem piltzGood_kCore_stable {k l h w m : ℕ} (hk : 2 ≤ k) (hwm : w ≤ m)
    {u : ℕ → ↑unitInterval} (hu : u ∉ badAfterS w) (C : ℕ) (hC : C ≠ 0) (b : Bool) :
    kCore k (C * piltzGoodProduct k l h m u b) = kCore k (C * piltzGoodProduct k l h w u b) := by
  have hsub : shiftedPrimes w l h ⊆ shiftedPrimes m l h := by
    intro p hp; obtain ⟨hpw, hnd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono hwm hpw, hnd⟩
  have hsplit : piltzGoodProduct k l h m u b =
      (∏ p ∈ shiftedPrimes m l h \ shiftedPrimes w l h,
        Nat.choose (valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)) *
      piltzGoodProduct k l h w u b := by
    unfold piltzGoodProduct; rw [← Finset.prod_sdiff hsub]
  have hpow : ∃ e : ℕ, (∏ p ∈ shiftedPrimes m l h \ shiftedPrimes w l h,
      Nat.choose (valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ)) + k - 1) (k - 1)) = k ^ e := by
    let F (p : ℕ) : ℕ := valuationQuantile p (if b then 1 - (u p : ℝ) else (u p : ℝ))
    refine ⟨∑ p ∈ shiftedPrimes m l h \ shiftedPrimes w l h, F p, ?_⟩
    rw [← Finset.prod_pow_eq_pow_sum]; apply prod_congr rfl; intro p hp
    have hpm := (mem_sdiff.mp hp).1; have hnw := (mem_sdiff.mp hp).2
    have hpw : w < p := by
      by_contra! hle; exact hnw (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE (mem_filter.mp hpm).1⟩, (mem_filter.mp hpm).2⟩)
    obtain ⟨i, hpi⟩ : ∃ i, p = w + i + 1 := ⟨p - w - 1, by omega⟩
    have hnot : u ∉ extremeS p := by rw [hpi]; exact fun he => hu (Set.mem_iUnion.mpr ⟨i, he⟩)
    have hv : F p ≤ 1 := by
      dsimp only [F]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact Nat.lt_succ_iff.mp (by change ¬(2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))) at hnot; omega)
    change (F p + k - 1).choose (k - 1) = k ^ F p
    generalize F p = j at hv ⊢
    interval_cases j
    · simp
    · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1),
          show k - (k - 1) = 1 by omega, Nat.choose_one_right]
  obtain ⟨e, he⟩ := hpow
  rw [hsplit, he, ← mul_assoc, mul_comm C (k ^ e), mul_assoc]
  exact (kCore_mul_pow hk (mul_ne_zero hC (piltzGoodProduct_pos (by omega) u b).ne')).1

theorem cPiltzCond_truncation_error {k l h w : ℕ} (hk : 2 ≤ k) (hw : 0 < w)
    (a c : badPrimes l h → ℕ) :
    |cPiltzCond k l h a c - cPiltzCondCut k l h w a c| ≤ 2 / (w : ℝ) := by
  let A := {u : ℕ → ↑unitInterval | ∃ w₀ : ℕ, ∀ m ≥ w₀,
    kCore k (badPiltzProd k l h a * piltzGoodProduct k l h m u false) =
    kCore k (badPiltzProd k l h c * piltzGoodProduct k l h m u true)}
  let B := {u : ℕ → ↑unitInterval |
    kCore k (badPiltzProd k l h a * piltzGoodProduct k l h w u false) =
    kCore k (badPiltzProd k l h c * piltzGoodProduct k l h w u true)}
  have ha0 := (badPiltzProd_pos (by omega : 1 ≤ k) a).ne'
  have hc0 := (badPiltzProd_pos (by omega : 1 ≤ k) c).ne'
  have h1 : A \ B ⊆ badAfterS w := by
    intro u ⟨⟨w₀, hw₀⟩, hnot⟩; by_contra hu
    have hst := hw₀ (max w w₀) (le_max_right _ _)
    rw [piltzGood_kCore_stable hk (le_max_left _ _) hu _ ha0 false,
      piltzGood_kCore_stable hk (le_max_left _ _) hu _ hc0 true] at hst
    exact hnot hst
  have h2 : B \ A ⊆ badAfterS w := by
    intro u ⟨hB, hnot⟩; by_contra hu; apply hnot; refine ⟨w, fun m hm => ?_⟩
    rw [piltzGood_kCore_stable hk hm hu _ ha0 false, piltzGood_kCore_stable hk hm hu _ hc0 true]; exact hB
  have hbad := badAfterS_measure hw
  have hAB : tauProductLaw.real A - tauProductLaw.real B ≤ tauProductLaw.real (badAfterS w) := by
    have hsub : A ⊆ B ∪ badAfterS w := fun u hu => by by_cases hB : u ∈ B <;> [exact Or.inl hB; exact Or.inr (h1 ⟨hu, hB⟩)]
    linarith [(measureReal_mono (μ := tauProductLaw) hsub).trans (measureReal_union_le B (badAfterS w))]
  have hBA : tauProductLaw.real B - tauProductLaw.real A ≤ tauProductLaw.real (badAfterS w) := by
    have hsub : B ⊆ A ∪ badAfterS w := fun u hu => by by_cases hA : u ∈ A <;> [exact Or.inl hA; exact Or.inr (h2 ⟨hu, hA⟩)]
    linarith [(measureReal_mono (μ := tauProductLaw) hsub).trans (measureReal_union_le A (badAfterS w))]
  rw [cPiltzCond, cPiltzCondCut, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Measurable event in the signed jump model on `shiftedPrimes w l h` matching `k`-cores for `(a, c)`. -/
def piltzCondEvent (k l h w : ℕ) (a c : badPrimes l h → ℕ) : Set (shiftedPrimes w l h → ℤ) :=
  {x | kCore k (badPiltzProd k l h a * ∏ p : shiftedPrimes w l h, Nat.choose ((-x p).toNat + k - 1) (k - 1)) =
       kCore k (badPiltzProd k l h c * ∏ p : shiftedPrimes w l h, Nat.choose ((x p).toNat + k - 1) (k - 1))}

theorem cPiltzCondCut_eq_jumpLaw (k l h w : ℕ) (a c : badPrimes l h → ℕ) :
    cPiltzCondCut k l h w a c =
      (independentJumpLaw .total (fun p : shiftedPrimes w l h => (p : ℕ))).real (piltzCondEvent k l h w a c) := by
  let S := shiftedPrimes w l h
  let f (u : ℕ → ↑unitInterval) (p : S) := quantileJump p (u p)
  let μ := independentJumpLaw .total (fun p : S => (p : ℕ))
  have hp (p : S) : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primesLE (mem_filter.mp p.2).1
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le))
  have hres : MeasurePreserving S.restrict tauProductLaw (Measure.pi (fun _ : S => (volume : Measure ↑unitInterval))) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict ..⟩
  have hmap : MeasurePreserving f tauProductLaw μ :=
    (measurePreserving_pi (fun _ : S => (volume : Measure ↑unitInterval))
      (fun p : S => jumpLaw .total ((p : ℕ) : ℝ)⁻¹) (fun p => quantileJump_measurePreserving (hp p))).comp hres
  have hdisj (p : S) : ∀ᵐ u : ↑unitInterval, valuationQuantile p u = 0 ∨ valuationQuantile p (1 - (u : ℝ)) = 0 := by
    let mid : ↑unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    filter_upwards [(volume : Measure ↑unitInterval).ae_ne mid] with u hu
    by_contra! hb
    have bnd (x : ↑unitInterval) (hx : valuationQuantile p x ≠ 0) : (x : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ := by
      have he : x ∈ {v : ↑unitInterval | 1 ≤ valuationQuantile p v} := Nat.pos_of_ne_zero hx
      rw [valuationQuantile_tail (hp p).one_lt (by decide)] at he
      have h' : (x : ℝ) ≤ (((p : ℕ) : ℝ) ^ 1)⁻¹ := he.2
      simpa only [pow_one] using h'
    have h1 := bnd u hb.1; have h2 := bnd (unitInterval.symm u) hb.2
    change 1 - (u : ℝ) ≤ ((p : ℕ) : ℝ)⁻¹ at h2
    have hhalf : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le)
    apply hu; apply Subtype.ext; change (u : ℝ) = 1 / 2; linarith
  have ha : ∀ᵐ u ∂tauProductLaw, ∀ p : S, valuationQuantile p (u p) = 0 ∨ valuationQuantile p (1 - (u p : ℝ)) = 0 :=
    ae_all_iff.mpr fun p =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval)) (p : ℕ)).quasiMeasurePreserving.ae (hdisj p)
  have hset : {u | kCore k (badPiltzProd k l h a * piltzGoodProduct k l h w u false) =
        kCore k (badPiltzProd k l h c * piltzGoodProduct k l h w u true)} =ᵐ[tauProductLaw]
      f ⁻¹' piltzCondEvent k l h w a c := by
    filter_upwards [ha] with u hu
    have hpt (p : S) : (-f u p).toNat = valuationQuantile p (u p) ∧ (f u p).toNat = valuationQuantile p (1 - (u p : ℝ)) := by
      have hq_def : f u p = (valuationQuantile (p : ℕ) (1 - (u p : ℝ)) : ℤ) - (valuationQuantile (p : ℕ) (u p) : ℤ) := rfl
      rw [hq_def]; rcases hu p with h0 | h0 <;> simp [h0]
    simp only [Set.mem_preimage, piltzCondEvent, piltzGoodProduct, Bool.false_eq_true, ↓reduceIte]
    have hL : (∏ p : S, Nat.choose ((-f u p).toNat + k - 1) (k - 1)) =
        ∏ p ∈ S, Nat.choose (valuationQuantile p (u p) + k - 1) (k - 1) := by
      rw [← Finset.prod_coe_sort S]; exact prod_congr rfl fun p _ => by rw [(hpt p).1]
    have hR : (∏ p : S, Nat.choose ((f u p).toNat + k - 1) (k - 1)) =
        ∏ p ∈ S, Nat.choose (valuationQuantile p (1 - (u p : ℝ)) + k - 1) (k - 1) := by
      rw [← Finset.prod_coe_sort S]; exact prod_congr rfl fun p _ => by rw [(hpt p).2]
    change (kCore k (badPiltzProd k l h a * ∏ x ∈ S, (valuationQuantile x (u x) + k - 1).choose (k - 1)) =
        kCore k (badPiltzProd k l h c * ∏ x ∈ S, (valuationQuantile x (1 - (u x : ℝ)) + k - 1).choose (k - 1))) ↔
      (kCore k (badPiltzProd k l h a * ∏ p : S, ((-f u p).toNat + k - 1).choose (k - 1)) =
        kCore k (badPiltzProd k l h c * ∏ p : S, ((f u p).toNat + k - 1).choose (k - 1)))
    rw [hL, hR]
  rw [cPiltzCondCut, measureReal_congr hset, Measure.real,
    hmap.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]; rfl

end
end AllScalesEPSElliott
