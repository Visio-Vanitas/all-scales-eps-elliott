import AllScalesEPSElliott.Applications.ShiftedPiltzPositivityHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Unconditional strict bounds `0 < cPiltzShiftAP k h l b < 1` for EVERY integer `k ≥ 2`,
shift `h ≥ 1`, modulus `l ≥ 1`, and residue `b : ℤ`.
-/

namespace AllScalesEPSElliott

open MeasureTheory Real Finset
open scoped Classical

noncomputable section

theorem cPiltzCond_pos {k l h : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (a c : badPrimes l h → ℕ) : 0 < cPiltzCond k l h a c := by
  let Q := badPrimes l h
  let m := Q.card
  let eQ : Q ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe Q)
  let B := max (l * h) 3
  have hB_lh : l * h ≤ B := le_max_left ..
  have hB_3 : 3 ≤ B := le_max_right ..
  let qL (p : Q) : ℕ := freshPrime B (eQ p).1
  let qR (p : Q) : ℕ := freshPrime B (m + (eQ p).1)
  have hqL_gt (p : Q) : B < qL p := (freshPrime_prime B (eQ p).1).2
  have hqR_gt (p : Q) : B < qR p := (freshPrime_prime B (m + (eQ p).1)).2
  have hqL_3 (p : Q) : 3 ≤ qL p := by have := hqL_gt p; omega
  have hqR_3 (p : Q) : 3 ≤ qR p := by have := hqR_gt p; omega
  have hqL_mem (p : Q) {W : ℕ} (hW : freshPrime B (2 * m) ≤ W) : qL p ∈ shiftedPrimes W l h := by
    have hpr := (freshPrime_prime B (eQ p).1).1
    have hgt := hqL_gt p
    have hle : qL p ≤ W := (freshPrime_strictMono B |>.monotone (by have := (eQ p).2; omega)).trans hW
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hpr⟩, fun hd => ?_⟩
    have := Nat.le_of_dvd (Nat.mul_pos hl hh) hd; omega
  have hqR_mem (p : Q) {W : ℕ} (hW : freshPrime B (2 * m) ≤ W) : qR p ∈ shiftedPrimes W l h := by
    have hpr := (freshPrime_prime B (m + (eQ p).1)).1
    have hgt := hqR_gt p
    have hle : qR p ≤ W := (freshPrime_strictMono B |>.monotone (by have := (eQ p).2; omega)).trans hW
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hpr⟩, fun hd => ?_⟩
    have := Nat.le_of_dvd (Nat.mul_pos hl hh) hd; omega
  have hqL_inj : Function.Injective qL := fun p₁ p₂ h => eQ.injective (Fin.ext (freshPrime_strictMono B |>.injective h))
  have hqR_inj : Function.Injective qR := fun p₁ p₂ h => eQ.injective (Fin.ext (by
    have := freshPrime_strictMono B |>.injective h; omega))
  have hqLR_ne (p₁ p₂ : Q) : qL p₁ ≠ qR p₂ := fun h => by
    have := freshPrime_strictMono B |>.injective h; have := (eQ p₁).2; omega
  let FL : Finset ℕ := Finset.univ.image qL
  let FR : Finset ℕ := Finset.univ.image qR
  let Fspec : Finset ℕ := FL ∪ FR
  let box (q : ℕ) : Set ↑unitInterval :=
    if h1 : ∃ p : Q, qL p = q then exactValSet q (a (Classical.choose h1)) true
    else if h2 : ∃ p : Q, qR p = q then exactValSet q (c (Classical.choose h2)) false
    else neutralS q
  have hbox_spec (q : ℕ) (hq : 2 ≤ q) : MeasurableSet (box q) ∧
      (q ∈ Fspec → 0 < (volume : Measure ↑unitInterval).real (box q)) ∧
      (q ∉ Fspec → (volume : Measure ↑unitInterval).real (box q) = 1 - 2 / (q : ℝ) ^ 2) := by
    by_cases h1 : ∃ p : Q, qL p = q
    · have hq3 : 3 ≤ q := by obtain ⟨p, rfl⟩ := h1; exact hqL_3 p
      have hsp := exactValSet_spec hq3 true (e := a (Classical.choose h1))
      have hmem : q ∈ Fspec := mem_union_left _ (mem_image.mpr ⟨Classical.choose h1, mem_univ _, Classical.choose_spec h1⟩)
      exact ⟨by unfold box; rw [dite_eq_left h1]; exact hsp.1,
        fun _ => by unfold box; rw [dite_eq_left h1]; exact hsp.2.1, fun hnot => (hnot hmem).elim⟩
    · by_cases h2 : ∃ p : Q, qR p = q
      · have hq3 : 3 ≤ q := by obtain ⟨p, rfl⟩ := h2; exact hqR_3 p
        have hsp := exactValSet_spec hq3 false (e := c (Classical.choose h2))
        have hmem : q ∈ Fspec := mem_union_right _ (mem_image.mpr ⟨Classical.choose h2, mem_univ _, Classical.choose_spec h2⟩)
        exact ⟨by unfold box; rw [dite_eq_right h1, dite_eq_left h2]; exact hsp.1,
          fun _ => by unfold box; rw [dite_eq_right h1, dite_eq_left h2]; exact hsp.2.1, fun hnot => (hnot hmem).elim⟩
      · have hnot : q ∉ Fspec := fun hm => by
          rcases mem_union.mp hm with hm1 | hm2
          · obtain ⟨p, _, hp⟩ := mem_image.mp hm1; exact h1 ⟨p, hp⟩
          · obtain ⟨p, _, hp⟩ := mem_image.mp hm2; exact h2 ⟨p, hp⟩
        exact ⟨by unfold box; rw [dite_eq_right h1, dite_eq_right h2]; exact measurable_subtype_coe measurableSet_Ioo,
          fun hm => (hnot hm).elim, fun _ => by unfold box; rw [dite_eq_right h1, dite_eq_right h2]; exact neutralS_vol hq⟩
  let c₀ : ℝ := (1 / 6 : ℝ) * ∏ q ∈ Fspec, (volume : Measure ↑unitInterval).real (box q)
  have hc0 : 0 < c₀ := by
    apply mul_pos (by norm_num) (Finset.prod_pos fun q hq => (hbox_spec q ?_).2.1 hq)
    rcases mem_union.mp hq with hm | hm <;> obtain ⟨p, _, rfl⟩ := mem_image.mp hm
    · exact (freshPrime_prime B (eQ p).1).1.two_le
    · exact (freshPrime_prime B (m + (eQ p).1)).1.two_le
  let W : ℕ := max (freshPrime B (2 * m)) (⌈4 / c₀⌉₊ + 1)
  have hWpos : 0 < W := by omega
  have hWbig : freshPrime B (2 * m) ≤ W := le_max_left ..
  have hFsub : Fspec ⊆ shiftedPrimes W l h := fun q hq => by
    rcases mem_union.mp hq with hm | hm <;> obtain ⟨p, _, rfl⟩ := mem_image.mp hm
    · exact hqL_mem p hWbig
    · exact hqR_mem p hWbig
  have hbox_sub : Set.pi (shiftedPrimes W l h) box ⊆
      {u | kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
           kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true)} := by
    intro u hu
    have hsplit (b : Bool) : piltzGoodProduct k l h W u b =
        (∏ q ∈ FL, Nat.choose (valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ)) + k - 1) (k - 1)) *
        (∏ q ∈ FR, Nat.choose (valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ)) + k - 1) (k - 1)) *
        (∏ q ∈ shiftedPrimes W l h \ Fspec, Nat.choose (valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ)) + k - 1) (k - 1)) := by
      unfold piltzGoodProduct
      rw [← Finset.prod_sdiff hFsub, mul_comm, Finset.prod_union (Finset.disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨p₁, _, rfl⟩ := mem_image.mp h1; obtain ⟨p₂, _, h2⟩ := mem_image.mp h2; exact hqLR_ne p₁ p₂ h2.symm)]
    have hFL_f : (∏ q ∈ FL, Nat.choose (valuationQuantile q (u q) + k - 1) (k - 1)) = 1 := by
      apply Finset.prod_eq_one; intro q hq; obtain ⟨p, _, rfl⟩ := mem_image.mp hq
      have h1 : ∃ p' : Q, qL p' = qL p := ⟨p, rfl⟩
      have hv : u (qL p) ∈ exactValSet (qL p) (a (Classical.choose h1)) true := by
        have := hu (qL p) (hqL_mem p hWbig); unfold box at this; rwa [dite_eq_left h1] at this
      have h0 := (exactValSet_spec (hqL_3 p) true).2.2 _ hv
      simp only [↓reduceIte] at h0; rw [h0.2]; simp
    have hFL_t : (∏ q ∈ FL, Nat.choose (valuationQuantile q (1 - (u q : ℝ)) + k - 1) (k - 1)) = badPiltzProd k l h a := by
      rw [Finset.prod_image (fun p₁ _ p₂ _ h => hqL_inj h)]; unfold badPiltzProd
      apply Finset.prod_congr rfl; intro p _
      have h1 : ∃ p' : Q, qL p' = qL p := ⟨p, rfl⟩
      have hch : Classical.choose h1 = p := hqL_inj (Classical.choose_spec h1)
      have hv : u (qL p) ∈ exactValSet (qL p) (a p) true := by
        have := hu (qL p) (hqL_mem p hWbig); unfold box at this; rwa [dite_eq_left h1, hch] at this
      have h0 := (exactValSet_spec (hqL_3 p) true).2.2 _ hv
      simp only [↓reduceIte] at h0; rw [h0.1]
    have hFR_t : (∏ q ∈ FR, Nat.choose (valuationQuantile q (1 - (u q : ℝ)) + k - 1) (k - 1)) = 1 := by
      apply Finset.prod_eq_one; intro q hq; obtain ⟨p, _, rfl⟩ := mem_image.mp hq
      have h1 : ¬∃ p' : Q, qL p' = qR p := fun ⟨p', hp'⟩ => hqLR_ne p' p hp'
      have h2 : ∃ p' : Q, qR p' = qR p := ⟨p, rfl⟩
      have hv : u (qR p) ∈ exactValSet (qR p) (c (Classical.choose h2)) false := by
        have := hu (qR p) (hqR_mem p hWbig); unfold box at this; rwa [dite_eq_right h1, dite_eq_left h2] at this
      have h0 := (exactValSet_spec (hqR_3 p) false).2.2 _ hv
      simp only [Bool.false_eq_true, ↓reduceIte] at h0; rw [h0.2]; simp
    have hFR_f : (∏ q ∈ FR, Nat.choose (valuationQuantile q (u q) + k - 1) (k - 1)) = badPiltzProd k l h c := by
      rw [Finset.prod_image (fun p₁ _ p₂ _ h => hqR_inj h)]; unfold badPiltzProd
      apply Finset.prod_congr rfl; intro p _
      have h1 : ¬∃ p' : Q, qL p' = qR p := fun ⟨p', hp'⟩ => hqLR_ne p' p hp'
      have h2 : ∃ p' : Q, qR p' = qR p := ⟨p, rfl⟩
      have hch : Classical.choose h2 = p := hqR_inj (Classical.choose_spec h2)
      have hv : u (qR p) ∈ exactValSet (qR p) (c p) false := by
        have := hu (qR p) (hqR_mem p hWbig); unfold box at this; rwa [dite_eq_right h1, dite_eq_left h2, hch] at this
      have h0 := (exactValSet_spec (hqR_3 p) false).2.2 _ hv
      simp only [Bool.false_eq_true, ↓reduceIte] at h0; rw [h0.1]
    have hrest (b : Bool) : ∃ e : ℕ, (∏ q ∈ shiftedPrimes W l h \ Fspec,
        Nat.choose (valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ)) + k - 1) (k - 1)) = k ^ e := by
      let F (q : ℕ) := valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ))
      refine ⟨∑ q ∈ shiftedPrimes W l h \ Fspec, F q, ?_⟩
      rw [← Finset.prod_pow_eq_pow_sum]; apply prod_congr rfl; intro q hq
      obtain ⟨hqW, hqnF⟩ := mem_sdiff.mp hq
      have h1 : ¬∃ p : Q, qL p = q := fun ⟨p, hp⟩ => hqnF (mem_union_left _ (mem_image.mpr ⟨p, mem_univ _, hp⟩))
      have h2 : ¬∃ p : Q, qR p = q := fun ⟨p, hp⟩ => hqnF (mem_union_right _ (mem_image.mpr ⟨p, mem_univ _, hp⟩))
      have hneu : u q ∈ neutralS q := by have := hu q hqW; unfold box at this; rwa [dite_eq_right h1, dite_eq_right h2] at this
      have hv : F q ≤ 1 := neutralS_val (Nat.prime_of_mem_primesLE (mem_filter.mp hqW).1).one_lt hneu b
      change (F q + k - 1).choose (k - 1) = k ^ F q; generalize F q = j at hv ⊢
      interval_cases j
      · simp
      · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1), show k - (k - 1) = 1 by omega, Nat.choose_one_right]
    obtain ⟨ef, hef⟩ := hrest false; obtain ⟨et, het⟩ := hrest true
    show kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
      kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true)
    rw [hsplit false, hsplit true]
    simp only [Bool.false_eq_true, ↓reduceIte] at hef het ⊢
    rw [hFL_f, hFR_f, hFL_t, hFR_t, hef, het, one_mul, mul_one,
      show badPiltzProd k l h a * (badPiltzProd k l h c * k ^ ef) = k ^ ef * (badPiltzProd k l h a * badPiltzProd k l h c) by ring,
      show badPiltzProd k l h c * (badPiltzProd k l h a * k ^ et) = k ^ et * (badPiltzProd k l h a * badPiltzProd k l h c) by ring]
    have hpos := mul_ne_zero (badPiltzProd_pos (by omega : 1 ≤ k) a).ne' (badPiltzProd_pos (by omega : 1 ≤ k) c).ne'
    rw [(kCore_mul_pow hk hpos).1, (kCore_mul_pow hk hpos).1]
  have hvol : c₀ ≤ cPiltzCondCut k l h W a c := by
    refine le_trans ?_ (measureReal_mono (μ := tauProductLaw) hbox_sub)
    have hbm : ∀ q ∈ shiftedPrimes W l h, MeasurableSet (box q) :=
      fun q hq => (hbox_spec q (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).two_le).1
    rw [Measure.real, tauProductLaw, Measure.infinitePi_pi _ hbm, ENNReal.toReal_prod, ← Finset.prod_sdiff hFsub]
    dsimp only [c₀]
    have hrest_eq : (∏ q ∈ shiftedPrimes W l h \ Fspec, (volume (box q)).toReal) =
        ∏ q ∈ shiftedPrimes W l h \ Fspec, (1 - 2 / (q : ℝ) ^ 2) :=
      Finset.prod_congr rfl fun q hq =>
        (hbox_spec q (Nat.prime_of_mem_primesLE (mem_filter.mp (mem_sdiff.mp hq).1).1).two_le).2.2 (mem_sdiff.mp hq).2
    rw [hrest_eq]
    exact mul_le_mul_of_nonneg_right
      (prod_one_sub_two_div_sq_ge fun q hq => (Nat.prime_of_mem_primesLE (mem_filter.mp (mem_sdiff.mp hq).1).1).two_le)
      (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have h2W : 2 / (W : ℝ) < c₀ := by
    have hWgt : 4 / c₀ < (W : ℝ) := by
      have h1 : ⌈4 / c₀⌉₊ + 1 ≤ W := le_max_right ..
      have h2 := Nat.le_ceil (4 / c₀)
      have h3 : (⌈4 / c₀⌉₊ : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < W)]; have := (div_lt_iff₀ hc0).mp hWgt; linarith
  have herr := (abs_le.mp (cPiltzCond_truncation_error hk hWpos a c)).1
  linarith only [hvol, h2W, herr]

theorem cPiltzCond_lt_one {k l h : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (a c : badPrimes l h → ℕ) : cPiltzCond k l h a c < 1 := by
  let B := max (l * h) 3
  have hB_lh : l * h ≤ B := le_max_left ..
  have hB_3 : 3 ≤ B := le_max_right ..
  let q0 := freshPrime B 0
  have ⟨hq0_pr, hq0_gt⟩ := freshPrime_prime B 0
  have hq0_3 : 3 ≤ q0 := by omega
  by_cases hcore : kCore k (badPiltzProd k l h a) = kCore k (badPiltzProd k l h c)
  · let box (q : ℕ) : Set ↑unitInterval := if q = q0 then exactValSet q0 2 false else neutralS q
    have hsp := exactValSet_spec hq0_3 false (e := 2)
    let c₁ : ℝ := (1 / 6 : ℝ) * (volume : Measure ↑unitInterval).real (exactValSet q0 2 false)
    have hc1 : 0 < c₁ := mul_pos (by norm_num) hsp.2.1
    let W : ℕ := max q0 (⌈4 / c₁⌉₊ + 1)
    have hWpos : 0 < W := by omega
    have hq0_mem : q0 ∈ shiftedPrimes W l h :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_max_left .., hq0_pr⟩, fun hd => by have := Nat.le_of_dvd (Nat.mul_pos hl hh) hd; omega⟩
    have hbound : {u | kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
          kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true)} ⊆
        (Set.pi (shiftedPrimes W l h) box)ᶜ := by
      intro u he hu
      have hq0v : u q0 ∈ exactValSet q0 2 false := by simpa [box] using hu q0 hq0_mem
      have hq0_vals := hsp.2.2 _ hq0v
      simp only [Bool.false_eq_true, ↓reduceIte] at hq0_vals
      have hsplit (b : Bool) : ∃ e : ℕ, piltzGoodProduct k l h W u b =
          k ^ e * Nat.choose (valuationQuantile q0 (if b then 1 - (u q0 : ℝ) else (u q0 : ℝ)) + k - 1) (k - 1) := by
        let F (q : ℕ) := valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ))
        refine ⟨∑ q ∈ (shiftedPrimes W l h).erase q0, F q, ?_⟩
        unfold piltzGoodProduct; rw [← Finset.mul_prod_erase _ _ hq0_mem, mul_comm, ← Finset.prod_pow_eq_pow_sum]
        congr 1; apply prod_congr rfl; intro q hq
        have hqne := (mem_erase.mp hq).1; have hqW := (mem_erase.mp hq).2
        have hneu : u q ∈ neutralS q := by simpa [box, hqne] using hu q hqW
        have hv : F q ≤ 1 := neutralS_val (Nat.prime_of_mem_primesLE (mem_filter.mp hqW).1).one_lt hneu b
        change (F q + k - 1).choose (k - 1) = k ^ F q; generalize F q = j at hv ⊢
        interval_cases j
        · simp
        · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1), show k - (k - 1) = 1 by omega, Nat.choose_one_right]
      obtain ⟨ef, hef⟩ := hsplit false; obtain ⟨et, het⟩ := hsplit true
      change kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
        kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true) at he
      rw [hef, het] at he
      simp only [Bool.false_eq_true, ↓reduceIte, hq0_vals.1, hq0_vals.2, show 2 + k - 1 = k + 1 by omega, zero_add, Nat.choose_self, mul_one] at he
      rw [show badPiltzProd k l h a * (k ^ ef * Nat.choose (k + 1) (k - 1)) = k ^ ef * (badPiltzProd k l h a * Nat.choose (k + 1) (k - 1)) by ring,
        mul_comm (badPiltzProd k l h c) (k ^ et)] at he
      have ha0 := (badPiltzProd_pos (by omega : 1 ≤ k) a).ne'; have hc0 := (badPiltzProd_pos (by omega : 1 ≤ k) c).ne'
      rw [(kCore_mul_pow hk (mul_ne_zero ha0 (Nat.choose_pos (by omega)).ne')).1, (kCore_mul_pow hk hc0).1, ← hcore] at he
      exact kCore_mul_choose_two_ne hk ha0 he
    have hm (q : ℕ) : MeasurableSet (box q) := by
      unfold box; split_ifs <;> [exact hsp.1; exact measurable_subtype_coe measurableSet_Ioo]
    have hvol : cPiltzCondCut k l h W a c ≤ 1 - c₁ := by
      have h1 := measureReal_mono (μ := tauProductLaw) hbound
      change cPiltzCondCut k l h W a c ≤ _ at h1
      rw [measureReal_compl (MeasurableSet.pi (shiftedPrimes W l h).finite_toSet.countable (fun q _ => hm q)),
        probReal_univ, Measure.real, tauProductLaw, Measure.infinitePi_pi _ (fun q _ => hm q), ENNReal.toReal_prod,
        ← Finset.mul_prod_erase _ _ hq0_mem] at h1
      have hq0v : (volume (box q0)).toReal = (volume : Measure ↑unitInterval).real (exactValSet q0 2 false) := by simp [box, Measure.real]
      have hrest_eq : (∏ q ∈ (shiftedPrimes W l h).erase q0, (volume (box q)).toReal) =
          ∏ q ∈ (shiftedPrimes W l h).erase q0, (1 - 2 / (q : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun q hq => by
          rw [show box q = neutralS q from ite_eq_right (mem_erase.mp hq).1]
          exact neutralS_vol (Nat.prime_of_mem_primesLE (mem_filter.mp (mem_erase.mp hq).2).1).two_le
      have hrest : (1 / 6 : ℝ) ≤ ∏ q ∈ (shiftedPrimes W l h).erase q0, (volume (box q)).toReal := by
        rw [hrest_eq]
        exact prod_one_sub_two_div_sq_ge fun q hq => (Nat.prime_of_mem_primesLE (mem_filter.mp (mem_erase.mp hq).2).1).two_le
      have hmul : c₁ ≤ (volume (box q0)).toReal * ∏ q ∈ (shiftedPrimes W l h).erase q0, (volume (box q)).toReal := by
        rw [hq0v, mul_comm]; exact mul_le_mul_of_nonneg_right hrest hsp.2.1.le
      linarith only [h1, hmul]
    have h2W : 2 / (W : ℝ) < c₁ := by
      have hWgt : 4 / c₁ < (W : ℝ) := by
        have h1 : ⌈4 / c₁⌉₊ + 1 ≤ W := le_max_right ..
        have h2 := Nat.le_ceil (4 / c₁)
        have h3 : (⌈4 / c₁⌉₊ : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast h1
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < W)]; have := (div_lt_iff₀ hc1).mp hWgt; linarith
    have herr := (abs_le.mp (cPiltzCond_truncation_error hk hWpos a c)).2
    linarith only [hvol, h2W, herr]
  · let W : ℕ := 25
    have hbound : {u | kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
          kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true)} ⊆
        (Set.pi (shiftedPrimes W l h) neutralS)ᶜ := by
      intro u he hu
      have hpow (b : Bool) : ∃ e : ℕ, piltzGoodProduct k l h W u b = k ^ e := by
        let F (q : ℕ) := valuationQuantile q (if b then 1 - (u q : ℝ) else (u q : ℝ))
        refine ⟨∑ q ∈ shiftedPrimes W l h, F q, ?_⟩
        unfold piltzGoodProduct; rw [← Finset.prod_pow_eq_pow_sum]; apply prod_congr rfl; intro q hq
        have hv : F q ≤ 1 := neutralS_val (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).one_lt (hu q hq) b
        change (F q + k - 1).choose (k - 1) = k ^ F q; generalize F q = j at hv ⊢
        interval_cases j
        · simp
        · rw [pow_one, show 1 + k - 1 = k by omega, ← Nat.choose_symm (Nat.sub_le k 1), show k - (k - 1) = 1 by omega, Nat.choose_one_right]
      obtain ⟨ef, hef⟩ := hpow false; obtain ⟨et, het⟩ := hpow true
      change kCore k (badPiltzProd k l h a * piltzGoodProduct k l h W u false) =
        kCore k (badPiltzProd k l h c * piltzGoodProduct k l h W u true) at he
      rw [hef, het, mul_comm _ (k ^ ef), mul_comm _ (k ^ et),
        (kCore_mul_pow hk (badPiltzProd_pos (by omega : 1 ≤ k) a).ne').1,
        (kCore_mul_pow hk (badPiltzProd_pos (by omega : 1 ≤ k) c).ne').1] at he
      exact hcore he
    have hneu_m (q : ℕ) : MeasurableSet (neutralS q) := measurable_subtype_coe measurableSet_Ioo
    have h1 := measureReal_mono (μ := tauProductLaw) hbound
    change cPiltzCondCut k l h W a c ≤ _ at h1
    rw [measureReal_compl (MeasurableSet.pi (shiftedPrimes W l h).finite_toSet.countable (fun q _ => hneu_m q)),
      probReal_univ, Measure.real, tauProductLaw, Measure.infinitePi_pi _ (fun q _ => hneu_m q), ENNReal.toReal_prod] at h1
    have hprod_eq : (∏ q ∈ shiftedPrimes W l h, (volume (neutralS q)).toReal) =
        ∏ q ∈ shiftedPrimes W l h, (1 - 2 / (q : ℝ) ^ 2) :=
      Finset.prod_congr rfl fun q hq => neutralS_vol (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).two_le
    have hprod : (1 / 6 : ℝ) ≤ ∏ q ∈ shiftedPrimes W l h, (volume (neutralS q)).toReal := by
      rw [hprod_eq]
      exact prod_one_sub_two_div_sq_ge fun q hq => (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).two_le
    have herr := (abs_le.mp (cPiltzCond_truncation_error hk (w := W) (by decide) a c)).2
    have hW25 : (2 : ℝ) / (W : ℝ) = 2 / 25 := by norm_num [W]
    linarith only [h1, hprod, herr, hW25]

theorem exists_pos_badProfileWeight {l h : ℕ} (hl : 1 ≤ l) (b : ℤ) :
    ∃ ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ), 0 < badProfileWeight l h b ac.1 ac.2 := by
  let n₀ : ℕ := Int.toNat (b % (l : ℤ)) + l
  have hn0 : 1 ≤ n₀ := by omega
  have hmod : (n₀ : ℤ) ≡ b [ZMOD (l : ℤ)] := by
    have h0 : 0 ≤ b % (l : ℤ) := Int.emod_nonneg b (by omega)
    show ((Int.toNat (b % (l : ℤ)) + l : ℕ) : ℤ) % (l : ℤ) = b % (l : ℤ)
    push_cast; rw [Int.toNat_of_nonneg h0, Int.add_emod_right, Int.emod_emod]
  let a₀ : badPrimes l h → ℕ := fun p => n₀.factorization (p : ℕ)
  let c₀ : badPrimes l h → ℕ := fun p => (n₀ + h).factorization (p : ℕ)
  obtain ⟨r, hr, _⟩ := (hasBadProfile_iff_exists_residue hl hn0 a₀ c₀).mp ⟨hmod, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨(a₀, c₀), ?_⟩
  unfold badProfileWeight
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨r, hr⟩) (by exact_mod_cast badProfileMod_pos hl a₀ c₀)

theorem cPiltzShiftAP_pos_and_lt_one {k h l : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ) :
    0 < cPiltzShiftAP k h l b ∧ cPiltzShiftAP k h l b < 1 := by
  obtain ⟨ac₀, hw₀⟩ := exists_pos_badProfileWeight (h := h) hl b
  have hs1 := summable_badProfileWeight_mul_cPiltzCond (k := k) hl hh b
  have hs0 := summable_badProfileWeight hl hh b
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  refine ⟨?_, ?_⟩
  · unfold cPiltzShiftAP
    apply mul_pos hl0
    have hle := hs1.le_tsum ac₀ (fun _ _ => mul_nonneg (badProfileWeight_nonneg ..) (cPiltzCond_nonneg ..))
    exact lt_of_lt_of_le (mul_pos hw₀ (cPiltzCond_pos hk hl hh ac₀.1 ac₀.2)) hle
  · unfold cPiltzShiftAP
    have hlt : (∑' ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ),
        badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) < (1 : ℝ) / l := by
      rw [← tsum_badProfileWeight hl hh b]
      have hdiff : 0 < ∑' ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ),
          (badProfileWeight l h b ac.1 ac.2 - badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) := by
        have hsd := hs0.sub hs1
        have hpos : 0 < badProfileWeight l h b ac₀.1 ac₀.2 - badProfileWeight l h b ac₀.1 ac₀.2 * cPiltzCond k l h ac₀.1 ac₀.2 := by
          have := cPiltzCond_lt_one hk hl hh ac₀.1 ac₀.2
          nlinarith only [hw₀, this]
        exact lt_of_lt_of_le hpos (hsd.le_tsum ac₀ fun ac _ => by
          have := cPiltzCond_le_one k l h ac.1 ac.2; have := badProfileWeight_nonneg l h b ac.1 ac.2; nlinarith)
      rw [hs0.tsum_sub hs1] at hdiff; linarith
    have := mul_lt_mul_of_pos_left hlt hl0
    rwa [mul_one_div_cancel hl0.ne'] at this

end
end AllScalesEPSElliott
