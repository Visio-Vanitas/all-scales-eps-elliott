import AllScalesEPSElliott.Applications.ShiftedPiltzConstant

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

def neutralS (p : ℕ) : Set ↑unitInterval :=
  {v | ((p : ℝ) ^ 2)⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ) ^ 2)⁻¹}

lemma neutralS_vol {p : ℕ} (hp : 2 ≤ p) :
    (volume : Measure ↑unitInterval).real (neutralS p) = 1 - 2 / (p : ℝ) ^ 2 := by
  let t := ((p : ℝ) ^ 2)⁻¹
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have ht : t ≤ 1 / 4 := by
    dsimp [t]; rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hp', sq_nonneg ((p : ℝ) - 2)]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  let a : ↑unitInterval := ⟨t, ht0, by linarith⟩
  let b : ↑unitInterval := ⟨1 - t, by linarith, by linarith⟩
  change (volume (Set.Ioo a b)).toReal = _
  rw [unitInterval.volume_Ioo, ENNReal.toReal_ofReal (by change 0 ≤ (1 - t) - t; linarith)]
  change 1 - ((p : ℝ) ^ 2)⁻¹ - ((p : ℝ) ^ 2)⁻¹ = _; ring

lemma neutralS_val {p : ℕ} (hp : 1 < p) {v : ↑unitInterval} (hv : v ∈ neutralS p) (b : Bool) :
    valuationQuantile p (if b then 1 - (v : ℝ) else (v : ℝ)) ≤ 1 := by
  have hlt (x : ↑unitInterval) (hx : ((p : ℝ) ^ 2)⁻¹ < (x : ℝ)) : valuationQuantile p x < 2 := by
    by_contra! h
    have hmem : x ∈ {v : ↑unitInterval | 2 ≤ valuationQuantile p v} := h
    rw [valuationQuantile_tail hp (by decide)] at hmem; exact (not_le.mpr hx) hmem.2
  cases b <;> [exact Nat.lt_succ_iff.mp (hlt v hv.1);
    exact Nat.lt_succ_iff.mp (hlt (unitInterval.symm v) (show ((p : ℝ) ^ 2)⁻¹ < 1 - (v : ℝ) by linarith [hv.2]))]

lemma prod_le_one_of_mem {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hrest := ih (fun x hx => h0 x (mem_insert_of_mem hx)) (fun x hx => h1 x (mem_insert_of_mem hx))
    have hnn := Finset.prod_nonneg fun x hx => h0 x (mem_insert_of_mem hx)
    exact (mul_le_of_le_one_left hnn (h1 a (mem_insert_self ..))).trans hrest

lemma prod_one_sub_two_div_sq_ge {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    (1 / 6 : ℝ) ≤ ∏ p ∈ S, (1 - 2 / (p : ℝ) ^ 2) := by
  let M := S.sup id
  have hsub : S ⊆ Finset.Icc 2 (M + 3) := fun p hp =>
    Finset.mem_Icc.mpr ⟨hS p hp, (Finset.le_sup (f := id) hp).trans (by omega)⟩
  have hle1 (n : ℕ) (hn : n ∈ Finset.Icc 2 (M + 3)) :
      0 ≤ 1 - 2 / (n : ℝ) ^ 2 ∧ 1 - 2 / (n : ℝ) ^ 2 ≤ 1 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn2, sq_nonneg ((n : ℝ) - 2)]
    refine ⟨?_, sub_le_self _ (by positivity)⟩
    rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hsq]
  have hprod_sub : ∏ n ∈ Finset.Icc 2 (M + 3), (1 - 2 / (n : ℝ) ^ 2) ≤ ∏ p ∈ S, (1 - 2 / (p : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun p hp => (hle1 p (hsub hp)).1)
      (prod_le_one_of_mem _ _ (fun n hn => (hle1 n (mem_sdiff.mp hn).1).1)
        (fun n hn => (hle1 n (mem_sdiff.mp hn).1).2))
  have hsplit : Finset.Icc 2 (M + 3) = insert 2 (Finset.Ico 3 (M + 4)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have htel (K : ℕ) : ((K + 3 : ℕ) : ℝ) / (3 * ((K + 1 : ℕ) : ℝ)) ≤
      ∏ n ∈ Finset.Ico 3 (K + 3), (1 - 2 / (n : ℝ) ^ 2) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show K + 1 + 3 = (K + 3) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
      have hn : (3 : ℝ) ≤ ((K + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ K + 3 by omega)
      have hstep : (((K + 3 : ℕ) : ℝ) - 2) * (((K + 3 : ℕ) : ℝ) + 1) /
          ((((K + 3 : ℕ) : ℝ) - 1) * ((K + 3 : ℕ) : ℝ)) ≤ 1 - 2 / ((K + 3 : ℕ) : ℝ) ^ 2 := by
        have hd1 : (0 : ℝ) < (((K + 3 : ℕ) : ℝ) - 1) * ((K + 3 : ℕ) : ℝ) := by nlinarith only [hn]
        have hd2 : (0 : ℝ) < ((K + 3 : ℕ) : ℝ) ^ 2 := by nlinarith only [hn]
        rw [show 1 - 2 / ((K + 3 : ℕ) : ℝ) ^ 2 = (((K + 3 : ℕ) : ℝ) ^ 2 - 2) / ((K + 3 : ℕ) : ℝ) ^ 2 by
          field_simp [hd2.ne'], div_le_div_iff₀ hd1 hd2]
        nlinarith only [hn]
      have hnum : (0 : ℝ) ≤ (((K + 3 : ℕ) : ℝ) - 2) * (((K + 3 : ℕ) : ℝ) + 1) /
          ((((K + 3 : ℕ) : ℝ) - 1) * ((K + 3 : ℕ) : ℝ)) :=
        div_nonneg (by nlinarith only [hn]) (by nlinarith only [hn])
      have hprod_nn : 0 ≤ ∏ n ∈ Finset.Ico 3 (K + 3), (1 - 2 / (n : ℝ) ^ 2) :=
        Finset.prod_nonneg fun n hn' => by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := (Finset.mem_Ico.mp hn').1; omega)
          rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hn2, sq_nonneg ((n : ℝ) - 2)]
      have hmul := mul_le_mul ih hstep hnum hprod_nn
      refine le_trans ?_ hmul
      have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
      have hK2 : ((K : ℝ) + 3 - 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have hK2' : ((K : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hK3 : ((K : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      have : ((K : ℝ) + 3 + 1) / (3 * ((K : ℝ) + 1 + 1)) =
          ((K : ℝ) + 3) / (3 * ((K : ℝ) + 1)) * (((K : ℝ) + 3 - 2) * ((K : ℝ) + 3 + 1) / (((K : ℝ) + 3 - 1) * ((K : ℝ) + 3))) := by
        field_simp [hK1, hK2, hK2', hK3]; ring
      exact this.le
  refine le_trans ?_ hprod_sub
  rw [hsplit, Finset.prod_insert (by simp), show M + 4 = M + 1 + 3 by omega]
  have h1 : (1 - 2 / ((2 : ℕ) : ℝ) ^ 2) = 1 / 2 := by norm_num
  have h2 : (1 / 3 : ℝ) ≤ ((M + 1 + 3 : ℕ) : ℝ) / (3 * ((M + 1 + 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
  have h3 := h2.trans (htel (M + 1))
  rw [h1]; linarith only [h3]

def exactValSet (p e : ℕ) (reflected : Bool) : Set ↑unitInterval :=
  if e = 0 then {v | ((p : ℝ))⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ))⁻¹}
  else if reflected then
    {v | 1 - ((p : ℝ) ^ e)⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ) ^ (e + 1))⁻¹}
  else
    {v | ((p : ℝ) ^ (e + 1))⁻¹ < (v : ℝ) ∧ (v : ℝ) < ((p : ℝ) ^ e)⁻¹}

lemma exactValSet_spec {p e : ℕ} (hp : 3 ≤ p) (reflected : Bool) :
    MeasurableSet (exactValSet p e reflected) ∧
    0 < (volume : Measure ↑unitInterval).real (exactValSet p e reflected) ∧
    ∀ v ∈ exactValSet p e reflected,
      valuationQuantile p (if reflected then 1 - (v : ℝ) else (v : ℝ)) = e ∧
      valuationQuantile p (if reflected then (v : ℝ) else 1 - (v : ℝ)) = 0 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 1 < p := by omega
  have htail (j : ℕ) (hj : j ≠ 0) (x : ↑unitInterval) :
      j ≤ valuationQuantile p x ↔ 0 < (x : ℝ) ∧ (x : ℝ) ≤ ((p : ℝ) ^ j)⁻¹ := by
    change x ∈ {v : ↑unitInterval | j ≤ valuationQuantile p v} ↔ _
    rw [valuationQuantile_tail hp1 hj]; rfl
  by_cases he : e = 0
  · subst he; unfold exactValSet; simp only [↓reduceIte]
    have hlo : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := by positivity
    have hhi : ((p : ℝ))⁻¹ < 1 - ((p : ℝ))⁻¹ := by
      have : ((p : ℝ))⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hpR
      linarith
    let a : ↑unitInterval := ⟨((p : ℝ))⁻¹, hlo, by linarith⟩
    let b : ↑unitInterval := ⟨1 - ((p : ℝ))⁻¹, by linarith, by linarith⟩
    have hset : {v : ↑unitInterval | ((p : ℝ))⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ))⁻¹} = Set.Ioo a b := rfl
    refine ⟨by rw [hset]; exact measurableSet_Ioo, ?_, fun v hv => ?_⟩
    · rw [hset, Measure.real, unitInterval.volume_Ioo,
        ENNReal.toReal_ofReal (by change 0 ≤ (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹; linarith)]
      change 0 < (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹; linarith
    · have h0 (x : ↑unitInterval) (hx : ((p : ℝ))⁻¹ < (x : ℝ)) : valuationQuantile p x = 0 := by
        by_contra hne; have h1 := (htail 1 (by decide) x).mp (Nat.pos_of_ne_zero hne)
        simp only [pow_one] at h1; linarith [h1.2]
      have hv1 := h0 v hv.1; have hv2 := h0 (unitInterval.symm v) (show ((p : ℝ))⁻¹ < 1 - (v : ℝ) by linarith [hv.2])
      cases reflected <;> exact ⟨by assumption, by assumption⟩
  · have hpow_lt : ((p : ℝ) ^ (e + 1))⁻¹ < ((p : ℝ) ^ e)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by rw [pow_succ]; nlinarith [pow_pos (by positivity : (0 : ℝ) < p) e, hpR])
    have hpow_le : ((p : ℝ) ^ e)⁻¹ ≤ 1 / 3 := by
      have h1 : (3 : ℝ) ≤ (p : ℝ) ^ e := by
        calc (3 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hpR
          _ ≤ (p : ℝ) ^ e := pow_le_pow_right₀ (by linarith) (Nat.pos_of_ne_zero he)
      rw [one_div]; exact inv_anti₀ (by norm_num) h1
    have hpow_nn1 : (0 : ℝ) ≤ ((p : ℝ) ^ (e + 1))⁻¹ := by positivity
    have hpow_nn2 : (0 : ℝ) ≤ ((p : ℝ) ^ e)⁻¹ := by positivity
    have hcheck (x : ↑unitInterval) (hx1 : ((p : ℝ) ^ (e + 1))⁻¹ < (x : ℝ)) (hx2 : (x : ℝ) < ((p : ℝ) ^ e)⁻¹) :
        valuationQuantile p x = e ∧ valuationQuantile p (1 - (x : ℝ)) = 0 := by
      have hge : e ≤ valuationQuantile p x := (htail e he x).mpr ⟨lt_trans (by positivity) hx1, hx2.le⟩
      have hlt : ¬(e + 1 ≤ valuationQuantile p x) := fun h => by
        have := ((htail (e + 1) (by omega) x).mp h).2; linarith
      have hsym : ¬(1 ≤ valuationQuantile p (unitInterval.symm x)) := fun h => by
        have h1 := ((htail 1 (by decide) (unitInterval.symm x)).mp h).2
        simp only [pow_one] at h1
        have hp13 : ((p : ℝ))⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hpR
        change 1 - (x : ℝ) ≤ ((p : ℝ))⁻¹ at h1; linarith
      exact ⟨by omega, by change ¬(1 ≤ valuationQuantile p (1 - (x : ℝ))) at hsym; omega⟩
    unfold exactValSet; rw [ite_eq_right he]
    cases reflected
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let a : ↑unitInterval := ⟨((p : ℝ) ^ (e + 1))⁻¹, hpow_nn1, by linarith⟩
      let b : ↑unitInterval := ⟨((p : ℝ) ^ e)⁻¹, hpow_nn2, by linarith⟩
      have hset : {v : ↑unitInterval | ((p : ℝ) ^ (e + 1))⁻¹ < (v : ℝ) ∧ (v : ℝ) < ((p : ℝ) ^ e)⁻¹} = Set.Ioo a b := rfl
      refine ⟨by rw [hset]; exact measurableSet_Ioo, ?_, fun v hv => hcheck v hv.1 hv.2⟩
      rw [hset, Measure.real, unitInterval.volume_Ioo,
        ENNReal.toReal_ofReal (by change 0 ≤ ((p : ℝ) ^ e)⁻¹ - ((p : ℝ) ^ (e + 1))⁻¹; linarith)]
      change 0 < ((p : ℝ) ^ e)⁻¹ - ((p : ℝ) ^ (e + 1))⁻¹; linarith
    · simp only [↓reduceIte]
      let a : ↑unitInterval := ⟨1 - ((p : ℝ) ^ e)⁻¹, by linarith, by linarith⟩
      let b : ↑unitInterval := ⟨1 - ((p : ℝ) ^ (e + 1))⁻¹, by linarith, by linarith⟩
      have hset : {v : ↑unitInterval | 1 - ((p : ℝ) ^ e)⁻¹ < (v : ℝ) ∧ (v : ℝ) < 1 - ((p : ℝ) ^ (e + 1))⁻¹} = Set.Ioo a b := rfl
      refine ⟨by rw [hset]; exact measurableSet_Ioo, ?_, fun v hv => ?_⟩
      · rw [hset, Measure.real, unitInterval.volume_Ioo,
          ENNReal.toReal_ofReal (by change 0 ≤ (1 - ((p : ℝ) ^ (e + 1))⁻¹) - (1 - ((p : ℝ) ^ e)⁻¹); linarith)]
        change 0 < (1 - ((p : ℝ) ^ (e + 1))⁻¹) - (1 - ((p : ℝ) ^ e)⁻¹); linarith
      · have hc := hcheck (unitInterval.symm v) (by change ((p : ℝ) ^ (e + 1))⁻¹ < 1 - (v : ℝ); linarith [hv.2])
          (by change 1 - (v : ℝ) < ((p : ℝ) ^ e)⁻¹; linarith [hv.1])
        simpa [sub_sub_cancel] using hc

def freshPrime (B : ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (B + 1))
  | i + 1 => Nat.find (Nat.exists_infinite_primes (freshPrime B i + 1))

lemma freshPrime_prime (B : ℕ) : ∀ i, (freshPrime B i).Prime ∧ B < freshPrime B i
  | 0 => by
    unfold freshPrime
    have hs := Nat.find_spec (Nat.exists_infinite_primes (B + 1))
    exact ⟨hs.2, by have h1 := hs.1; omega⟩
  | i + 1 => by
    have ih := freshPrime_prime B i
    unfold freshPrime
    have hs := Nat.find_spec (Nat.exists_infinite_primes (freshPrime B i + 1))
    exact ⟨hs.2, by have h1 := hs.1; have h2 := ih.2; omega⟩

lemma freshPrime_strictMono (B : ℕ) : StrictMono (freshPrime B) :=
  strictMono_nat_of_lt_succ fun i => (Nat.find_spec (Nat.exists_infinite_primes (freshPrime B i + 1))).1

lemma kCore_mul_choose_two_ne {k c : ℕ} (hk : 2 ≤ k) (hc : c ≠ 0) :
    kCore k (c * Nat.choose (k + 1) (k - 1)) ≠ kCore k c := by
  have hch : Nat.choose (k + 1) (k - 1) = Nat.choose (k + 1) 2 := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega]
  have h2ch : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
    have h := Nat.choose_two_right (k + 1); rw [show k + 1 - 1 = k by omega] at h
    have hev : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    rw [h, Nat.mul_div_cancel' hev]
  set m := Nat.choose (k + 1) (k - 1)
  have hm_pos : 0 < m := Nat.choose_pos (by omega)
  intro heq
  obtain ⟨hs1, _⟩ := kVal_spec hk (mul_ne_zero hc hm_pos.ne')
  obtain ⟨hs2, _⟩ := kVal_spec hk hc
  have hcore_pos : 0 < kCore k c := by
    by_contra h0; have : kCore k c = 0 := by omega
    rw [this, mul_zero] at hs2; exact hc hs2.symm
  rw [heq] at hs1
  have hpow : k ^ kVal k (c * m) = k ^ kVal k c * m := by
    apply Nat.eq_of_mul_eq_mul_right hcore_pos
    calc k ^ kVal k (c * m) * kCore k c = c * m := hs1
      _ = (k ^ kVal k c * kCore k c) * m := by rw [hs2]
      _ = (k ^ kVal k c * m) * kCore k c := by ring
  have hlo : k < m := by
    have : 2 * k < 2 * Nat.choose (k + 1) 2 := by rw [h2ch]; nlinarith
    rw [hch]; omega
  have hhi : m < k ^ 2 := by
    have : 2 * Nat.choose (k + 1) 2 < 2 * k ^ 2 := by rw [h2ch, sq]; nlinarith
    rw [hch]; omega
  have hge : kVal k c ≤ kVal k (c * m) := by
    by_contra! hlt
    have : k ^ kVal k (c * m) < k ^ kVal k c * m := by
      calc k ^ kVal k (c * m) < k ^ kVal k c := Nat.pow_lt_pow_right (by omega) hlt
        _ = k ^ kVal k c * 1 := (mul_one _).symm
        _ ≤ k ^ kVal k c * m := Nat.mul_le_mul_left _ (by omega)
    omega
  set d := kVal k (c * m) - kVal k c
  have hmd : m = k ^ d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k) (kVal k c))
    rw [← pow_add, Nat.add_sub_of_le hge, hpow]
  have hd2 : d < 2 := by
    by_contra! hge2; have := Nat.pow_le_pow_right (by omega : 0 < k) hge2; omega
  interval_cases d
  · simp only [pow_zero] at hmd; omega
  · simp only [pow_one] at hmd; omega


end
end AllScalesEPSElliott
