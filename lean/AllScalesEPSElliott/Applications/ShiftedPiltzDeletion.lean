import AllScalesEPSElliott.Applications.ShiftedPiltzProfileBound
import AllScalesEPSElliott.Applications.ShiftedOmegaHelpers
import AllScalesEPSElliott.Applications.ShiftedOmegaModel
import AllScalesEPSElliott.LowFrequency.SmoothedModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Global exceptional-set deletion and main-term model comparison for the shifted `k`-fold Piltz
divisor equation `d_k(n) = d_k(n + h)` on an arithmetic progression `n ≡ b [ZMOD l]`.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- Prefix count of `1 ≤ n ≤ X` with `n ≡ b [ZMOD l]` and `d_k(n) = d_k(n + h)`. -/
def countEqPiltzAPShift (k h l : ℕ) (b : ℤ) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)).card

def piltzProfileStarts (k l h N w : ℕ) (b : ℤ) (R H : ℝ)
    (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) : Finset ℕ :=
  ((Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ hasBadProfile l h ac.1 ac.2 n).filter
    fun n => shiftedSmoothPair w l h n ∈ piltzGoodRetained k l h w (exp R) H ac ∧
      tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n)

theorem piltz_profile_starts_disjoint (k l h N w T_Q : ℕ) (b : ℤ) (R H : ℝ) :
    (badProfiles l h T_Q : Set ((badPrimes l h → ℕ) × (badPrimes l h → ℕ))).PairwiseDisjoint
      (piltzProfileStarts k l h N w b R H) := by
  intro ac₁ _ ac₂ _ hne
  refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
  have h1 := (mem_filter.mp (mem_filter.mp hn1).1).2.2
  have h2 := (mem_filter.mp (mem_filter.mp hn2).1).2.2
  ext p
  · exact (h1 p).1.symm.trans (h2 p).1
  · exact (h1 p).2.symm.trans (h2 p).2

/-- Global exceptional-set deletion for `d_k(n) = d_k(n + h)` on `n ∈ [N, 2N), n ≡ b [ZMOD l]`. -/
theorem shifted_piltz_deletion {k h l : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (hl : 1 ≤ l) (b : ℤ)
    (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ Kdel > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊; let T_Q := ⌊U ^ 2⌋₊ + 2
      let I_eq := (Ico N (2 * N)).filter fun n : ℕ => (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧ piltzDivisor k n = piltzDivisor k (n + h)
      |(I_eq.card : ℝ) - (∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℝ))| ≤
        Kdel * N / U ^ (5 / 8 : ℝ) := by
  obtain ⟨B, hB, c, hc, hsize⟩ := global_smooth_deletion hR
  obtain ⟨D, hD, hdiv⟩ := smooth_tau_truncation hM
  let q := (badPrimes l h).card
  refine ⟨4 * (q : ℝ) + 12 + 8 * B + 6 * D + 1, by positivity, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  have hU2N : ∀ᶠ N : ℕ in atTop, (log (log (N : ℝ))) ^ 2 ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (16 : ℕ), hut.eventually_ge_atTop (1 : ℝ)] with N hN hU
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlogN : 0 < log (N : ℝ) := log_pos hN1
    have hll : log (log (N : ℝ)) ≤ sqrt (N : ℝ) := by
      have hsq : log (sqrt (N : ℝ)) ≤ sqrt (N : ℝ) := log_le_self (sqrt_nonneg _)
      have hlsq : log (sqrt (N : ℝ)) = log (N : ℝ) / 2 := by rw [sqrt_eq_rpow, log_rpow (zero_lt_one.trans hN1)]; ring
      have h2 : log (log (N : ℝ)) ≤ log (N : ℝ) / 2 := by
        have hlt := Real.log_le_sub_one_of_pos (show 0 < log (N : ℝ) / 2 by positivity)
        have h1' : log (log (N : ℝ) / 2) = log (log (N : ℝ)) - log 2 := log_div hlogN.ne' (by norm_num)
        linarith only [hlt, h1', Real.log_two_lt_d9]
      linarith only [h2, hlsq, hsq]
    change 1 ≤ log (log (N : ℝ)) at hU
    have hll0 : 0 ≤ log (log (N : ℝ)) := by linarith only [hU]
    have hsq := pow_le_pow_left₀ hll0 hll 2
    rwa [sq_sqrt (show 0 ≤ (N : ℝ) by positivity)] at hsq
  filter_upwards [hut.eventually (tendsto_nat_floor_atTop.eventually hdiv), hut.eventually (tau_tail_scales hc),
    hut.eventually tau_class_budget_scales, hut.eventually_ge_atTop (max 3 ((l * h : ℕ) + 1 : ℝ)),
    eventually_ge_atTop (max 2 h), hU2N] with N htau hx hs hU hNh hU2N
  intro U R w T_Q I_eq
  let Q := U ^ (5 / 8 : ℝ)
  have hU3 : 3 ≤ U := (le_max_left ..).trans hU
  have hU1 : 1 ≤ U := by linarith only [hU3]
  have hUpos : 0 < U := zero_lt_one.trans_le hU1
  have hQpos : 0 < Q := rpow_pos_of_pos hUpos _
  have hw2 : 2 ≤ w := Nat.le_floor (show (2 : ℝ) ≤ U by linarith only [hU3])
  have hwlh : l * h ≤ w := by
    have h1 : ((l * h : ℕ) : ℝ) + 1 ≤ U := (le_max_right (3 : ℝ) ((l * h : ℕ) + 1 : ℝ)).trans hU
    exact Nat.le_floor (by linarith only [h1])
  have hN2 : 2 ≤ N := (le_max_left 2 h).trans hNh
  have hhN : h ≤ N := (le_max_right 2 h).trans hNh
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hTQ1 : 1 ≤ T_Q := by omega
  have hTQlo : U ^ 2 ≤ (T_Q : ℝ) := by
    have := Nat.lt_floor_add_one (U ^ 2); push_cast [T_Q]; linarith
  have hTR : exp R ≤ N := (exp_le_exp.mpr ((rpow_le_self_of_one_le hU1 (by norm_num)).trans
    (log_le_self (log_pos hN1).le))).trans_eq (exp_log (zero_lt_one.trans hN1))
  let P_all := (badProfiles l h T_Q).biUnion (piltzProfileStarts k l h N w b R U)
  have hPcard : (P_all.card : ℝ) = ∑ ac ∈ badProfiles l h T_Q, ((piltzProfileStarts k l h N w b R U ac).card : ℝ) := by
    rw [card_biUnion (piltz_profile_starts_disjoint k l h N w T_Q b R U), Nat.cast_sum]
  rw [← hPcard]
  let I := Ico N (2 * N)
  let E_Q := I.filter fun n : ℕ => ¬ ∃ ac ∈ badProfiles l h T_Q, hasBadProfile l h ac.1 ac.2 n
  let E_sqf := I.filter fun n : ℕ => ¬ Squarefree (roughPart w n) ∨ ¬ Squarefree (roughPart w (n + h))
  let E_sm := I.filter fun n : ℕ => exp R < (smoothPart w n : ℝ) ∨ exp R < (smoothPart w (n + h) : ℝ)
  let E_tau := I.filter fun n : ℕ => U < (tau (smoothPart w n) : ℝ) ∨ U < (tau (smoothPart w (n + h)) : ℝ)
  let E := ((E_Q ∪ E_sqf) ∪ E_sm) ∪ E_tau
  have hagree (n : ℕ) (hn : n ∈ I) (hne : n ∉ E) : n ∈ I_eq ↔ n ∈ P_all := by
    have hn' := mem_Ico.mp hn
    have hn0 : 0 < n := hNpos.trans_le hn'.1
    have hbad : n ∉ E_Q ∧ n ∉ E_sqf ∧ n ∉ E_sm ∧ n ∉ E_tau := by simpa [E, or_assoc] using hne
    obtain ⟨ac, hac, hprof⟩ : ∃ ac ∈ badProfiles l h T_Q, hasBadProfile l h ac.1 ac.2 n := by
      by_contra hnot; exact hbad.1 (mem_filter.mpr ⟨hn, hnot⟩)
    have hsqf : Squarefree (roughPart w n) ∧ Squarefree (roughPart w (n + h)) := by simpa [E_sqf, hn] using hbad.2.1
    have hsm : (smoothPart w n : ℝ) ≤ exp R ∧ (smoothPart w (n + h) : ℝ) ≤ exp R := by simpa [E_sm, hn] using hbad.2.2.1
    have htu : (tau (smoothPart w n) : ℝ) ≤ U ∧ (tau (smoothPart w (n + h)) : ℝ) ≤ U := by simpa [E_tau, hn] using hbad.2.2.2
    have hret : shiftedSmoothPair w l h n ∈ goodRetainedPairs w l h (exp R) U := by
      have hadm := shiftedSmoothPair_goodAdmissible (w := w) (l := l) (h := h) hn0
      have hd1 : smoothPartOn (shiftedPrimes w l h) n ∣ smoothPart w n :=
        ⟨smoothPartOn (badPrimes l h) n, by rw [mul_comm]; exact (smoothPart_eq_bad_mul_good hl hh hwlh hn0.ne').1⟩
      have hd2 : smoothPartOn (shiftedPrimes w l h) (n + h) ∣ smoothPart w (n + h) :=
        ⟨smoothPartOn (badPrimes l h) (n + h), by rw [mul_comm]; exact (smoothPart_eq_bad_mul_good hl hh hwlh (by omega)).1⟩
      have hsp1 : smoothPart w n ≠ 0 := ne_zero_of_dvd_ne_zero hn0.ne' (smoothPart_dvd w n)
      have hsp2 : smoothPart w (n + h) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) (smoothPart_dvd w (n + h))
      have hle1 : (smoothPartOn (shiftedPrimes w l h) n : ℝ) ≤ exp R :=
        (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsp1) hd1 : (smoothPartOn (shiftedPrimes w l h) n : ℝ) ≤ smoothPart w n).trans hsm.1
      have hle2 : (smoothPartOn (shiftedPrimes w l h) (n + h) : ℝ) ≤ exp R :=
        (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsp2) hd2 : (smoothPartOn (shiftedPrimes w l h) (n + h) : ℝ) ≤ smoothPart w (n + h)).trans hsm.2
      have ht1 : (tau (smoothPartOn (shiftedPrimes w l h) n) : ℝ) ≤ U :=
        (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hsp1 hd1) : (tau (smoothPartOn (shiftedPrimes w l h) n) : ℝ) ≤ tau (smoothPart w n)).trans htu.1
      have ht2 : (tau (smoothPartOn (shiftedPrimes w l h) (n + h)) : ℝ) ≤ U :=
        (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hsp2 hd2) : (tau (smoothPartOn (shiftedPrimes w l h) (n + h)) : ℝ) ≤ tau (smoothPart w (n + h))).trans htu.2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPartOn_pos' _ _, Nat.le_floor hle1⟩,
        Finset.mem_Icc.mpr ⟨smoothPartOn_pos' _ _, Nat.le_floor hle2⟩⟩, hadm, ht1, ht2⟩
    have heq_piltz : piltzDivisor k n = piltzDivisor k (n + h) ↔
        piltzGoodCoreMatch k l h ac (shiftedSmoothPair w l h n) ∧
        tauRoughDiffShift w h n = piltzGoodShift k l h ac (shiftedSmoothPair w l h n) := by
      have hk1 : 1 ≤ k := by omega
      rw [piltzDivisor_smooth_rough_squarefree hk1 hn0.ne' hsqf.1,
        piltzDivisor_smooth_rough_squarefree hk1 (by omega) hsqf.2,
        piltzDivisor_smooth_bad_good hl hh hwlh hn0.ne' ac.1 (fun p => (hprof p).1),
        piltzDivisor_smooth_bad_good hl hh hwlh (by omega) ac.2 (fun p => (hprof p).2)]
      exact piltz_scaled_eq hk
        (Nat.mul_pos (badPiltzProd_pos hk1 ac.1) (piltzDivisor_pos hk1 (smoothPartOn_pos' _ _).ne')).ne'
        (Nat.mul_pos (badPiltzProd_pos hk1 ac.2) (piltzDivisor_pos hk1 (smoothPartOn_pos' _ _).ne')).ne' _ _
    constructor
    · intro hmem
      obtain ⟨_, hnb, hdk⟩ := mem_filter.mp hmem
      obtain ⟨hcore, hsh⟩ := heq_piltz.mp hdk
      exact mem_biUnion.mpr ⟨ac, hac, mem_filter.mpr ⟨mem_filter.mpr ⟨hn, hnb, hprof⟩, mem_filter.mpr ⟨hret, hcore⟩, hsh⟩⟩
    · intro hmem
      obtain ⟨ac', _, hn'⟩ := mem_biUnion.mp hmem
      obtain ⟨hnB, hgood, hsh⟩ := mem_filter.mp hn'
      obtain ⟨_, hnb, hprof'⟩ := mem_filter.mp hnB
      have hac_eq : ac' = ac := by ext p <;> [exact (hprof' p).1.symm.trans (hprof p).1; exact (hprof' p).2.symm.trans (hprof p).2]
      subst hac_eq
      exact mem_filter.mpr ⟨hn, hnb, heq_piltz.mpr ⟨(mem_filter.mp hgood).2, hsh⟩⟩
  have hsub (A B' : Finset ℕ) (hA : A ⊆ I) (h : ∀ n ∈ I, n ∉ E → n ∈ A → n ∈ B') :
      (A.card : ℝ) ≤ (B'.card : ℝ) + E.card := by
    have hs' : A ⊆ B' ∪ E := fun n hn => by by_cases he : n ∈ E <;> [exact mem_union_right _ he; exact mem_union_left _ (h n (hA hn) he hn)]
    exact_mod_cast (card_le_card hs').trans (card_union_le ..)
  have hPsub : P_all ⊆ I := fun n hn => by
    obtain ⟨_, _, hn'⟩ := mem_biUnion.mp hn; exact (mem_filter.mp (mem_filter.mp hn').1).1
  have hl1 := hsub I_eq P_all (filter_subset _ _) (fun n hn he => (hagree n hn he).mp)
  have hr1 := hsub P_all I_eq hPsub (fun n hn he => (hagree n hn he).mpr)
  have hU2_58 : Q ≤ U ^ 2 := by
    rw [show U ^ 2 = U ^ (2 : ℝ) by norm_cast]; exact rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  have hEQ : (E_Q.card : ℝ) ≤ 4 * (q : ℝ) * N / Q := by
    have h1 := card_unbounded_badProfile_Ico_le (N := N) (l := l) (h := h) (T := T_Q) hNpos hTQ1
    have h2 : (E_Q.card : ℝ) ≤ 2 * (q : ℝ) * ((N : ℝ) / T_Q + 1) := by
      have h3 : (E_Q.card : ℝ) ≤ (2 * q * (N / T_Q + 1) : ℕ) := by exact_mod_cast h1
      have h4 : ((N / T_Q : ℕ) : ℝ) ≤ (N : ℝ) / T_Q := Nat.cast_div_le
      push_cast at h3; nlinarith only [h3, h4, Nat.cast_nonneg (α := ℝ) q]
    have h1NQ : (1 : ℝ) ≤ (N : ℝ) / Q := (one_le_div hQpos).mpr (hU2_58.trans hU2N)
    have hNTQ : (N : ℝ) / T_Q ≤ (N : ℝ) / Q := div_le_div_of_nonneg_left hN0.le hQpos (hU2_58.trans hTQlo)
    calc (E_Q.card : ℝ) ≤ 2 * (q : ℝ) * ((N : ℝ) / T_Q + 1) := h2
      _ ≤ 2 * (q : ℝ) * ((N : ℝ) / Q + (N : ℝ) / Q) := by gcongr
      _ = 4 * (q : ℝ) * N / Q := by ring
  have hEsqf : (E_sqf.card : ℝ) ≤ 12 * N / Q := by
    let S3 := (Ioc 0 (3 * N)).filter fun m => ¬ Squarefree (roughPart w m)
    have hsub1 : (I.filter fun n => ¬ Squarefree (roughPart w n)) ⊆ S3 := fun n hn => by
      obtain ⟨hI, hns⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hNpos.trans_le hlo, by omega⟩, hns⟩
    have hcard2 : (I.filter fun n => ¬ Squarefree (roughPart w (n + h))).card ≤ S3.card :=
      Finset.card_le_card_of_injOn (fun n => n + h) (fun n hn => by
        obtain ⟨hI, hns⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        dsimp only
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hns⟩) (fun _ _ _ _ h' => Nat.add_right_cancel h')
    have hEs : E_sqf.card ≤ S3.card + S3.card := by
      have hu : E_sqf ⊆ (I.filter fun n => ¬ Squarefree (roughPart w n)) ∪ (I.filter fun n => ¬ Squarefree (roughPart w (n + h))) := by
        intro n hn; obtain ⟨hI, h1 | h2⟩ := mem_filter.mp hn
        · exact mem_union_left _ (mem_filter.mpr ⟨hI, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hI, h2⟩)
      exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add (card_le_card hsub1) hcard2))
    have hc3 := rough_not_squarefree_count w (3 * N) (by omega)
    have hfrac : 2 / (w : ℝ) ≤ 4 / Q := hs.2.2.2.2.2
    have hEs' : (E_sqf.card : ℝ) ≤ 2 * (3 * (N : ℝ) / w) := by
      have : (E_sqf.card : ℝ) ≤ S3.card + S3.card := by exact_mod_cast hEs
      push_cast at hc3; linarith only [this, hc3]
    calc (E_sqf.card : ℝ) ≤ 3 * N * (2 / (w : ℝ)) := by linarith only [hEs', show 2 * (3 * (N : ℝ) / w) = 3 * N * (2 / (w : ℝ)) by ring]
      _ ≤ 3 * N * (4 / Q) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 12 * N / Q := by ring
  have hEsm : (E_sm.card : ℝ) ≤ 8 * B * N / Q := by
    let A3 := smoothExceptional (3 * N) w (exp R)
    have hsub1 : (I.filter fun n => exp R < (smoothPart w n : ℝ)) ⊆ A3 := fun n hn => by
      obtain ⟨hI, hlt⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
      exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hNpos.trans_le hlo, by omega⟩, Or.inl hlt⟩
    have hcard2 : (I.filter fun n => exp R < (smoothPart w (n + h) : ℝ)).card ≤ A3.card :=
      Finset.card_le_card_of_injOn (fun n => n + h) (fun n hn => by
        obtain ⟨hI, hlt⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        dsimp only
        exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hlt⟩) (fun _ _ _ _ h' => Nat.add_right_cancel h')
    have hEa : E_sm.card ≤ A3.card + A3.card := by
      have hu : E_sm ⊆ (I.filter fun n => exp R < (smoothPart w n : ℝ)) ∪ (I.filter fun n => exp R < (smoothPart w (n + h) : ℝ)) := by
        intro n hn; obtain ⟨hI, h1 | h2⟩ := mem_filter.mp hn
        · exact mem_union_left _ (mem_filter.mpr ⟨hI, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hI, h2⟩)
      exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add (card_le_card hsub1) hcard2))
    obtain ⟨hwT, htail, _⟩ := hx
    have hs3 := hsize (3 * N) w (exp R) hw2 hwT (by push_cast; linarith only [hTR, hN1])
    have hUQ : 1 / U ≤ 1 / Q := one_div_le_one_div_of_le hQpos (rpow_le_self_of_one_le hU1 (by norm_num))
    have hEa' : (E_sm.card : ℝ) ≤ 2 * (B * (3 * (N : ℝ) + 1) * (1 / Q)) := by
      have h1 : (E_sm.card : ℝ) ≤ A3.card + A3.card := by exact_mod_cast hEa
      have h2 := hs3.trans (mul_le_mul_of_nonneg_left (htail.trans hUQ) (by positivity))
      push_cast at h2; linarith only [h1, h2]
    have h3N1 : 3 * (N : ℝ) + 1 ≤ 4 * N := by linarith only [hN1]
    calc (E_sm.card : ℝ) ≤ 2 * (B * (3 * (N : ℝ) + 1) * (1 / Q)) := hEa'
      _ ≤ 2 * (B * (4 * N) * (1 / Q)) := by gcongr
      _ = 8 * B * N / Q := by ring
  have hEtau : (E_tau.card : ℝ) ≤ 6 * D * N / Q := by
    let D3 := (range (3 * N)).filter fun m => U < (tau (smoothPart w (m + 1)) : ℝ)
    have hcard1 : (I.filter fun n => U < (tau (smoothPart w n) : ℝ)).card ≤ D3.card :=
      Finset.card_le_card_of_injOn (fun n => n - 1) (fun n hn => by
        obtain ⟨hI, hlt⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        dsimp only
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [show n - 1 + 1 = n by omega] using hlt⟩)
        (fun i hi j hj he => by
          have := (mem_Ico.mp (mem_filter.mp hi).1).1; have := (mem_Ico.mp (mem_filter.mp hj).1).1; dsimp only at he; omega)
    have hcard2 : (I.filter fun n => U < (tau (smoothPart w (n + h)) : ℝ)).card ≤ D3.card :=
      Finset.card_le_card_of_injOn (fun n => n + h - 1) (fun n hn => by
        obtain ⟨hI, hlt⟩ := mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        dsimp only
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [show n + h - 1 + 1 = n + h by omega] using hlt⟩)
        (fun i hi j hj he => by
          have := (mem_Ico.mp (mem_filter.mp hi).1).1; have := (mem_Ico.mp (mem_filter.mp hj).1).1; dsimp only at he; omega)
    have hEt : E_tau.card ≤ D3.card + D3.card := by
      have hu : E_tau ⊆ (I.filter fun n => U < (tau (smoothPart w n) : ℝ)) ∪ (I.filter fun n => U < (tau (smoothPart w (n + h)) : ℝ)) := by
        intro n hn; obtain ⟨hI, h1 | h2⟩ := mem_filter.mp hn
        · exact mem_union_left _ (mem_filter.mpr ⟨hI, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hI, h2⟩)
      exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add hcard1 hcard2))
    have ht3 : (D3.card : ℝ) ≤ D * ((3 * N : ℕ) : ℝ) * log w / U := htau (3 * N) U hUpos
    have hdivQ : log w / U ≤ 1 / Q := hx.2.2
    have hEt' : (E_tau.card : ℝ) ≤ 6 * D * N * (log w / U) := by
      have h1 : (E_tau.card : ℝ) ≤ D3.card + D3.card := by exact_mod_cast hEt
      push_cast at ht3
      linarith only [h1, ht3, show 6 * D * (N : ℝ) * (log w / U) = 2 * (D * (3 * (N : ℝ)) * log w / U) by ring]
    exact hEt'.trans ((mul_le_mul_of_nonneg_left hdivQ (by positivity)).trans_eq (by ring))
  have hEcard : (E.card : ℝ) ≤ (4 * (q : ℝ) + 12 + 8 * B + 6 * D + 1) * N / Q := by
    have hsum : E.card ≤ E_Q.card + E_sqf.card + E_sm.card + E_tau.card :=
      (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)
    have hsum' : (E.card : ℝ) ≤ E_Q.card + E_sqf.card + E_sm.card + E_tau.card := by exact_mod_cast hsum
    have hN1Q : 0 ≤ (N : ℝ) / Q := by positivity
    linarith only [hsum', hEQ, hEsqf, hEsm, hEtau, hN1Q,
      show (4 * (q : ℝ) + 12 + 8 * B + 6 * D + 1) * N / Q =
        4 * (q : ℝ) * N / Q + 12 * N / Q + 8 * B * N / Q + 6 * D * N / Q + N / Q by ring]
  rw [abs_le]; constructor <;> linarith only [hl1, hr1, hEcard]

/-- Main-term comparison between profile-weighted good-pair smoothed model sums and
`(N / l) * cPiltzShiftAP k h l b * latticeGaussianMass U 0`. -/
theorem shifted_piltz_main_err
    {η : 𝓢(ℝ, ℂ)} {Ksm Dtail U R : ℝ} {k N w z l h T_Q : ℕ} {b : ℤ}
    (hk : 2 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h) (hw0 : 0 < w) (hTQ1 : 1 ≤ T_Q) (hTQ2 : 2 ≤ T_Q)
    (hKsm : 0 ≤ Ksm) (hN0 : 0 < (N : ℝ)) (hU16 : 16 ≤ U)
    (hTQlo : U ^ 2 ≤ (T_Q : ℝ)) (hTQhi : (T_Q : ℝ) ≤ 2 * U ^ 2)
    (hlogTU : log (4 * U ^ 2) ≤ U ^ (3 / 8 : ℝ)) (hRU : R / U ≤ 1 / U ^ (5 / 8 : ℝ))
    (hwQ : 2 / (w : ℝ) ≤ 4 / U ^ (5 / 8 : ℝ))
    (htail : 1 - ∑ j ∈ tauRetainedPairs w (exp R) U, smoothPairModelMass w j ≤ Dtail / U ^ (5 / 8 : ℝ))
    (hG : ∀ m : ℤ, ‖smoothedPointMass (primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))) η R m -
        (latticeGaussianMass U m : ℂ)‖ ≤ Ksm * R / U) :
    let band := z.primesLE \ w.primesLE
    let Mband := primeModelSum .total (fun p : band => (p : ℕ))
    let q := (badPrimes l h).card
    let Csh : ℝ := 2 * ((k - 1 : ℕ) : ℝ) * ((q : ℝ) + 1)
    ‖(∑ ac ∈ badProfiles l h T_Q, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
        ∑ j ∈ piltzGoodRetained k l h w (exp R) U ac,
          (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) -
      ((N : ℂ) / l) * ((cPiltzShiftAP k h l b * latticeGaussianMass U 0 : ℝ) : ℂ)‖ ≤
      ((N : ℝ) / l) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) + 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := by
  intro band Mband q Csh
  have hUpos : 0 < U := by linarith only [hU16]
  have hQpos : 0 < U ^ (5 / 8 : ℝ) := rpow_pos_of_pos hUpos _
  let g := latticeGaussianMass U 0
  have hg0 : 0 ≤ g := by unfold g latticeGaussianMass; positivity
  have hg1 : g ≤ 1 := by
    unfold g latticeGaussianMass; rw [div_le_one (by positivity)]
    have hE : exp (-((0 : ℝ) ^ 2) / (4 * U)) = 1 := by simp
    have hd : 1 ≤ sqrt (π * U) := Real.one_le_sqrt.mpr (by nlinarith only [pi_gt_three, hU16])
    linarith only [hE, hd]
  have hw_bounds := sum_badProfileWeight_bounds hl hh hTQ1 b
  have hw_le : ∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 ≤ 1 / (l : ℝ) := by linarith only [hw_bounds.1]
  have hgtail : 1 - ∑ j ∈ goodRetainedPairs w l h (exp R) U, goodPairModelMass w l h j ≤ Dtail / U ^ (5 / 8 : ℝ) := by
    have := goodPairModelMass_sum_ge_tauRetained w l h (exp R) U; linarith only [htail, this]
  let Smain : ℂ := ∑ ac ∈ badProfiles l h T_Q,
    ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * ((cPiltzCond k l h ac.1 ac.2 * g : ℝ) : ℂ)
  let Smod : ℂ := ∑ ac ∈ badProfiles l h T_Q, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
    ∑ j ∈ piltzGoodRetained k l h w (exp R) U ac,
      (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)
  have htri := norm_sub_le_norm_sub_add_norm_sub Smod Smain
    (((N : ℂ) / l) * ((cPiltzShiftAP k h l b * g : ℝ) : ℂ))
  have hpart1 : ‖Smod - Smain‖ ≤ ((N : ℝ) / l) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) := by
    dsimp only [Smod, Smain]; rw [← sum_sub_distrib]; refine (norm_sum_le ..).trans ?_
    have hpt (ac : (badPrimes l h → ℕ) × (badPrimes l h → ℕ)) (hac : ac ∈ badProfiles l h T_Q) :
        ‖((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) *
            (∑ j ∈ piltzGoodRetained k l h w (exp R) U ac,
              (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) -
          ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * ((cPiltzCond k l h ac.1 ac.2 * g : ℝ) : ℂ)‖ ≤
        (N : ℝ) * badProfileWeight l h b ac.1 ac.2 * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) := by
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (badProfileWeight_nonneg ..)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN0.le (badProfileWeight_nonneg ..))
      let J := goodRetainedPairs w l h (exp R) U
      have hJadm : ∀ j ∈ J, goodAdmissible w l h j := fun j hj => (mem_filter.mp hj).2.1
      let W (j : ℕ × ℕ) : ℝ := if piltzGoodCoreMatch k l h ac j then goodPairModelMass w l h j else 0
      have hW0 (j) : 0 ≤ W j := by unfold W; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
      have hW1 : ∑ j ∈ J, W j ≤ 1 :=
        (sum_le_sum fun j _ => by unfold W; split_ifs <;> [exact le_rfl; exact measureReal_nonneg]).trans
          (goodPairModelMass_sum_le_one w l h J hJadm)
      have hSeq : (∑ j ∈ piltzGoodRetained k l h w (exp R) U ac,
            (goodPairModelMass w l h j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) =
          ∑ j ∈ J, (W j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j) := by
        unfold piltzGoodRetained; rw [sum_filter]; apply sum_congr rfl; intro j _; unfold W; split_ifs <;> simp
      rw [hSeq]
      have hsub1 : ‖(∑ j ∈ J, (W j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) -
          (((∑ j ∈ J, W j) * g : ℝ) : ℂ)‖ ≤ (Ksm + Csh) / U ^ (5 / 8 : ℝ) := by
        have heq : (∑ j ∈ J, (W j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j)) -
            (((∑ j ∈ J, W j) * g : ℝ) : ℂ) =
            ∑ j ∈ J, (W j : ℂ) * (smoothedPointMass Mband η R (piltzGoodShift k l h ac j) - (g : ℂ)) := by
          push_cast; rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
        rw [heq]; refine (norm_sum_le ..).trans ?_
        have hj_err (j : ℕ × ℕ) (hj : j ∈ J) :
            ‖(W j : ℂ) * (smoothedPointMass Mband η R (piltzGoodShift k l h ac j) - (g : ℂ))‖ ≤
              W j * ((Ksm + Csh) / U ^ (5 / 8 : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 j)]
          apply mul_le_mul_of_nonneg_left _ (hW0 j)
          let Δ := piltzGoodShift k l h ac j
          have h1 := hG Δ
          have h2 : |latticeGaussianMass U (Δ : ℝ) - g| ≤ |(Δ : ℝ)| / U := by
            have hsym : latticeGaussianMass U (Δ : ℝ) = latticeGaussianMass U (-(Δ : ℝ)) := by
              unfold latticeGaussianMass; simp
            rw [hsym]; simpa using latticeGaussianMass_shift_lipschitz hUpos 0 Δ
          have hΔ := piltzGoodShift_bound hk (by linarith only [hU16]) hTQ2 hac hj
          have hlog1 : log (2 * (T_Q : ℝ)) ≤ U ^ (3 / 8 : ℝ) :=
            (log_le_log (by positivity) (by linarith only [hTQhi])).trans hlogTU
          have hlog2 : log U ≤ U ^ (3 / 8 : ℝ) :=
            (log_le_log hUpos (by nlinarith only [hU16])).trans hlogTU
          have hΔ_le : |(Δ : ℝ)| ≤ Csh * U ^ (3 / 8 : ℝ) := by
            have hqlog : (q : ℝ) * log (2 * (T_Q : ℝ)) + log U ≤ ((q : ℝ) + 1) * U ^ (3 / 8 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg (α := ℝ) q)
              linarith only [this, hlog2]
            exact hΔ.trans ((mul_le_mul_of_nonneg_left hqlog (by positivity)).trans_eq (by dsimp only [Csh]; ring))
          have hΔU : |(Δ : ℝ)| / U ≤ Csh / U ^ (5 / 8 : ℝ) := by
            have hU38 : U = U ^ (3 / 8 : ℝ) * U ^ (5 / 8 : ℝ) := by rw [← rpow_add hUpos]; norm_num
            calc |(Δ : ℝ)| / U ≤ (Csh * U ^ (3 / 8 : ℝ)) / (U ^ (3 / 8 : ℝ) * U ^ (5 / 8 : ℝ)) := by
                  rw [← hU38]; exact div_le_div_of_nonneg_right hΔ_le hUpos.le
              _ = Csh / U ^ (5 / 8 : ℝ) := by field_simp [(rpow_pos_of_pos hUpos (3 / 8 : ℝ)).ne']
          have hK1 : Ksm * R / U ≤ Ksm / U ^ (5 / 8 : ℝ) := by
            rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hRU hKsm).trans_eq (by ring)
          have htri' := norm_sub_le_norm_sub_add_norm_sub (smoothedPointMass Mband η R Δ)
            (latticeGaussianMass U (Δ : ℝ) : ℂ) (g : ℂ)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri'
          linarith only [htri', h1, h2, hΔU, hK1,
            show (Ksm + Csh) / U ^ (5 / 8 : ℝ) = Ksm / U ^ (5 / 8 : ℝ) + Csh / U ^ (5 / 8 : ℝ) by ring]
        calc _ ≤ ∑ j ∈ J, W j * ((Ksm + Csh) / U ^ (5 / 8 : ℝ)) := sum_le_sum hj_err
          _ = (∑ j ∈ J, W j) * ((Ksm + Csh) / U ^ (5 / 8 : ℝ)) := (sum_mul ..).symm
          _ ≤ (Ksm + Csh) / U ^ (5 / 8 : ℝ) := mul_le_of_le_one_left (by positivity) hW1
      have hsub2 : ‖(((∑ j ∈ J, W j) * g : ℝ) : ℂ) - ((cPiltzCond k l h ac.1 ac.2 * g : ℝ) : ℂ)‖ ≤
          (Dtail + 4) / U ^ (5 / 8 : ℝ) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hg0]
        have hmass := piltz_good_mass_error hk hw0 ac J hJadm
        have h1 : |(∑ j ∈ J, W j) - cPiltzCond k l h ac.1 ac.2| ≤ (Dtail + 4) / U ^ (5 / 8 : ℝ) := by
          linarith only [hmass, hgtail, hwQ, show (Dtail + 4) / U ^ (5 / 8 : ℝ) = Dtail / U ^ (5 / 8 : ℝ) + 4 / U ^ (5 / 8 : ℝ) by ring]
        exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans h1
      have htri'' := norm_sub_le_norm_sub_add_norm_sub
        (∑ j ∈ J, (W j : ℂ) * smoothedPointMass Mband η R (piltzGoodShift k l h ac j))
        (((∑ j ∈ J, W j) * g : ℝ) : ℂ) ((cPiltzCond k l h ac.1 ac.2 * g : ℝ) : ℂ)
      linarith only [htri'', hsub1, hsub2,
        show (Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ) = (Ksm + Csh) / U ^ (5 / 8 : ℝ) + (Dtail + 4) / U ^ (5 / 8 : ℝ) by ring]
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_mul, ← mul_sum]
    have hDnn : 0 ≤ (Dtail + 4) / U ^ (5 / 8 : ℝ) := by
      have h0 : 0 ≤ 1 - ∑ j ∈ goodRetainedPairs w l h (exp R) U, goodPairModelMass w l h j :=
        sub_nonneg.mpr (goodPairModelMass_sum_le_one w l h _ fun j hj => (mem_filter.mp hj).2.1)
      linarith only [h0, hgtail, show (0 : ℝ) ≤ 4 / U ^ (5 / 8 : ℝ) by positivity,
        show (Dtail + 4) / U ^ (5 / 8 : ℝ) = Dtail / U ^ (5 / 8 : ℝ) + 4 / U ^ (5 / 8 : ℝ) by ring]
    have hcoeff : 0 ≤ (Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ) := by
      linarith only [hDnn, show (0 : ℝ) ≤ (Ksm + Csh) / U ^ (5 / 8 : ℝ) by positivity,
        show (Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ) = (Ksm + Csh) / U ^ (5 / 8 : ℝ) + (Dtail + 4) / U ^ (5 / 8 : ℝ) by ring]
    calc (N : ℝ) * (∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ))
        ≤ (N : ℝ) * (1 / (l : ℝ)) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le hN0.le) hcoeff
      _ = ((N : ℝ) / l) * ((Ksm + Csh + Dtail + 4) / U ^ (5 / 8 : ℝ)) := by ring
  have hpart2 : ‖Smain - ((N : ℂ) / l) * ((cPiltzShiftAP k h l b * g : ℝ) : ℂ)‖ ≤ 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := by
    have hSeq : Smain - ((N : ℂ) / l) * ((cPiltzShiftAP k h l b * g : ℝ) : ℂ) =
        (((N : ℝ) * ((∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) -
          cPiltzShiftAP k h l b / l) * g : ℝ) : ℂ) := by
      dsimp only [Smain]
      have h1 : (∑ ac ∈ badProfiles l h T_Q, ((N : ℂ) * (badProfileWeight l h b ac.1 ac.2 : ℂ)) * ((cPiltzCond k l h ac.1 ac.2 * g : ℝ) : ℂ)) =
          ((N : ℂ) * ((∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2 : ℝ) : ℂ)) * (g : ℂ) := by
        push_cast; rw [mul_sum, sum_mul]; apply sum_congr rfl; intro ac _; ring
      rw [h1]; push_cast; ring
    rw [hSeq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hN0, abs_of_nonneg hg0]
    have htr := cPiltzShiftAP_trunc_bound (k := k) hl hh hTQ1 b
    have hdiff : |(∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) -
        cPiltzShiftAP k h l b / l| ≤ 4 * (q : ℝ) / T_Q := by
      rw [abs_sub_comm, abs_of_nonneg htr.1]; exact htr.2
    have hU2_58 : U ^ (5 / 8 : ℝ) ≤ U ^ 2 := by
      rw [show U ^ 2 = U ^ (2 : ℝ) by norm_cast]; exact rpow_le_rpow_of_exponent_le (by linarith only [hU16]) (by norm_num)
    calc (N : ℝ) * |(∑ ac ∈ badProfiles l h T_Q, badProfileWeight l h b ac.1 ac.2 * cPiltzCond k l h ac.1 ac.2) -
            cPiltzShiftAP k h l b / l| * g
        ≤ (N : ℝ) * (4 * (q : ℝ) / T_Q) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hdiff hN0.le) hg1 hg0 (by positivity)
      _ = 4 * (q : ℝ) * N / T_Q := by ring
      _ ≤ 4 * (q : ℝ) * N / U ^ (5 / 8 : ℝ) := div_le_div_of_nonneg_left (by positivity) hQpos (hU2_58.trans hTQlo)
  exact htri.trans (add_le_add hpart1 hpart2)

end
end AllScalesEPSElliott
