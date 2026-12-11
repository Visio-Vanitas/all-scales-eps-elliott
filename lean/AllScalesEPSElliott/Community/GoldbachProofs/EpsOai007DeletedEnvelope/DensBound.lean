import Mathlib
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.Defs
import AllScalesEPSElliott.Community.GoldbachProofs.EpsOai007DeletedEnvelope.PrimeCosine


/-!
Vendored from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0 License)
Upstream path: `lean/Conjectures/Erdos/EpsOai007DeletedEnvelope/DensBound.lean`
Upstream commit: `22b6047970b32bf741b4381b3250bb02f847ca40`
-/

/-!
# Density exceedance bound `dens_bound` for the deleted-edge envelope

Combines Markov's inequality, truncated even-order Bonferroni sieving on `Q \ (q₁ ∪ q₂)`,
exact residue counting on `Icc 1 (N j)`, the prime reciprocal bound `sum_inv_Q_le`, and the
Fejer anti-concentration bound `anti_conc_Q` to establish `dens_bound`.
-/

namespace EpsOai007DeletedEnvelope

open Finset Classical

/-! ## Elementary counting, divisibility, and truncated alternating product helpers -/

private lemma card_Icc_dvd_eq (N M : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => M ∣ n)).card = N / M := by
  have hbij : (Finset.Icc 1 N).filter (fun n : ℕ => M ∣ n) =
      (Finset.Icc 1 (N / M)).image (fun k => k * M) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm k M⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hn1
      · exact (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact hnN)
    · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
      have h1 : 1 ≤ k * M := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) hM.ne')
      have h2 : k * M ≤ N := (Nat.le_div_iff_mul_le hM).mp hkdiv
      exact ⟨⟨h1, h2⟩, ⟨k, mul_comm k M⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hM hab),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / M) 1

private lemma signed_mul_card_Icc_dvd_le (c : ℝ) (N M : ℕ) (hM : 0 < M) :
    c * (((Finset.Icc 1 N).filter (fun n : ℕ => M ∣ n)).card : ℝ) ≤
      c * ((N : ℝ) / (M : ℝ)) + |c| := by
  rw [card_Icc_dvd_eq N M hM]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hhi : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
  have hlo : (N : ℝ) / (M : ℝ) - 1 ≤ ((N / M : ℕ) : ℝ) := by
    have hmod : N % M < M := Nat.mod_lt N hM
    have hdm : M * (N / M) + N % M = N := Nat.div_add_mod N M
    have hlt : N < M * (N / M + 1) := by nlinarith
    have hltR : (N : ℝ) < (M : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : (N : ℝ) / (M : ℝ) < ((N / M : ℕ) : ℝ) + 1 := (div_lt_iff₀' hMpos).mpr hltR
    linarith
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    have h1 := mul_le_mul_of_nonneg_left hhi hc
    linarith
  · rw [abs_of_neg hc]
    have h1 := mul_le_mul_of_nonpos_left hlo hc.le
    linarith

private lemma padProd_primes_dvd_iff {U : Finset ℕ} (hU : ∀ p ∈ U, Nat.Prime p) (n : ℕ) :
    padProd U ∣ n ↔ ∀ p ∈ U, p ∣ n := by
  unfold padProd
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : Nat.Prime a := hU a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hU p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hap (hs p hp)).mpr fun hEq => ha (hEq ▸ hp)
    rw [Finset.prod_insert ha]
    constructor
    · intro hmul p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact (dvd_mul_right p _).trans hmul
      · exact (ih hs).mp ((dvd_mul_left _ a).trans hmul) p hps
    · intro hall
      have ha_dvd : a ∣ n := hall a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ n :=
        (ih hs).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp)
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma padProd_primes_pos {U : Finset ℕ} (hU : ∀ p ∈ U, Nat.Prime p) :
    0 < padProd U := by
  unfold padProd
  exact Finset.prod_pos fun p hp => (hU p hp).pos

private lemma padProd_D_primeFactors_eq (E : EnvData) {d : ℕ} (hd : d ∈ E.D) :
    padProd d.primeFactors = d := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hd
  have hpr : ∀ i : Fin E.J, Nat.Prime (t i : ℕ) := fun i => (E.hband i _ (t i).2).1
  have hne : ∀ i j : Fin E.J, i ≠ j → (t i : ℕ) ≠ (t j : ℕ) := by
    intro i j hij hEq
    exact Finset.disjoint_left.mp (E.hdisj i j hij) (t i).2 (hEq ▸ (t j).2)
  have hpf : (∏ i : Fin E.J, (t i : ℕ)).primeFactors =
      Finset.univ.image (fun i : Fin E.J => (t i : ℕ)) := by
    have hprod_pf : ∀ (s : Finset (Fin E.J)),
        (∏ i ∈ s, (t i : ℕ)).primeFactors = s.image (fun i => (t i : ℕ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs0 : ∏ i ∈ s, (t i : ℕ) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; exact fun i _ => (hpr i).ne_zero
        rw [Finset.prod_insert ha, Nat.primeFactors_mul (hpr a).ne_zero hs0,
          (hpr a).primeFactors, ih, Finset.image_insert, Finset.singleton_union]
    exact hprod_pf Finset.univ
  unfold padProd
  rw [hpf, Finset.prod_image]
  intro i _ j _ hEq
  by_contra hij; exact hne i j hij hEq

private lemma prod_eq_sum_superset {α : Type*} [DecidableEq α]
    (s R : Finset α) (hRs : R ⊆ s) (x : α → ℝ) :
    ∏ a ∈ R, x a =
      ∑ T ∈ s.powerset.filter (fun T => R ⊆ T),
        (∏ a ∈ T, x a) * (∏ a ∈ s \ T, (1 - x a)) := by
  have h1 : (1 : ℝ) = ∏ a ∈ s \ R, (x a + (1 - x a)) := by
    symm; exact Finset.prod_eq_one fun a _ => by ring
  rw [Finset.prod_add] at h1
  calc ∏ a ∈ R, x a = (∏ a ∈ R, x a) * 1 := (mul_one _).symm
    _ = (∏ a ∈ R, x a) *
          ∑ U ∈ (s \ R).powerset, (∏ a ∈ U, x a) * (∏ a ∈ (s \ R) \ U, (1 - x a)) := by rw [← h1]
    _ = ∑ U ∈ (s \ R).powerset,
          (∏ a ∈ R, x a) * ((∏ a ∈ U, x a) * (∏ a ∈ (s \ R) \ U, (1 - x a))) := Finset.mul_sum _ _ _
    _ = ∑ T ∈ s.powerset.filter (fun T => R ⊆ T),
          (∏ a ∈ T, x a) * (∏ a ∈ s \ T, (1 - x a)) := by
        refine Finset.sum_bij (fun U _ => R ∪ U) ?_ ?_ ?_ ?_
        · intro U hU
          rw [Finset.mem_powerset] at hU
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hRs (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · intro U₁ hU₁ U₂ hU₂ hEq
          rw [Finset.mem_powerset] at hU₁ hU₂
          have hd1 : Disjoint R U₁ := Finset.disjoint_sdiff.mono_right hU₁
          have hd2 : Disjoint R U₂ := Finset.disjoint_sdiff.mono_right hU₂
          have h := congrArg (fun T => T \ R) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨T \ R, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Subset.rfl), ?_⟩
          exact Finset.union_sdiff_of_subset hT.2
        · intro U hU
          rw [Finset.mem_powerset] at hU
          have hd : Disjoint R U := Finset.disjoint_sdiff.mono_right hU
          have hsdiff : (s \ R) \ U = s \ (R ∪ U) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [← mul_assoc, ← Finset.prod_union hd, hsdiff]

private lemma alt_choose_sum (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose N k : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (N - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hN1 : N - 1 + 1 = N := by omega
    have hpas : Nat.choose N (m + 1) = Nat.choose (N - 1) m + Nat.choose (N - 1) (m + 1) := by
      conv_lhs => rw [← hN1]
      exact Nat.choose_succ_succ (N - 1) m
    rw [hpas, Nat.cast_add, pow_succ]
    ring

private lemma sum_powerset_filter_card_le {α : Type*} [DecidableEq α]
    (T : Finset α) (m : ℕ) (f : ℕ → ℝ) :
    ∑ R ∈ T.powerset.filter (fun R => R.card ≤ m), f R.card =
      ∑ k ∈ Finset.range (m + 1), f k * (Nat.choose T.card k : ℝ) := by
  have hEq : T.powerset.filter (fun R => R.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun k => T.powersetCard k) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hRT, hle⟩
      exact ⟨R.card, by omega, hRT, rfl⟩
    · rintro ⟨k, hk, hRT, hcard⟩
      exact ⟨hRT, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) (fun k => T.powersetCard k) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro R h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hEq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : ∑ R ∈ T.powersetCard k, f R.card = ∑ _R ∈ T.powersetCard k, f k :=
    Finset.sum_congr rfl fun R hR => by rw [(Finset.mem_powersetCard.mp hR).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma alt_sum_powerset_bounds {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hx : ∀ a ∈ s, 0 ≤ x a ∧ x a ≤ 1) (r : ℕ) :
    0 ≤ ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r),
          (-1 : ℝ) ^ R.card * ∏ a ∈ R, x a ∧
    ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r),
          (-1 : ℝ) ^ R.card * ∏ a ∈ R, x a ≤
      (∏ a ∈ s, (1 - x a)) + ∑ R ∈ s.powersetCard (2 * r), ∏ a ∈ R, x a := by
  set P : Finset α → ℝ := fun T => (∏ a ∈ T, x a) * (∏ a ∈ s \ T, (1 - x a))
  have hP_nn : ∀ T ∈ s.powerset, 0 ≤ P T := by
    intro T hT
    have hTs := Finset.mem_powerset.mp hT
    refine mul_nonneg (Finset.prod_nonneg fun a ha => (hx a (hTs ha)).1) ?_
    exact Finset.prod_nonneg fun a ha => sub_nonneg.mpr (hx a (Finset.mem_sdiff.mp ha).1).2
  have hswap :
      ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card * ∏ a ∈ R, x a =
      ∑ T ∈ s.powerset, P T *
        (∑ R ∈ T.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card) := by
    calc ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card * ∏ a ∈ R, x a
        = ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r),
            ∑ T ∈ s.powerset.filter (fun T => R ⊆ T), (-1 : ℝ) ^ R.card * P T := by
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [prod_eq_sum_superset s R (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1) x,
            Finset.mul_sum]
      _ = ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r),
            ∑ T ∈ s.powerset, if R ⊆ T then (-1 : ℝ) ^ R.card * P T else 0 := by
          refine Finset.sum_congr rfl fun R _ => Finset.sum_filter _ _
      _ = ∑ T ∈ s.powerset,
            ∑ R ∈ s.powerset.filter (fun R => R.card ≤ 2 * r),
              if R ⊆ T then (-1 : ℝ) ^ R.card * P T else 0 := Finset.sum_comm
      _ = ∑ T ∈ s.powerset, P T *
            (∑ R ∈ T.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTs := Finset.mem_powerset.mp hT
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : (s.powerset.filter (fun R => R.card ≤ 2 * r)).filter (fun R => R ⊆ T) =
              T.powerset.filter (fun R => R.card ≤ 2 * r) := by
            ext R
            simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun ⟨⟨_, hle⟩, hRT⟩ => ⟨hRT, hle⟩, fun ⟨hRT, hle⟩ => ⟨⟨hRT.trans hTs, hle⟩, hRT⟩⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun R _ => mul_comm _ _
  have hinner : ∀ T ∈ s.powerset,
      ∑ R ∈ T.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card =
      if T = ∅ then (1 : ℝ) else (Nat.choose (T.card - 1) (2 * r) : ℝ) := by
    intro T _
    rw [sum_powerset_filter_card_le T (2 * r) (fun k => (-1 : ℝ) ^ k)]
    split_ifs with hT
    · subst hT
      simp [Finset.sum_range_succ']
    · have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      rw [alt_choose_sum T.card hpos (2 * r)]
      have hev : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      rw [hev, one_mul]
  have htail_swap :
      ∑ R ∈ s.powersetCard (2 * r), ∏ a ∈ R, x a =
      ∑ T ∈ s.powerset, P T * (Nat.choose T.card (2 * r) : ℝ) := by
    calc ∑ R ∈ s.powersetCard (2 * r), ∏ a ∈ R, x a
        = ∑ R ∈ s.powersetCard (2 * r), ∑ T ∈ s.powerset.filter (fun T => R ⊆ T), P T := by
          refine Finset.sum_congr rfl fun R hR =>
            prod_eq_sum_superset s R (Finset.mem_powersetCard.mp hR).1 x
      _ = ∑ R ∈ s.powersetCard (2 * r), ∑ T ∈ s.powerset, if R ⊆ T then P T else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ T ∈ s.powerset, ∑ R ∈ s.powersetCard (2 * r), if R ⊆ T then P T else 0 :=
          Finset.sum_comm
      _ = ∑ T ∈ s.powerset, P T * (Nat.choose T.card (2 * r) : ℝ) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTs := Finset.mem_powerset.mp hT
          rw [← Finset.sum_filter]
          have hfilt : (s.powersetCard (2 * r)).filter (fun R => R ⊆ T) = T.powersetCard (2 * r) := by
            ext R
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨_, hc⟩, hRT⟩ => ⟨hRT, hc⟩, fun ⟨hRT, hc⟩ => ⟨⟨hRT.trans hTs, hc⟩, hRT⟩⟩
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
  rw [hswap]
  constructor
  · refine Finset.sum_nonneg fun T hT => ?_
    rw [hinner T hT]
    refine mul_nonneg (hP_nn T hT) ?_
    split_ifs <;> positivity
  · rw [htail_swap]
    have hP0 : P ∅ = ∏ a ∈ s, (1 - x a) := by simp [P]
    rw [← hP0]
    have hsplit : ∑ T ∈ s.powerset, P T *
        (∑ R ∈ T.powerset.filter (fun R => R.card ≤ 2 * r), (-1 : ℝ) ^ R.card) =
        P ∅ + ∑ T ∈ s.powerset.erase ∅, P T * (Nat.choose (T.card - 1) (2 * r) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]
      congr 1
      · rw [hinner ∅ (Finset.empty_mem_powerset s)]; simp
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
        rw [hinner T (Finset.mem_of_mem_erase hT), ite_eq_right hTne]
    rw [hsplit]
    refine add_le_add le_rfl ?_
    calc ∑ T ∈ s.powerset.erase ∅, P T * (Nat.choose (T.card - 1) (2 * r) : ℝ)
        ≤ ∑ T ∈ s.powerset.erase ∅, P T * (Nat.choose T.card (2 * r) : ℝ) := by
          refine Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_
            (hP_nn T (Finset.mem_of_mem_erase hT))
          exact_mod_cast Nat.choose_le_choose (2 * r) (Nat.sub_le T.card 1)
      _ ≤ ∑ T ∈ s.powerset, P T * (Nat.choose T.card (2 * r) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun T hT _ =>
            mul_nonneg (hP_nn T hT) (by positivity)

/-! ## Unweighted pair sum identity and bounded-size subset cardinality bound -/

private lemma sum_powerset_insert_eq' {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ q ∈ (insert a s).powerset, f q =
      (∑ q ∈ s.powerset, f q) + ∑ q ∈ s.powerset, f (insert a q) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
    exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
  rw [Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_image fun u hu v hv huv => ?_
  have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
  have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
  have h1 := congrArg (fun t => t.erase a) huv
  simpa [Finset.erase_insert hau, Finset.erase_insert hav] using h1

private lemma sum_pair_unweighted (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) :
    ∑ q₁ ∈ Q.powerset, ∑ q₂ ∈ Q.powerset,
      (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) =
    ∏ p ∈ Q, (1 + (24 : ℝ) / (5 * (p : ℝ))) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 0 < a := hQ a (Finset.mem_insert_self a s)
    have hs_pos : ∀ p ∈ s, 0 < p := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, ← ih hs_pos]
    rw [sum_powerset_insert_eq' ha]
    simp_rw [sum_powerset_insert_eq' ha]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    set F : Finset ℕ → Finset ℕ → ℝ := fun q₁ q₂ =>
      (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹)
    have hny : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        F q₁ (insert a q₂) = (4 : ℝ) / (5 * (a : ℝ)) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      have ha1 : a ∉ q₁ := fun h => ha (Finset.mem_powerset.mp hq₁ h)
      have ha2 : a ∉ q₂ := fun h => ha (Finset.mem_powerset.mp hq₂ h)
      have hau : a ∉ q₁ ∪ q₂ := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
      have hun : q₁ ∪ insert a q₂ = insert a (q₁ ∪ q₂) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      dsimp only [F]
      rw [hun, Finset.card_insert_of_notMem ha2, Finset.card_insert_of_notMem hau,
        Finset.prod_insert hau, pow_succ, pow_succ]
      ring
    have hyn : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        F (insert a q₁) q₂ = (4 : ℝ) / (5 * (a : ℝ)) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      have ha1 : a ∉ q₁ := fun h => ha (Finset.mem_powerset.mp hq₁ h)
      have ha2 : a ∉ q₂ := fun h => ha (Finset.mem_powerset.mp hq₂ h)
      have hau : a ∉ q₁ ∪ q₂ := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
      have hun : insert a q₁ ∪ q₂ = insert a (q₁ ∪ q₂) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      dsimp only [F]
      rw [hun, Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem hau,
        Finset.prod_insert hau, pow_succ, pow_succ]
      ring
    have hyy : ∀ q₁ ∈ s.powerset, ∀ q₂ ∈ s.powerset,
        F (insert a q₁) (insert a q₂) = (16 : ℝ) / (5 * (a : ℝ)) * F q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      have ha1 : a ∉ q₁ := fun h => ha (Finset.mem_powerset.mp hq₁ h)
      have ha2 : a ∉ q₂ := fun h => ha (Finset.mem_powerset.mp hq₂ h)
      have hau : a ∉ q₁ ∪ q₂ := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2 <;> [exact ha1 h1; exact ha2 h2]
      have hun : insert a q₁ ∪ insert a q₂ = insert a (q₁ ∪ q₂) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      dsimp only [F]
      rw [hun, Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem ha2,
        Finset.card_insert_of_notMem hau, Finset.prod_insert hau, pow_succ, pow_succ, pow_succ]
      ring
    have hs2 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ (insert a q₂) =
        (4 : ℝ) / (5 * (a : ℝ)) * ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hny q₁ hq₁ q₂ hq₂
    have hs3 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F (insert a q₁) q₂ =
        (4 : ℝ) / (5 * (a : ℝ)) * ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hyn q₁ hq₁ q₂ hq₂
    have hs4 : ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F (insert a q₁) (insert a q₂) =
        (16 : ℝ) / (5 * (a : ℝ)) * ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q₂ hq₂ => hyy q₁ hq₁ q₂ hq₂
    change (∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂) +
        (∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ (insert a q₂)) +
      ((∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F (insert a q₁) q₂) +
        ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F (insert a q₁) (insert a q₂)) =
      (1 + (24 : ℝ) / (5 * (a : ℝ))) * ∑ q₁ ∈ s.powerset, ∑ q₂ ∈ s.powerset, F q₁ q₂
    rw [hs2, hs3, hs4]
    ring

private lemma card_powerset_filter_le {α : Type*} [DecidableEq α] (s : Finset α) (M : ℕ) :
    (s.powerset.filter (fun t => t.card ≤ M)).card ≤ (s.card + 1) ^ M := by
  induction M with
  | zero =>
    have hEq : s.powerset.filter (fun t => t.card ≤ 0) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset s, h⟩⟩
    rw [hEq, Finset.card_singleton, pow_zero]
  | succ M ih =>
    set F := s.powerset.filter (fun t => t.card ≤ M)
    have hsub : s.powerset.filter (fun t => t.card ≤ M + 1) ⊆
        F ∪ s.biUnion (fun a => F.image (insert a)) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset] at ht
      by_cases hle : t.card ≤ M
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.1, hle⟩)
      · have hpos : 0 < t.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ht.1 ha, ?_⟩)
        refine Finset.mem_image.mpr ⟨t.erase a, ?_, Finset.insert_erase ha⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨(Finset.erase_subset a t).trans ht.1, ?_⟩
        rw [Finset.card_erase_of_mem ha]; omega
    calc (s.powerset.filter (fun t => t.card ≤ M + 1)).card
        ≤ (F ∪ s.biUnion (fun a => F.image (insert a))).card := Finset.card_le_card hsub
      _ ≤ F.card + (s.biUnion (fun a => F.image (insert a))).card := Finset.card_union_le _ _
      _ ≤ F.card + ∑ a ∈ s, (F.image (insert a)).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ F.card + ∑ _a ∈ s, F.card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
      _ = (s.card + 1) * F.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (s.card + 1) * (s.card + 1) ^ M := Nat.mul_le_mul_left _ ih
      _ = (s.card + 1) ^ (M + 1) := by rw [pow_succ']

/-! ## Bin uniqueness and Bonferroni per-bin bound -/

private def inBin (E : EnvData) (j d : ℕ) (q : Finset ℕ) : Prop :=
  (j : ℝ) * E.η ≤ Real.log ((d * padProd q : ℕ) : ℝ) ∧
    Real.log ((d * padProd q : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * E.η

private lemma inBin_unique (E : EnvData) {j₁ j₂ d : ℕ} {q : Finset ℕ}
    (h1 : inBin E j₁ d q) (h2 : inBin E j₂ d q) : j₁ = j₂ := by
  by_contra hne
  have hη : 0 < E.η := Real.exp_pos _
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have : ((j₁ + 1 : ℕ) : ℝ) * E.η ≤ (j₂ : ℝ) * E.η := mul_le_mul_of_nonneg_right hle hη.le
    linarith [h1.2, h2.1]
  · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    have : ((j₂ + 1 : ℕ) : ℝ) * E.η ≤ (j₁ : ℝ) * E.η := mul_le_mul_of_nonneg_right hle hη.le
    linarith [h2.2, h1.1]

private lemma inBin_pair_abs_log_lt_one (E : EnvData) {j d : ℕ} {q₁ q₂ : Finset ℕ}
    (hd : 0 < d) (hq₁ : q₁ ⊆ E.Q) (hq₂ : q₂ ⊆ E.Q)
    (h1 : inBin E j d q₁) (h2 : inBin E j d q₂) :
    |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq1_pos : (0 : ℝ) < (padProd q₁ : ℝ) := by exact_mod_cast E.padProd_pos hq₁
  have hq2_pos : (0 : ℝ) < (padProd q₂ : ℝ) := by exact_mod_cast E.padProd_pos hq₂
  have hdiff : Real.log ((d * padProd q₁ : ℕ) : ℝ) - Real.log ((d * padProd q₂ : ℕ) : ℝ) =
      Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hd_pos.ne' hq1_pos.ne',
      Real.log_mul hd_pos.ne' hq2_pos.ne']
    ring
  have hη_le : E.η ≤ 1 := by
    unfold EnvData.η
    exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) E.J])
  have hcast : ((j + 1 : ℕ) : ℝ) * E.η = (j : ℝ) * E.η + E.η := by push_cast; ring
  rw [← hdiff, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma deg_Q_split (E : EnvData) {qU : Finset ℕ} (hqU : qU ⊆ E.Q) (n : ℤ)
    (hdvd : ∀ p ∈ qU, (p : ℤ) ∣ n) :
    deg E.Q n = qU.card + deg (E.Q \ qU) n := by
  unfold deg
  have hdisj : Disjoint qU ((E.Q \ qU).filter (fun p : ℕ => (p : ℤ) ∣ n)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).1).2 hp1
  have hEq : E.Q.filter (fun p : ℕ => (p : ℤ) ∣ n) =
      qU ∪ (E.Q \ qU).filter (fun p : ℕ => (p : ℤ) ∣ n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hpQ, hpn⟩
      by_cases hpU : p ∈ qU
      · exact Or.inl hpU
      · exact Or.inr ⟨⟨hpQ, hpU⟩, hpn⟩
    · rintro (hpU | ⟨⟨hpQ, _⟩, hpn⟩)
      · exact ⟨hqU hpU, hdvd p hpU⟩
      · exact ⟨hpQ, hpn⟩
  rw [hEq, Finset.card_union_of_disjoint hdisj]

private lemma inv_five_pow_deg_le_bonferroni (E : EnvData) (qU : Finset ℕ) (n : ℤ) (r : ℕ) :
    ((5 : ℝ) ^ deg (E.Q \ qU) n)⁻¹ ≤
      ∑ R ∈ (E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r),
        if ∀ p ∈ R, (p : ℤ) ∣ n then (-(4 / 5 : ℝ)) ^ R.card else 0 := by
  set F := (E.Q \ qU).filter (fun p : ℕ => (p : ℤ) ∣ n)
  have h1 : ((5 : ℝ) ^ deg (E.Q \ qU) n)⁻¹ = (1 - 4 / 5 : ℝ) ^ F.card := by
    unfold deg
    have : (1 - 4 / 5 : ℝ) = (5 : ℝ)⁻¹ := by norm_num
    rw [this, inv_pow]
  rw [h1]
  have hbon := EnvData.pow_one_sub_le_alt_sum (x := 4 / 5) (by norm_num) (by norm_num) F.card r
  refine hbon.trans_eq ?_
  rw [← sum_powerset_filter_card_le F (2 * r) (fun k => (-(4 / 5 : ℝ)) ^ k)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext R
  simp only [F, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hRF, hle⟩
    refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hRF hp)).1, hle⟩,
      fun p hp => (Finset.mem_filter.mp (hRF hp)).2⟩
  · rintro ⟨⟨hRQ, hle⟩, hdvd⟩
    exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hRQ hp, hdvd p hp⟩, hle⟩

private lemma per_bin_markov_expand (E : EnvData) (j : ℕ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ E.binPairs j,
      (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
          E.K / E.L < E.dens j e.1 (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    (E.L / E.K) *
      ∑ d ∈ E.D,
        ∑ q₁ ∈ E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 100 * Real.log E.L),
        ∑ q₂ ∈ E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 400 * Real.log E.L),
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            ∑ n ∈ Finset.Icc 1 N,
              if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
                (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                  ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
              else 0
          else 0 := by
  have hLpos : 0 < E.L := lt_of_lt_of_le zero_lt_one E.hL1
  have hKpos : 0 < E.K := Real.exp_pos _
  have hLK_nn : 0 ≤ E.L / E.K := by positivity
  set Q1 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 100 * Real.log E.L)
  set Q2 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 400 * Real.log E.L)
  have hmarkov : ∀ n ∈ Finset.Icc 1 N,
      ∑ e ∈ E.binPairs j,
        (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            E.K / E.L < E.dens j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (E.L / E.K) * ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
        if inBin E j d q₁ ∧ inBin E j d q₂ then
          if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
            (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
          else 0
        else 0 := by
    intro n _
    have hstep1 : ∑ e ∈ E.binPairs j,
        (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            E.K / E.L < E.dens j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0) ≤
        (E.L / E.K) * ∑ e ∈ E.binPairs j,
          (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L
            then uW e.2 * env e.1 (n : ℤ) * E.dens j e.1 (n : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have huw := EnvData.uW_nonneg e.2
      have henv := EnvData.env_nonneg e.1 (n : ℤ)
      have hdens_nn : 0 ≤ E.dens j e.1 (n : ℤ) := by
        unfold EnvData.dens
        refine Finset.sum_nonneg fun _ _ => ?_
        dsimp only
        split_ifs <;> positivity
      split_ifs with h1 h2
      · have hgt : E.K / E.L < E.dens j e.1 (n : ℤ) := h1.2.2
        have h1le : 1 ≤ (E.L / E.K) * E.dens j e.1 (n : ℤ) := by
          have := mul_lt_mul_of_pos_left hgt (div_pos hLpos hKpos)
          have hcan : E.L / E.K * (E.K / E.L) = 1 := by field_simp [hLpos.ne', hKpos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1le (mul_nonneg huw henv)
        nlinarith
      · exact absurd ⟨h1.1, h1.2.1⟩ h2
      · exact mul_nonneg hLK_nn (mul_nonneg (mul_nonneg huw henv) hdens_nn)
      · exact mul_nonneg hLK_nn le_rfl
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ hLK_nn)
    have hbij : E.binPairs j =
        ((E.D ×ˢ Q1).filter (fun x => inBin E j x.1 x.2)).image (fun x => (x.1, padProd x.2)) := by
      ext ⟨d, q⟩
      rw [EnvData.binPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hd, q₁, hq₁, rfl⟩, hcard, hlo, hhi⟩
        have hq₁s := Finset.mem_powerset.mp hq₁
        rw [E.padProd_primeFactors hq₁s] at hcard
        refine ⟨(d, q₁), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hd, Finset.mem_filter.mpr ⟨hq₁, hcard⟩⟩, hlo, hhi⟩
      · rintro ⟨⟨d', q₁⟩, hmem, hEq⟩
        cases hEq
        rw [Finset.mem_filter, Finset.mem_product] at hmem
        obtain ⟨⟨hd', hq1m⟩, hlo, hhi⟩ := hmem
        obtain ⟨hq₁, hcard⟩ := Finset.mem_filter.mp hq1m
        have hq₁s := Finset.mem_powerset.mp hq₁
        refine ⟨⟨hd', q₁, hq₁, rfl⟩, ?_, hlo, hhi⟩
        rwa [E.padProd_primeFactors hq₁s]
    have hinj : Set.InjOn (fun x : ℕ × Finset ℕ => (x.1, padProd x.2))
        (((E.D ×ˢ Q1).filter (fun x => inBin E j x.1 x.2)) : Set (ℕ × Finset ℕ)) := by
      rintro ⟨d₁, q₁⟩ h1 ⟨d₂, q₂⟩ h2 hEq
      have hq1 : q₁ ∈ E.Q.powerset := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1
      have hq2 : q₂ ∈ E.Q.powerset := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext hEq.1 (E.padProd_injOn hq1 hq2 hEq.2)
    rw [hbij, Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun q₁ hq₁ => ?_
    have hq₁s : q₁ ⊆ E.Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hq₁).1
    by_cases hb1 : inBin E j d q₁
    · rw [ite_eq_left hb1]
      by_cases hcond : padProd q₁ ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L
      · rw [ite_eq_left hcond]
        have huw_eq : uW (padProd q₁) = (4 : ℝ) ^ q₁.card := by
          unfold uW; rw [E.padProd_primeFactors hq₁s]
        have hdens_eq : E.dens j d (n : ℤ) =
            ∑ q₂ ∈ Q2, if (∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧ inBin E j d q₂ then
              (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ deg E.Q (n : ℤ) else 0 := by
          unfold EnvData.dens
          rw [Finset.sum_coe_sort E.Q.powerset (fun q =>
            let x := Real.log ((padProd q * d : ℕ) : ℝ)
            if (∀ p ∈ q, (p : ℤ) ∣ (n : ℤ)) ∧ (j : ℝ) * E.η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * E.η
            then (4 : ℝ) ^ q.card / (5 : ℝ) ^ deg E.Q (n : ℤ) else 0)]
          have hrew : ∑ q₂ ∈ E.Q.powerset,
              (let x := Real.log ((padProd q₂ * d : ℕ) : ℝ)
              if (∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧ (j : ℝ) * E.η ≤ x ∧ x < ((j + 1 : ℕ) : ℝ) * E.η
              then (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ deg E.Q (n : ℤ) else 0) =
              ∑ q₂ ∈ E.Q.powerset, if (∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧ inBin E j d q₂ then
                (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ deg E.Q (n : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            dsimp only
            by_cases h : (∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧ inBin E j d q₂
            · have h' : (∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧
                  (j : ℝ) * E.η ≤ Real.log ((padProd q₂ * d : ℕ) : ℝ) ∧
                  Real.log ((padProd q₂ * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * E.η := by
                rw [mul_comm (padProd q₂) d]; exact h
              rw [ite_eq_left h', ite_eq_left h]
            · have h' : ¬((∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) ∧
                  (j : ℝ) * E.η ≤ Real.log ((padProd q₂ * d : ℕ) : ℝ) ∧
                  Real.log ((padProd q₂ * d : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) * E.η) := by
                rw [mul_comm (padProd q₂) d]; exact h
              rw [ite_eq_right h', ite_eq_right h]
          rw [hrew]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q₂ hq₂ hnot => ?_
          have hq₂s := Finset.mem_powerset.mp hq₂
          have hnot_card : ¬((q₂.card : ℝ) ≤ 400 * Real.log E.L) := fun hc =>
            hnot (Finset.mem_filter.mpr ⟨hq₂, hc⟩)
          have hnot_dvd : ¬(∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)) := by
            intro hdvd
            have hle : q₂.card ≤ deg E.Q (n : ℤ) := by
              unfold deg
              exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨hq₂s hp, hdvd p hp⟩
            have hleR : (q₂.card : ℝ) ≤ (deg E.Q (n : ℤ) : ℝ) := by exact_mod_cast hle
            exact hnot_card (hleR.trans hcond.2)
          exact ite_eq_right fun h => hnot_dvd h.1
        rw [huw_eq, hdens_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun q₂ hq₂ => ?_
        have hq₂s : q₂ ⊆ E.Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hq₂).1
        have hq1_dvd : ∀ p ∈ q₁, (p : ℤ) ∣ (n : ℤ) :=
          (E.padProd_dvd_iff hq₁s (n : ℤ)).mp (Int.ofNat_dvd.mpr hcond.1)
        by_cases hb2 : inBin E j d q₂
        · by_cases hdvd2 : ∀ p ∈ q₂, (p : ℤ) ∣ (n : ℤ)
          · have hdvdU : ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) := fun p hp => by
              rcases Finset.mem_union.mp hp with h1 | h2
              · exact hq1_dvd p h1
              · exact hdvd2 p h2
            rw [ite_eq_left ⟨hdvd2, hb2⟩, ite_eq_left ⟨hb1, hb2⟩, ite_eq_left hdvdU]
            have hdeg := deg_Q_split E (Finset.union_subset hq₁s hq₂s) (n : ℤ) hdvdU
            rw [hdeg, pow_add]
            have hsimp : (4 : ℝ) ^ q₁.card * env d (n : ℤ) *
                ((4 : ℝ) ^ q₂.card / ((5 : ℝ) ^ (q₁ ∪ q₂).card * (5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))) =
                (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                  ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ) := by
              field_simp
            exact le_of_eq hsimp
          · rw [ite_eq_right (fun h => hdvd2 h.1), mul_zero]
            split_ifs
            · exact mul_nonneg (by positivity) (EnvData.env_nonneg _ _)
            · exact le_rfl
            · exact le_rfl
        · rw [ite_eq_right (fun h => hb2 h.2), ite_eq_right (fun h => hb2 h.2), mul_zero]
      · rw [ite_eq_right hcond]
        refine Finset.sum_nonneg fun q₂ _ => ?_
        split_ifs
        · exact mul_nonneg (by positivity) (EnvData.env_nonneg _ _)
        · exact le_rfl
        · exact le_rfl
    · rw [ite_eq_right hb1]
      refine Finset.sum_nonneg fun q₂ _ => ?_
      rw [ite_eq_right (fun h => hb1 h.1)]
  calc ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ E.binPairs j,
        (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
            E.K / E.L < E.dens j e.1 (n : ℤ)
          then uW e.2 * env e.1 (n : ℤ) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 N, (E.L / E.K) * ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
            else 0
          else 0 := Finset.sum_le_sum hmarkov
    _ = (E.L / E.K) * ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
            else 0
          else 0 := (Finset.mul_sum _ _ _).symm
    _ = (E.L / E.K) * ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            ∑ n ∈ Finset.Icc 1 N,
              if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
                (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                  ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
              else 0
          else 0 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        by_cases hb : inBin E j d q₁ ∧ inBin E j d q₂
        · simp only [ite_eq_left hb]
        · simp only [ite_eq_right hb, Finset.sum_const_zero]

private lemma single_tuple_n_sum_bound (E : EnvData) {d : ℕ} (hd : d ∈ E.D)
    {q₁ q₂ : Finset ℕ} (hq₁ : q₁ ⊆ E.Q) (hq₂ : q₂ ⊆ E.Q) (N r : ℕ) :
    let qU := q₁ ∪ q₂
    let Rset := (E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r)
    (∑ n ∈ Finset.Icc 1 N,
      if ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ) then
        (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ qU.card *
          ((5 : ℝ) ^ deg (E.Q \ qU) (n : ℤ))⁻¹ * env d (n : ℤ)
      else 0) ≤
    (N : ℝ) * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ *
      ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ qU.card *
        (∏ p ∈ qU, (p : ℝ)⁻¹) *
        (∑ R ∈ Rset, (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)))) +
    (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ qU.card *
      (2 : ℝ) ^ E.J * (Rset.card : ℝ) := by
  intro qU Rset
  have hqU : qU ⊆ E.Q := Finset.union_subset hq₁ hq₂
  have hd_info := E.D_mem_primeFactors hd
  have hd_pf_card : d.primeFactors.card = E.J := hd_info.1
  have hd_pf_P : d.primeFactors ⊆ E.P := hd_info.2.1
  set Wq : ℝ := (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ qU.card
  have hWq_nn : 0 ≤ Wq := by positivity
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      (if ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ) then
        Wq * ((5 : ℝ) ^ deg (E.Q \ qU) (n : ℤ))⁻¹ * env d (n : ℤ) else 0) ≤
      Wq * ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
        ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
          (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) := by
    intro n _
    by_cases hU : ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ)
    · rw [ite_eq_left hU]
      have hbon := inv_five_pow_deg_le_bonferroni E qU (n : ℤ) r
      have h1 : Wq * ((5 : ℝ) ^ deg (E.Q \ qU) (n : ℤ))⁻¹ * env d (n : ℤ) ≤
          Wq * (∑ R ∈ Rset, if ∀ p ∈ R, (p : ℤ) ∣ (n : ℤ) then (-(4 / 5 : ℝ)) ^ R.card else 0) *
            env d (n : ℤ) := by
        have henv := EnvData.env_nonneg d (n : ℤ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbon hWq_nn) henv
      refine h1.trans_eq ?_
      rw [EnvData.env_eq_sum_powerset, mul_assoc]
      congr 1
      rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
      have h1_mul :
          (if ∀ p ∈ s, (p : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) *
            (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            (∑ R ∈ Rset, if ∀ p ∈ R, (p : ℤ) ∣ (n : ℤ) then (-(4 / 5 : ℝ)) ^ R.card else 0) =
          (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            ∑ R ∈ Rset, (if ∀ p ∈ s, (p : ℤ) ∣ (n : ℤ) then (1 : ℝ) else 0) *
              (if ∀ p ∈ R, (p : ℤ) ∣ (n : ℤ) then (-(4 / 5 : ℝ)) ^ R.card else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by ring
      rw [h1_mul]
      congr 1
      refine Finset.sum_congr rfl fun R hR => ?_
      have hRQ : R ⊆ E.Q \ qU := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
      have hpr_all : ∀ p ∈ s ∪ (qU ∪ R), Nat.Prime p := by
        intro p hp
        rcases Finset.mem_union.mp hp with hps | hpUR
        · exact Nat.prime_of_mem_primeFactors (hs_sub hps)
        · rcases Finset.mem_union.mp hpUR with hpU | hpR
          · exact (E.Q_prime (hqU hpU)).1
          · exact (E.Q_prime (Finset.mem_sdiff.mp (hRQ hpR)).1).1
      have hiff : padProd (s ∪ (qU ∪ R)) ∣ n ↔
          (∀ p ∈ s, (p : ℤ) ∣ (n : ℤ)) ∧ (∀ p ∈ R, (p : ℤ) ∣ (n : ℤ)) := by
        rw [padProd_primes_dvd_iff hpr_all]
        constructor
        · intro hall
          refine ⟨fun p hp => Int.ofNat_dvd.mpr (hall p (Finset.mem_union_left _ hp)),
            fun p hp => Int.ofNat_dvd.mpr (hall p (Finset.mem_union_right _ (Finset.mem_union_right _ hp)))⟩
        · rintro ⟨hds, hdR⟩ p hp
          rcases Finset.mem_union.mp hp with hps | hpUR
          · exact Int.ofNat_dvd.mp (hds p hps)
          · rcases Finset.mem_union.mp hpUR with hpU | hpR
            · exact Int.ofNat_dvd.mp (hU p hpU)
            · exact Int.ofNat_dvd.mp (hdR p hpR)
      by_cases hds : ∀ p ∈ s, (p : ℤ) ∣ (n : ℤ)
      · by_cases hdR : ∀ p ∈ R, (p : ℤ) ∣ (n : ℤ)
        · rw [ite_eq_left hds, ite_eq_left hdR, ite_eq_left (hiff.mpr ⟨hds, hdR⟩)]; ring
        · rw [ite_eq_left hds, ite_eq_right hdR, ite_eq_right (fun h => hdR (hiff.mp h).2)]; ring
      · rw [ite_eq_right hds, ite_eq_right (fun h => hds (hiff.mp h).1)]; ring
    · rw [ite_eq_right hU]
      have hnn : 0 ≤ ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
          ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
            (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) := by
        refine Finset.sum_nonneg fun s hs => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) ?_
        by_cases hds : ∀ p ∈ s, (p : ℤ) ∣ (n : ℤ)
        · have hbon0 : 0 ≤ ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
              (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) := by
            by_cases hU' : ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ)
            · exact absurd hU' hU
            · have hzero : ∀ R ∈ Rset, ¬(padProd (s ∪ (qU ∪ R)) ∣ n) := by
                intro R hR hdvd
                have hRQ : R ⊆ E.Q \ qU := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
                have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
                have hpr_all : ∀ p ∈ s ∪ (qU ∪ R), Nat.Prime p := by
                  intro p hp
                  rcases Finset.mem_union.mp hp with hps | hpUR
                  · exact Nat.prime_of_mem_primeFactors (hs_sub hps)
                  · rcases Finset.mem_union.mp hpUR with hpU | hpR
                    · exact (E.Q_prime (hqU hpU)).1
                    · exact (E.Q_prime (Finset.mem_sdiff.mp (hRQ hpR)).1).1
                have hall := (padProd_primes_dvd_iff hpr_all n).mp hdvd
                exact hU' fun p hp => Int.ofNat_dvd.mpr
                  (hall p (Finset.mem_union_right _ (Finset.mem_union_left _ hp)))
              have hsum0 : ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
                  (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun R hR => by rw [ite_eq_right (hzero R hR), mul_zero]
              rw [hsum0]
          exact hbon0
        · have hzero : ∀ R ∈ Rset, ¬(padProd (s ∪ (qU ∪ R)) ∣ n) := by
            intro R hR hdvd
            have hRQ : R ⊆ E.Q \ qU := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
            have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
            have hpr_all : ∀ p ∈ s ∪ (qU ∪ R), Nat.Prime p := by
              intro p hp
              rcases Finset.mem_union.mp hp with hps | hpUR
              · exact Nat.prime_of_mem_primeFactors (hs_sub hps)
              · rcases Finset.mem_union.mp hpUR with hpU | hpR
                · exact (E.Q_prime (hqU hpU)).1
                · exact (E.Q_prime (Finset.mem_sdiff.mp (hRQ hpR)).1).1
            have hall := (padProd_primes_dvd_iff hpr_all n).mp hdvd
            exact hds fun p hp => Int.ofNat_dvd.mpr (hall p (Finset.mem_union_left _ hp))
          have hsum0 : ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
              (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun R hR => by rw [ite_eq_right (hzero R hR), mul_zero]
          rw [hsum0]
      exact mul_nonneg hWq_nn hnn
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 N,
        if ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ) then
          Wq * ((5 : ℝ) ^ deg (E.Q \ qU) (n : ℤ))⁻¹ * env d (n : ℤ)
        else 0) ≤
      Wq * ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
        ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
          (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N,
          (if ∀ p ∈ qU, (p : ℤ) ∣ (n : ℤ) then
            Wq * ((5 : ℝ) ^ deg (E.Q \ qU) (n : ℤ))⁻¹ * env d (n : ℤ) else 0)
        ≤ ∑ n ∈ Finset.Icc 1 N,
            Wq * ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
              ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
                (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = Wq * ∑ n ∈ Finset.Icc 1 N,
            ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
              ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
                (if padProd (s ∪ (qU ∪ R)) ∣ n then (1 : ℝ) else 0) := (Finset.mul_sum _ _ _).symm
      _ = Wq * ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
              (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine hsum_le.trans ?_
  have hinner_s : ∀ s ∈ d.primeFactors.powerset,
      (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
        ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
          (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ) ≤
      (N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
        (∑ R ∈ Rset, (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) +
      (Rset.card : ℝ) := by
    intro s hs
    have hs_sub : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
    have hprod_s_nn : 0 ≤ ∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹ :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hprod_s_le1 : ∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹ ≤ 1 := by
      have h1 : ∀ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹ ≤ 1 := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
        exact inv_le_one_of_one_le₀ hp1
      simpa using EnvData.prod_le_prod_nn (d.primeFactors \ s) (fun p => (p : ℝ)⁻¹) (fun _ => 1)
        (fun _ _ => by positivity) h1
    have hR_le : ∀ R ∈ Rset,
        (-(4 / 5 : ℝ)) ^ R.card *
          (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ) ≤
        (-(4 / 5 : ℝ)) ^ R.card * ((N : ℝ) / (padProd (s ∪ (qU ∪ R)) : ℝ)) + 1 := by
      intro R hR
      have hRQ : R ⊆ E.Q \ qU := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
      have hpr_all : ∀ p ∈ s ∪ (qU ∪ R), Nat.Prime p := by
        intro p hp
        rcases Finset.mem_union.mp hp with hps | hpUR
        · exact Nat.prime_of_mem_primeFactors (hs_sub hps)
        · rcases Finset.mem_union.mp hpUR with hpU | hpR
          · exact (E.Q_prime (hqU hpU)).1
          · exact (E.Q_prime (Finset.mem_sdiff.mp (hRQ hpR)).1).1
      have h1 := signed_mul_card_Icc_dvd_le ((-(4 / 5 : ℝ)) ^ R.card) N
        (padProd (s ∪ (qU ∪ R))) (padProd_primes_pos hpr_all)
      have habs_le : |(-(4 / 5 : ℝ)) ^ R.card| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hR_main_eq : ∀ R ∈ Rset,
        (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
          ((-(4 / 5 : ℝ)) ^ R.card * ((N : ℝ) / (padProd (s ∪ (qU ∪ R)) : ℝ))) =
        (N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
          ((-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) := by
      intro R hR
      have hRQ : R ⊆ E.Q \ qU := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
      have hd_UR : Disjoint qU R := Finset.disjoint_sdiff.mono_right hRQ
      have hd_sUR : Disjoint s (qU ∪ R) := by
        refine (E.disjoint_Q_P.symm.mono (hs_sub.trans hd_pf_P) ?_)
        exact Finset.union_subset hqU (hRQ.trans Finset.sdiff_subset)
      have hpp : (padProd (s ∪ (qU ∪ R)) : ℝ) =
          (∏ p ∈ s, (p : ℝ)) * (∏ p ∈ qU, (p : ℝ)) * (∏ p ∈ R, (p : ℝ)) := by
        unfold padProd
        rw [Finset.prod_union hd_sUR, Finset.prod_union hd_UR, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_prod, Nat.cast_prod, Nat.cast_prod]
        ring
      have hd_prod : (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) * (∏ p ∈ s, (p : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
        rw [Finset.prod_sdiff hs_sub, Finset.prod_inv_distrib, ← Nat.cast_prod]
        have heq := padProd_D_primeFactors_eq E hd
        unfold padProd at heq
        rw [heq]
      have hR_prod : (-(4 / 5 : ℝ)) ^ R.card * (∏ p ∈ R, (p : ℝ)⁻¹) =
          (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)) := by
        have h1 : ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)) = (4 / 5 : ℝ) ^ R.card * ∏ p ∈ R, (p : ℝ)⁻¹ := by
          have hrew : ∀ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)) = (4 / 5 : ℝ) * (p : ℝ)⁻¹ := fun p _ => by ring
          rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const]
        rw [h1, ← mul_assoc, ← mul_pow]
        congr 2; ring
      rw [hpp, div_eq_mul_inv (N : ℝ), mul_inv, mul_inv, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
      calc (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            ((-(4 / 5 : ℝ)) ^ R.card *
              ((N : ℝ) * (((∏ p ∈ s, (p : ℝ)⁻¹) * (∏ p ∈ qU, (p : ℝ)⁻¹)) * (∏ p ∈ R, (p : ℝ)⁻¹))))
          = (N : ℝ) * ((∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) * (∏ p ∈ s, (p : ℝ)⁻¹)) *
              (∏ p ∈ qU, (p : ℝ)⁻¹) * ((-(4 / 5 : ℝ)) ^ R.card * (∏ p ∈ R, (p : ℝ)⁻¹)) := by ring
        _ = (N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
              ((-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) := by rw [hd_prod, hR_prod]
    calc (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
          ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
            (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ)
        ≤ (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            ∑ R ∈ Rset, ((-(4 / 5 : ℝ)) ^ R.card * ((N : ℝ) / (padProd (s ∪ (qU ∪ R)) : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hR_le) hprod_s_nn
      _ = (∑ R ∈ Rset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
            ((-(4 / 5 : ℝ)) ^ R.card * ((N : ℝ) / (padProd (s ∪ (qU ∪ R)) : ℝ)))) +
          (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) * (Rset.card : ℝ) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
            (∑ R ∈ Rset, (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) +
          (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) * (Rset.card : ℝ) := by
          rw [Finset.sum_congr rfl hR_main_eq, ← Finset.mul_sum]
      _ ≤ (N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
            (∑ R ∈ Rset, (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) +
          (Rset.card : ℝ) := by
          have hmul : (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) * (Rset.card : ℝ) ≤ 1 * (Rset.card : ℝ) :=
            mul_le_mul_of_nonneg_right hprod_s_le1 (Nat.cast_nonneg _)
          linarith
  have hsum_s :
      Wq * ∑ s ∈ d.primeFactors.powerset, (∏ p ∈ d.primeFactors \ s, (p : ℝ)⁻¹) *
        ∑ R ∈ Rset, (-(4 / 5 : ℝ)) ^ R.card *
          (((Finset.Icc 1 N).filter (fun n => padProd (s ∪ (qU ∪ R)) ∣ n)).card : ℝ) ≤
      Wq * ∑ _s ∈ d.primeFactors.powerset,
        ((N : ℝ) * (d : ℝ)⁻¹ * (∏ p ∈ qU, (p : ℝ)⁻¹) *
          (∑ R ∈ Rset, (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) +
        (Rset.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_s) hWq_nn
  refine hsum_s.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, hd_pf_card, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-! ## Tail and CRT error bounds -/

private lemma tail_bound_aux (E : EnvData) (hL : 100 ≤ E.L)
    (hsumQ : ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ 2 * Real.log E.L) :
    let r := ⌈60 * Real.log E.L⌉₊
    ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
      (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
        (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) ≤
    E.S * E.L ^ (-358 : ℝ) := by
  intro r
  have hLpos : 0 < E.L := by linarith
  have hlogL_ge : 4 ≤ Real.log E.L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have he1 : Real.exp (1 : ℝ) < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : Real.exp (4 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      have : (4 : ℝ) = 1 + 1 + 1 + 1 := by norm_num
      rw [this, Real.exp_add, Real.exp_add, Real.exp_add]
    rw [h4]
    have h2 : Real.exp (1 : ℝ) * Real.exp 1 ≤ 2.72 * 2.72 := by nlinarith [Real.exp_pos (1 : ℝ)]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hr_ge : 120 * Real.log E.L ≤ ((2 * r : ℕ) : ℝ) := by
    have h1 : 60 * Real.log E.L ≤ (r : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have hr_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by linarith
  have htail_unif : ∑ R ∈ E.Q.powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)) ≤
      E.L ^ (-360 : ℝ) := by
    have h1 := EnvData.sum_powersetCard_prod_le E.Q (fun p => (4 : ℝ) / (5 * (p : ℝ)))
      (fun _ _ => by positivity) (2 * r)
    have hsum45 : ∑ p ∈ E.Q, (4 : ℝ) / (5 * (p : ℝ)) ≤ (8 / 5 : ℝ) * Real.log E.L := by
      have hrew : ∑ p ∈ E.Q, (4 : ℝ) / (5 * (p : ℝ)) = (4 / 5 : ℝ) * ∑ p ∈ E.Q, (p : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew]; linarith
    have hfac := EnvData.pow_div_exp_le_factorial (2 * r)
    have hfac_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * r)
    have hpow_div_pos : (0 : ℝ) < (((2 * r : ℕ) : ℝ) ^ (2 * r)) / Real.exp ((2 * r : ℕ) : ℝ) :=
      div_pos (pow_pos hr_pos _) (Real.exp_pos _)
    have he1 : Real.exp (1 : ℝ) < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp3_le : Real.exp (3 : ℝ) ≤ 25 := by
      have h3 : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        have : (3 : ℝ) = 1 + 1 + 1 := by norm_num
        rw [this, Real.exp_add, Real.exp_add]
      rw [h3]
      have h2 : Real.exp (1 : ℝ) * Real.exp 1 ≤ 2.72 * 2.72 := by nlinarith [Real.exp_pos (1 : ℝ)]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hbase : (8 / 5 : ℝ) * Real.log E.L * Real.exp 1 / ((2 * r : ℕ) : ℝ) ≤ Real.exp (-3) := by
      rw [Real.exp_neg, div_le_iff₀ hr_pos]
      have hinv : (1 / 25 : ℝ) ≤ (Real.exp 3)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos _) hexp3_le
      have hnum : (8 / 5 : ℝ) * Real.log E.L * Real.exp 1 ≤ (1 / 25 : ℝ) * (120 * Real.log E.L) := by
        nlinarith
      have hden : (1 / 25 : ℝ) * (120 * Real.log E.L) ≤ (Real.exp 3)⁻¹ * ((2 * r : ℕ) : ℝ) :=
        mul_le_mul hinv hr_ge (by positivity) (by positivity)
      linarith
    calc ∑ R ∈ E.Q.powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))
        ≤ (∑ p ∈ E.Q, (4 : ℝ) / (5 * (p : ℝ))) ^ (2 * r) / ((2 * r).factorial : ℝ) := h1
      _ ≤ ((8 / 5 : ℝ) * Real.log E.L) ^ (2 * r) / ((2 * r).factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum45 _) hfac_pos.le
      _ ≤ ((8 / 5 : ℝ) * Real.log E.L) ^ (2 * r) /
            ((((2 * r : ℕ) : ℝ) ^ (2 * r)) / Real.exp ((2 * r : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpow_div_pos hfac
      _ = ((8 / 5 : ℝ) * Real.log E.L * Real.exp 1 / ((2 * r : ℕ) : ℝ)) ^ (2 * r) := by
          have hexp_pow : Real.exp ((2 * r : ℕ) : ℝ) = (Real.exp 1) ^ (2 * r) := by
            rw [← Real.exp_nat_mul, mul_one]
          rw [div_div_eq_mul_div, hexp_pow, ← mul_pow, ← div_pow]
      _ ≤ (Real.exp (-3)) ^ (2 * r) :=
          pow_le_pow_left₀ (by positivity) hbase (2 * r)
      _ = Real.exp (-3 * ((2 * r : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (Real.log E.L * (-360 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = E.L ^ (-360 : ℝ) := (Real.rpow_def_of_pos hLpos (-360)).symm
  have hpair_prod :
      ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
        (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
          (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) ≤
      E.S * E.L ^ (2 : ℝ) := by
    rw [sum_pair_unweighted E.Q (fun p hp => (E.Q_prime hp).1.pos)]
    have hfac : ∀ p ∈ E.Q,
        1 + (24 : ℝ) / (5 * (p : ℝ)) ≤ (1 + 4 / (p : ℝ)) * Real.exp ((4 : ℝ) / (5 * (p : ℝ))) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (E.Q_prime hp).1.pos
      have h1 : 1 + (24 : ℝ) / (5 * (p : ℝ)) ≤ (1 + 4 / (p : ℝ)) * (1 + (4 : ℝ) / (5 * (p : ℝ))) := by
        have : (1 + 4 / (p : ℝ)) * (1 + (4 : ℝ) / (5 * (p : ℝ))) - (1 + (24 : ℝ) / (5 * (p : ℝ))) =
            16 / (5 * (p : ℝ) ^ 2) := by field_simp [hp_pos.ne']; ring
        have hnn : 0 ≤ 16 / (5 * (p : ℝ) ^ 2) := by positivity
        linarith
      have h2 : 1 + (4 : ℝ) / (5 * (p : ℝ)) ≤ Real.exp ((4 : ℝ) / (5 * (p : ℝ))) := by
        linarith [Real.add_one_le_exp ((4 : ℝ) / (5 * (p : ℝ)))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc ∏ p ∈ E.Q, (1 + (24 : ℝ) / (5 * (p : ℝ)))
        ≤ ∏ p ∈ E.Q, ((1 + 4 / (p : ℝ)) * Real.exp ((4 : ℝ) / (5 * (p : ℝ)))) :=
          EnvData.prod_le_prod_nn E.Q _ _ (fun _ _ => by positivity) hfac
      _ = E.S * Real.exp (∑ p ∈ E.Q, (4 : ℝ) / (5 * (p : ℝ))) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]; rfl
      _ ≤ E.S * Real.exp (Real.log E.L * 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.S_pos.le
          have hrew : ∑ p ∈ E.Q, (4 : ℝ) / (5 * (p : ℝ)) = (4 / 5 : ℝ) * ∑ p ∈ E.Q, (p : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew]; linarith
      _ = E.S * E.L ^ (2 : ℝ) := by rw [Real.rpow_def_of_pos hLpos]
  calc ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
        (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
          (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
          (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)))
      ≤ ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
          (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
            (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) * E.L ^ (-360 : ℝ) := by
        refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powersetCard_mono Finset.sdiff_subset) fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => by positivity).trans htail_unif
    _ = (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
          (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
            (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹)) * E.L ^ (-360 : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => (Finset.sum_mul _ _ _).symm
    _ ≤ (E.S * E.L ^ (2 : ℝ)) * E.L ^ (-360 : ℝ) :=
        mul_le_mul_of_nonneg_right hpair_prod (Real.rpow_nonneg hLpos.le _)
    _ = E.S * E.L ^ (-358 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hLpos]
        norm_num

private lemma crt_error_bound_aux (E : EnvData) (hL : 100 ≤ E.L) :
    let Q1 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 100 * Real.log E.L)
    let Q2 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 400 * Real.log E.L)
    let r := ⌈60 * Real.log E.L⌉₊
    (E.L / E.K) *
      ∑ j ∈ E.bins, (E.T j)⁻¹ *
        ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          (if inBin E j d q₁ ∧ inBin E j d q₂ then
            (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              (2 : ℝ) ^ E.J *
              (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
          else 0) ≤
    E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
  intro Q1 Q2 r
  have hLpos : 0 < E.L := by linarith
  have hlogL_pos : 0 < Real.log E.L := Real.log_pos (by linarith)
  have hlogL_ge1 : 1 ≤ Real.log E.L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hlogL_leL : Real.log E.L ≤ E.L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
  have hK_ge1 : 1 ≤ E.K := Real.one_le_exp (by positivity)
  have hT_inv : ∀ j : ℕ, (E.T j)⁻¹ ≤ Real.exp (-(E.L ^ (1000 : ℝ))) := by
    intro j
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    calc Real.exp (E.L ^ (1000 : ℝ))
        ≤ Real.exp (E.L ^ E.A) := Real.exp_le_exp.mpr
          (Real.rpow_le_rpow_of_exponent_le (by linarith) E.hA)
      _ ≤ E.X := E.hX
      _ ≤ E.T j := E.T_ge_X j
  have hQ_card_le : (E.Q.card : ℝ) + 1 ≤ Real.exp (2 * E.L) := by
    have hsub : E.Q ⊆ Finset.Icc 0 ⌊Real.exp E.L⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, (E.mem_Q_iff.mp hp).1⟩
    have hc : E.Q.card ≤ ⌊Real.exp E.L⌋₊ + 1 := (Finset.card_le_card hsub).trans (by simp)
    have hcR : (E.Q.card : ℝ) ≤ Real.exp E.L + 1 := by
      have : (E.Q.card : ℝ) ≤ (⌊Real.exp E.L⌋₊ : ℝ) + 1 := by exact_mod_cast hc
      linarith [Nat.floor_le (Real.exp_pos E.L).le]
    have hexpL_ge : 10 ≤ Real.exp E.L := by linarith [Real.add_one_le_exp E.L]
    have h2 : Real.exp (2 * E.L) = Real.exp E.L * Real.exp E.L := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]; nlinarith
  have hD_card_le : (E.D.card : ℝ) ≤ Real.exp (3 * E.L) := by
    have hsub : E.D ⊆ Finset.Icc 0 ⌊Real.exp (2 * E.L)⌋₊ := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (E.D_mem_primeFactors hd).2.2.2.1⟩
    have hc : E.D.card ≤ ⌊Real.exp (2 * E.L)⌋₊ + 1 := (Finset.card_le_card hsub).trans (by simp)
    have hcR : (E.D.card : ℝ) ≤ Real.exp (2 * E.L) + 1 := by
      have : (E.D.card : ℝ) ≤ (⌊Real.exp (2 * E.L)⌋₊ : ℝ) + 1 := by exact_mod_cast hc
      linarith [Nat.floor_le (Real.exp_pos (2 * E.L)).le]
    have hexpL_ge : 2 ≤ Real.exp E.L := by linarith [Real.add_one_le_exp E.L]
    have h3 : Real.exp (3 * E.L) = Real.exp (2 * E.L) * Real.exp E.L := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]; nlinarith [Real.exp_pos (2 * E.L)]
  have hQ1_card : (Q1.card : ℝ) ≤ Real.exp (200 * E.L * Real.log E.L) := by
    have hsub : Q1 ⊆ E.Q.powerset.filter (fun q => q.card ≤ ⌊100 * Real.log E.L⌋₊) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, Nat.le_floor hq.2⟩
    have hc : (Q1.card : ℝ) ≤ ((E.Q.card : ℝ) + 1) ^ ⌊100 * Real.log E.L⌋₊ := by
      have h1 := (Finset.card_le_card hsub).trans (card_powerset_filter_le E.Q ⌊100 * Real.log E.L⌋₊)
      exact_mod_cast h1
    calc (Q1.card : ℝ)
        ≤ (Real.exp (2 * E.L)) ^ ⌊100 * Real.log E.L⌋₊ :=
          hc.trans (pow_le_pow_left₀ (by positivity) hQ_card_le _)
      _ = Real.exp ((⌊100 * Real.log E.L⌋₊ : ℝ) * (2 * E.L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (200 * E.L * Real.log E.L) := by
          refine Real.exp_le_exp.mpr ?_
          have := Nat.floor_le (show 0 ≤ 100 * Real.log E.L by positivity)
          nlinarith
  have hQ2_card : (Q2.card : ℝ) ≤ Real.exp (800 * E.L * Real.log E.L) := by
    have hsub : Q2 ⊆ E.Q.powerset.filter (fun q => q.card ≤ ⌊400 * Real.log E.L⌋₊) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, Nat.le_floor hq.2⟩
    have hc : (Q2.card : ℝ) ≤ ((E.Q.card : ℝ) + 1) ^ ⌊400 * Real.log E.L⌋₊ := by
      have h1 := (Finset.card_le_card hsub).trans (card_powerset_filter_le E.Q ⌊400 * Real.log E.L⌋₊)
      exact_mod_cast h1
    calc (Q2.card : ℝ)
        ≤ (Real.exp (2 * E.L)) ^ ⌊400 * Real.log E.L⌋₊ :=
          hc.trans (pow_le_pow_left₀ (by positivity) hQ_card_le _)
      _ = Real.exp ((⌊400 * Real.log E.L⌋₊ : ℝ) * (2 * E.L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (800 * E.L * Real.log E.L) := by
          refine Real.exp_le_exp.mpr ?_
          have := Nat.floor_le (show 0 ≤ 400 * Real.log E.L by positivity)
          nlinarith
  have hR_card : ∀ qU : Finset ℕ,
      (((E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ) ≤
      Real.exp (260 * E.L * Real.log E.L) := by
    intro qU
    have hsub : (E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r) ⊆
        E.Q.powerset.filter (fun R => R.card ≤ 2 * r) := fun R hR => by
      rw [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
      exact ⟨hR.1.trans Finset.sdiff_subset, hR.2⟩
    have hc : (((E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ) ≤
        ((E.Q.card : ℝ) + 1) ^ (2 * r) := by
      have h1 := (Finset.card_le_card hsub).trans (card_powerset_filter_le E.Q (2 * r))
      exact_mod_cast h1
    have hr_le : ((2 * r : ℕ) : ℝ) ≤ 130 * Real.log E.L := by
      have h1 : (r : ℝ) < 60 * Real.log E.L + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; linarith
    calc (((E.Q \ qU).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
        ≤ (Real.exp (2 * E.L)) ^ (2 * r) :=
          hc.trans (pow_le_pow_left₀ (by positivity) hQ_card_le _)
      _ = Real.exp (((2 * r : ℕ) : ℝ) * (2 * E.L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (260 * E.L * Real.log E.L) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  have hterm_unif : ∀ q₁ ∈ Q1, ∀ q₂ ∈ Q2,
      (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (2 : ℝ) ^ E.J *
        (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ) ≤
      Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L) := by
    intro q₁ hq₁ q₂ hq₂
    have hq1c : (q₁.card : ℝ) ≤ 100 * Real.log E.L := (Finset.mem_filter.mp hq₁).2
    have hq2c : (q₂.card : ℝ) ≤ 400 * Real.log E.L := (Finset.mem_filter.mp hq₂).2
    have h4le : (4 : ℝ) ≤ Real.exp 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        have : (2 : ℝ) = 1 + 1 := by norm_num
        rw [this, Real.exp_add]
      rw [this]; nlinarith
    have h4q1 : (4 : ℝ) ^ q₁.card ≤ Real.exp (200 * Real.log E.L) := by
      calc (4 : ℝ) ^ q₁.card ≤ (Real.exp 2) ^ q₁.card := pow_le_pow_left₀ (by norm_num) h4le _
        _ = Real.exp ((q₁.card : ℝ) * 2) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (200 * Real.log E.L) := Real.exp_le_exp.mpr (by linarith)
    have h4q2 : (4 : ℝ) ^ q₂.card ≤ Real.exp (800 * Real.log E.L) := by
      calc (4 : ℝ) ^ q₂.card ≤ (Real.exp 2) ^ q₂.card := pow_le_pow_left₀ (by norm_num) h4le _
        _ = Real.exp ((q₂.card : ℝ) * 2) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (800 * Real.log E.L) := Real.exp_le_exp.mpr (by linarith)
    have h2J : (2 : ℝ) ^ E.J ≤ Real.exp (Real.log E.L) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hJ_le : (E.J : ℝ) ≤ Real.log E.L := by
        have h1 := E.hJU
        have hW : (1 : ℝ) ≤ 1200 * E.W := by linarith [E.hW]
        have h2 : Real.log E.L / (1200 * E.W) ≤ Real.log E.L / 1 :=
          div_le_div_of_nonneg_left hlogL_pos.le zero_lt_one hW
        linarith
      calc (2 : ℝ) ^ E.J ≤ (Real.exp 1) ^ E.J := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((E.J : ℝ) * 1) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Real.log E.L) := Real.exp_le_exp.mpr (by linarith)
    have hdiv5 : (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card ≤
        (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    calc (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
          (2 : ℝ) ^ E.J *
          (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
        ≤ ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card) * (2 : ℝ) ^ E.J *
            Real.exp (260 * E.L * Real.log E.L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdiv5 (by positivity))
            (hR_card (q₁ ∪ q₂)) (by positivity) (by positivity)
      _ ≤ (Real.exp (200 * Real.log E.L) * Real.exp (800 * Real.log E.L)) *
            Real.exp (Real.log E.L) * Real.exp (260 * E.L * Real.log E.L) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul h4q1 h4q2 (by positivity) (by positivity)) h2J
              (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hswap :
      ∑ j ∈ E.bins, (E.T j)⁻¹ *
        ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          (if inBin E j d q₁ ∧ inBin E j d q₂ then
            (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              (2 : ℝ) ^ E.J *
              (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
          else 0) ≤
      ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
        Real.exp (-(E.L ^ (1000 : ℝ))) *
          Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L) := by
    have h1 :
        ∑ j ∈ E.bins, (E.T j)⁻¹ *
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            (if inBin E j d q₁ ∧ inBin E j d q₂ then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (2 : ℝ) ^ E.J *
                (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
            else 0) ≤
        ∑ j ∈ E.bins, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            Real.exp (-(E.L ^ (1000 : ℝ))) *
              Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L)
          else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₂ hq₂ => ?_
      split_ifs
      · exact mul_le_mul (hT_inv j) (hterm_unif q₁ hq₁ q₂ hq₂) (by positivity) (Real.exp_pos _).le
      · rw [mul_zero]
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    set Cval := Real.exp (-(E.L ^ (1000 : ℝ))) *
      Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le1 : ((E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card : ℝ) ≤ 1 := by
      have hc : (E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card ≤ 1 :=
        Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ =>
          inBin_unique E (Finset.mem_filter.mp hj₁).2.1 (Finset.mem_filter.mp hj₂).2.1
      exact_mod_cast hc
    calc ((E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card : ℝ) * Cval
        ≤ 1 * Cval := mul_le_mul_of_nonneg_right hcard_le1 (by positivity)
      _ = Cval := one_mul _
  have hSV_ge1 : 1 ≤ E.S * E.V := by
    have hV1 : 1 ≤ E.V := by
      have h1 : (1 : ℝ) ≤ E.W ^ E.J := one_le_pow₀ (by linarith [E.hW])
      exact h1.trans E.V_ge_W_pow
    nlinarith [E.S_ge_one]
  have hLK_le : E.L / E.K ≤ Real.exp E.L := by
    calc E.L / E.K ≤ E.L := div_le_self hLpos.le hK_ge1
      _ ≤ Real.exp E.L := by linarith [Real.add_one_le_exp E.L]
  have hexp_dom : E.L + 3 * E.L + 200 * E.L * Real.log E.L + 800 * E.L * Real.log E.L +
      (1001 * Real.log E.L + 260 * E.L * Real.log E.L) - E.L ^ (1000 : ℝ) ≤
      -(E.L ^ (9 / 10 : ℝ)) := by
    have h1 : E.L + 3 * E.L + 200 * E.L * Real.log E.L + 800 * E.L * Real.log E.L +
        (1001 * Real.log E.L + 260 * E.L * Real.log E.L) ≤ 3000 * E.L ^ (2 : ℝ) := by
      have hsq : E.L ^ (2 : ℝ) = E.L * E.L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hsq]; nlinarith
    have h2 : E.L ^ (9 / 10 : ℝ) ≤ E.L ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : 3001 * E.L ^ (2 : ℝ) ≤ E.L ^ (1000 : ℝ) := by
      have h998 : (3001 : ℝ) ≤ E.L ^ (998 : ℝ) := by
        have h2p : (3001 : ℝ) ≤ E.L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]; nlinarith
        exact h2p.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 3001 * E.L ^ (2 : ℝ) ≤ E.L ^ (998 : ℝ) * E.L ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right h998 (Real.rpow_nonneg hLpos.le _)
        _ = E.L ^ (1000 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    linarith
  calc (E.L / E.K) *
        ∑ j ∈ E.bins, (E.T j)⁻¹ *
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            (if inBin E j d q₁ ∧ inBin E j d q₂ then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (2 : ℝ) ^ E.J *
                (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
            else 0)
      ≤ Real.exp E.L *
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            Real.exp (-(E.L ^ (1000 : ℝ))) *
              Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L) :=
        mul_le_mul hLK_le hswap (Finset.sum_nonneg fun j _ =>
          mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) E.hX) (E.T_ge_X j)).le)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> positivity)) (Real.exp_pos _).le
    _ = Real.exp E.L * (E.D.card : ℝ) * (Q1.card : ℝ) * (Q2.card : ℝ) *
          (Real.exp (-(E.L ^ (1000 : ℝ))) *
            Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Real.exp E.L * Real.exp (3 * E.L) * Real.exp (200 * E.L * Real.log E.L) *
          Real.exp (800 * E.L * Real.log E.L) *
          (Real.exp (-(E.L ^ (1000 : ℝ))) *
            Real.exp (1001 * Real.log E.L + 260 * E.L * Real.log E.L)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD_card_le (Real.exp_pos _).le)
          hQ1_card (Nat.cast_nonneg _) (by positivity)) hQ2_card (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (E.L + 3 * E.L + 200 * E.L * Real.log E.L + 800 * E.L * Real.log E.L +
          (1001 * Real.log E.L + 260 * E.L * Real.log E.L) - E.L ^ (1000 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(E.L ^ (9 / 10 : ℝ))) := Real.exp_le_exp.mpr hexp_dom
    _ ≤ E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
        nlinarith [Real.exp_pos (-(E.L ^ (9 / 10 : ℝ)))]

/-! ## Main density exceedance theorem `dens_bound` -/

private noncomputable def MTerm (E : EnvData) (r : ℕ) (q₁ q₂ : Finset ℕ) : ℝ :=
  (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
    (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
    (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r),
      (-1 : ℝ) ^ R.card * ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)))

private lemma MTerm_bounds (E : EnvData) (r : ℕ) (q₁ q₂ : Finset ℕ) :
    0 ≤ MTerm E r q₁ q₂ ∧
    MTerm E r q₁ q₂ ≤
      ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
        (∏ p ∈ E.Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ))))) +
      ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
        (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
        (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)))) := by
  have hQ_x : ∀ p ∈ E.Q \ (q₁ ∪ q₂), 0 ≤ (4 : ℝ) / (5 * (p : ℝ)) ∧ (4 : ℝ) / (5 * (p : ℝ)) ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (E.Q_prime (Finset.mem_sdiff.mp hp).1).1.one_le
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]; linarith
  have hb := alt_sum_powerset_bounds (E.Q \ (q₁ ∪ q₂)) (fun p => (4 : ℝ) / (5 * (p : ℝ))) hQ_x r
  have hpre_nn : 0 ≤ (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
      (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  refine ⟨mul_nonneg hpre_nn hb.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hb.2 hpre_nn
  simpa [MTerm, mul_add] using hmul

private lemma dens_step_bin (E : EnvData) (N : ℕ → ℕ) (hN : ∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) :
    let Q1 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 100 * Real.log E.L)
    let Q2 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 400 * Real.log E.L)
    let r := ⌈60 * Real.log E.L⌉₊
    (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
      ∑ e ∈ E.binPairs j,
        if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
          E.K / E.L < E.dens j e.1 (n : ℤ)
        then uW e.2 * env e.1 (n : ℤ) else 0) ≤
    (E.L / E.K) *
      (∑ j ∈ E.bins, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
        if inBin E j d q₁ ∧ inBin E j d q₂ then
          2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) +
    (E.L / E.K) *
      (∑ j ∈ E.bins, (E.T j)⁻¹ *
        ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              (2 : ℝ) ^ E.J *
              (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
          else 0) := by
  intro Q1 Q2 r
  have hLpos : 0 < E.L := lt_of_lt_of_le zero_lt_one E.hL1
  have hKpos : 0 < E.K := Real.exp_pos _
  have hLK_nn : 0 ≤ E.L / E.K := by positivity
  have hT_pos : ∀ j : ℕ, 0 < E.T j := fun j =>
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) E.hX) (E.T_ge_X j)
  have h1 : ∀ j ∈ E.bins,
      (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
        ∑ e ∈ E.binPairs j,
          (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              E.K / E.L < E.dens j e.1 (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0) ≤
      (E.L / E.K) *
        ((∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            if inBin E j d q₁ ∧ inBin E j d q₂ then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) +
          (E.T j)⁻¹ *
            ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              if inBin E j d q₁ ∧ inBin E j d q₂ then
                (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                  (2 : ℝ) ^ E.J *
                  (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
              else 0) := by
    intro j hj
    have hm := per_bin_markov_expand E j (N j)
    have hTinv_nn : 0 ≤ (E.T j)⁻¹ := (inv_pos.mpr (hT_pos j)).le
    have hNj_div : (E.T j)⁻¹ * (N j : ℝ) ≤ 2 := by
      rw [inv_mul_le_iff₀ (hT_pos j)]
      linarith [hN j hj]
    have hinner :
        (E.T j)⁻¹ *
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            (if inBin E j d q₁ ∧ inBin E j d q₂ then
              ∑ n ∈ Finset.Icc 1 (N j),
                if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
                  (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                    ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
                else 0
            else 0) ≤
        (∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            if inBin E j d q₁ ∧ inBin E j d q₂ then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) +
        (E.T j)⁻¹ *
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            if inBin E j d q₁ ∧ inBin E j d q₂ then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (2 : ℝ) ^ E.J *
                (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
            else 0 := by
      have hdist :
          (∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              if inBin E j d q₁ ∧ inBin E j d q₂ then
                2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) +
          (E.T j)⁻¹ *
            ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              (if inBin E j d q₁ ∧ inBin E j d q₂ then
                (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                  (2 : ℝ) ^ E.J *
                  (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
              else 0) =
          ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            if inBin E j d q₁ ∧ inBin E j d q₂ then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ +
              (E.T j)⁻¹ * ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (2 : ℝ) ^ E.J *
                (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ))
            else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        split_ifs <;> ring
      rw [hdist, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₁ hq₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q₂ hq₂ => ?_
      split_ifs with hb
      · have hq1p := (Finset.mem_filter.mp hq₁).1
        have hq2p := (Finset.mem_filter.mp hq₂).1
        have htu := single_tuple_n_sum_bound E hd (Finset.mem_powerset.mp hq1p)
          (Finset.mem_powerset.mp hq2p) (N j) r
        have hmul := mul_le_mul_of_nonneg_left htu hTinv_nn
        have hMnn := (MTerm_bounds E r q₁ q₂).1
        have hmain_le : (E.T j)⁻¹ * ((N j : ℝ) * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂) ≤
            2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ := by
          have hrew : (E.T j)⁻¹ * ((N j : ℝ) * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂) =
              ((E.T j)⁻¹ * (N j : ℝ)) * ((2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂) := by ring
          have hrew2 : 2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ =
              2 * ((2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right hNj_div (by positivity)
        have hmul' : (E.T j)⁻¹ *
            ((N j : ℝ) * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ +
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (2 : ℝ) ^ E.J *
                (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)) ≤
            2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ +
            (E.T j)⁻¹ * ((4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              (2 : ℝ) ^ E.J *
              (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)) := by
          rw [mul_add]; linarith
        exact hmul.trans hmul'
      · rw [mul_zero]
    calc (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
          ∑ e ∈ E.binPairs j,
            (if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
                E.K / E.L < E.dens j e.1 (n : ℤ)
              then uW e.2 * env e.1 (n : ℤ) else 0)
        ≤ (E.T j)⁻¹ * ((E.L / E.K) *
            ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              if inBin E j d q₁ ∧ inBin E j d q₂ then
                ∑ n ∈ Finset.Icc 1 (N j),
                  if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
                    (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                      ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
                  else 0
              else 0) := mul_le_mul_of_nonneg_left hm hTinv_nn
      _ = (E.L / E.K) * ((E.T j)⁻¹ *
            ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              if inBin E j d q₁ ∧ inBin E j d q₂ then
                ∑ n ∈ Finset.Icc 1 (N j),
                  if ∀ p ∈ q₁ ∪ q₂, (p : ℤ) ∣ (n : ℤ) then
                    (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                      ((5 : ℝ) ^ deg (E.Q \ (q₁ ∪ q₂)) (n : ℤ))⁻¹ * env d (n : ℤ)
                  else 0
              else 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner hLK_nn
  calc (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
          ∑ e ∈ E.binPairs j,
            if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
              E.K / E.L < E.dens j e.1 (n : ℤ)
            then uW e.2 * env e.1 (n : ℤ) else 0)
      ≤ ∑ j ∈ E.bins, (E.L / E.K) *
          ((∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
              if inBin E j d q₁ ∧ inBin E j d q₂ then
                2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) +
            (E.T j)⁻¹ *
              ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
                if inBin E j d q₁ ∧ inBin E j d q₂ then
                  (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                    (2 : ℝ) ^ E.J *
                    (((E.Q \ (q₁ ∪ q₂)).powerset.filter (fun R => R.card ≤ 2 * r)).card : ℝ)
                else 0) := Finset.sum_le_sum h1
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]

private lemma dens_main_part (E : EnvData) (C_anti : ℝ) (hL100 : 100 ≤ E.L)
    (hsumQ : ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ 2 * Real.log E.L)
    (hanti :
      (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
        if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / ((5 : ℝ) ^ (q₁ ∪ q₂).card) *
            (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
            (∏ p ∈ E.Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ))))
        else 0) ≤
      C_anti * E.S / E.L) :
    let Q1 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 100 * Real.log E.L)
    let Q2 := E.Q.powerset.filter (fun q => (q.card : ℝ) ≤ 400 * Real.log E.L)
    let r := ⌈60 * Real.log E.L⌉₊
    (E.L / E.K) *
      (∑ j ∈ E.bins, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
        if inBin E j d q₁ ∧ inBin E j d q₂ then
          2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) ≤
    (2 * C_anti) * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) +
    2 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by
  intro Q1 Q2 r
  have hLpos : 0 < E.L := by linarith
  have hKpos : 0 < E.K := Real.exp_pos _
  have hLK_nn : 0 ≤ E.L / E.K := by positivity
  have hswap_j :
      (∑ j ∈ E.bins, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
        if inBin E j d q₁ ∧ inBin E j d q₂ then
          2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) ≤
      2 * (2 : ℝ) ^ E.J * E.V *
        ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
          if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
            MTerm E r q₁ q₂ else 0 := by
    rw [Finset.sum_comm]
    have hd_le : ∀ d ∈ E.D,
        (∑ j ∈ E.bins, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) ≤
        2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ *
          ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
            if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
              MTerm E r q₁ q₂ else 0 := by
      intro d hd
      have hd_pos : 0 < d := (E.D_mem_primeFactors hd).2.2.1
      rw [Finset.sum_comm]
      have hq1_le :
          (∑ q₁ ∈ Q1, ∑ j ∈ E.bins, ∑ q₂ ∈ Q2,
            if inBin E j d q₁ ∧ inBin E j d q₂ then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) ≤
          ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0 := by
        refine Finset.sum_le_sum fun q₁ hq₁ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun q₂ hq₂ => ?_
        have hq1s := Finset.mem_powerset.mp (Finset.mem_filter.mp hq₁).1
        have hq2s := Finset.mem_powerset.mp (Finset.mem_filter.mp hq₂).1
        have hMnn := (MTerm_bounds E r q₁ q₂).1
        by_cases hlog : |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1
        · rw [ite_eq_left hlog, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hc : ((E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card : ℝ) ≤ 1 := by
            have h1 : (E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card ≤ 1 :=
              Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ =>
                inBin_unique E (Finset.mem_filter.mp hj₁).2.1 (Finset.mem_filter.mp hj₂).2.1
            exact_mod_cast h1
          have hval_nn : 0 ≤ 2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ := by positivity
          calc ((E.bins.filter (fun j => inBin E j d q₁ ∧ inBin E j d q₂)).card : ℝ) *
                (2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂)
              ≤ 1 * (2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂) :=
                mul_le_mul_of_nonneg_right hc hval_nn
            _ = _ := one_mul _
        · rw [ite_eq_right hlog]
          have hzero : ∑ j ∈ E.bins,
              (if inBin E j d q₁ ∧ inBin E j d q₂ then
                2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => ite_eq_right fun hb =>
              hlog (inBin_pair_abs_log_lt_one E hd_pos hq1s hq2s hb.1 hb.2)
          rw [hzero]
      refine hq1_le.trans ?_
      have hsub1 : Q1 ⊆ E.Q.powerset := Finset.filter_subset _ _
      have hsub2 : Q2 ⊆ E.Q.powerset := Finset.filter_subset _ _
      calc ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
            (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
              2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0)
          ≤ ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
              (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
                2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0) := by
            refine (Finset.sum_le_sum fun q₁ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun q₂ _ _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun q₁ _ _ =>
                Finset.sum_nonneg fun q₂ _ => ?_)
            · split_ifs
              · have := (MTerm_bounds E r q₁ q₂).1; positivity
              · exact le_rfl
            · split_ifs
              · have := (MTerm_bounds E r q₁ q₂).1; positivity
              · exact le_rfl
        _ = 2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ *
              ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
                if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
                  MTerm E r q₁ q₂ else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => by split_ifs <;> ring
    calc ∑ d ∈ E.D, ∑ j ∈ E.bins, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          (if inBin E j d q₁ ∧ inBin E j d q₂ then
            2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0)
        ≤ ∑ d ∈ E.D, 2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ *
            ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
              if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
                MTerm E r q₁ q₂ else 0 := Finset.sum_le_sum hd_le
      _ = 2 * (2 : ℝ) ^ E.J * (∑ d ∈ E.D, (d : ℝ)⁻¹) *
            ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
              if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
                MTerm E r q₁ q₂ else 0 := by
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
      _ = 2 * (2 : ℝ) ^ E.J * E.V *
            ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
              if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
                MTerm E r q₁ q₂ else 0 := by rw [E.sum_inv_D]
  have hsplit_MT :
      (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
        if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          MTerm E r q₁ q₂ else 0) ≤
      C_anti * E.S / E.L + E.S * E.L ^ (-358 : ℝ) := by
    have hterm : ∀ q₁ ∈ E.Q.powerset, ∀ q₂ ∈ E.Q.powerset,
        (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          MTerm E r q₁ q₂ else 0) ≤
        (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
            (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
            (∏ p ∈ E.Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ)))) else 0) +
        (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
          (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
          (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ))) := by
      intro q₁ _ q₂ _
      have hb := (MTerm_bounds E r q₁ q₂).2
      split_ifs
      · exact hb
      · rw [zero_add]
        exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    calc ∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
          (if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
            MTerm E r q₁ q₂ else 0)
        ≤ (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
            if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
              (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
                (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
                (∏ p ∈ E.Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ)))) else 0) +
          (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
            (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / (5 : ℝ) ^ (q₁ ∪ q₂).card *
              (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
              (∑ R ∈ (E.Q \ (q₁ ∪ q₂)).powersetCard (2 * r), ∏ p ∈ R, (4 : ℝ) / (5 * (p : ℝ)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q₁ hq₁ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun q₂ hq₂ => hterm q₁ hq₁ q₂ hq₂
      _ ≤ C_anti * E.S / E.L + E.S * E.L ^ (-358 : ℝ) := by
          exact add_le_add hanti (tail_bound_aux E hL100 hsumQ)
  have hK_inv_le1 : E.K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
  have hL_rpow : E.L * E.L ^ (-358 : ℝ) ≤ E.L ^ (-100 : ℝ) := by
    have h1 : E.L * E.L ^ (-358 : ℝ) = E.L ^ (-357 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one E.L]
      rw [← Real.rpow_add hLpos]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc (E.L / E.K) *
        (∑ j ∈ E.bins, ∑ d ∈ E.D, ∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2,
          if inBin E j d q₁ ∧ inBin E j d q₂ then
            2 * (2 : ℝ) ^ E.J * (d : ℝ)⁻¹ * MTerm E r q₁ q₂ else 0)
      ≤ (E.L / E.K) * (2 * (2 : ℝ) ^ E.J * E.V * (C_anti * E.S / E.L + E.S * E.L ^ (-358 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hswap_j.trans (mul_le_mul_of_nonneg_left hsplit_MT (by have := E.V_pos; positivity))) hLK_nn
    _ = (2 * C_anti) * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) +
        2 * E.S * E.V * (2 : ℝ) ^ E.J * E.K⁻¹ * (E.L * E.L ^ (-358 : ℝ)) := by
        field_simp [hLpos.ne', hKpos.ne']
    _ ≤ (2 * C_anti) * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) +
        2 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by
        refine add_le_add le_rfl ?_
        have hS := E.S_pos
        have hV := E.V_pos
        have h1 : 2 * E.S * E.V * (2 : ℝ) ^ E.J * E.K⁻¹ * (E.L * E.L ^ (-358 : ℝ)) ≤
            2 * E.S * E.V * (2 : ℝ) ^ E.J * 1 * E.L ^ (-100 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_inv_le1 (by positivity)) hL_rpow
            (by positivity) (by positivity)
        linarith

theorem dens_bound :
    ∃ C_dens : ℝ, 0 < C_dens ∧
      ∀ A : ℝ, 1000 ≤ A → ∀ W : ℝ, 10 ≤ W →
        Filter.Eventually (fun L : ℝ =>
          ∀ (E : EnvData), E.A = A → E.W = W → E.L = L →
          ∀ N : ℕ → ℕ, (∀ j ∈ E.bins, (N j : ℝ) ≤ 2 * E.T j) →
            (∑ j ∈ E.bins, (E.T j)⁻¹ * ∑ n ∈ Finset.Icc 1 (N j),
              ∑ e ∈ E.binPairs j,
                if e.2 ∣ n ∧ (deg E.Q (n : ℤ) : ℝ) ≤ 400 * Real.log E.L ∧
                  E.K / E.L < E.dens j e.1 (n : ℤ)
                then uW e.2 * env e.1 (n : ℤ) else 0) ≤
              C_dens * E.S * E.V *
                ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ)) +
                  Real.exp (-(E.L ^ (9 / 10 : ℝ)))))
        Filter.atTop := by
  obtain ⟨C_anti, hC_anti_pos, h_anti⟩ := anti_conc_Q
  refine ⟨max (2 * C_anti) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro A _ W _
  filter_upwards [sum_inv_Q_le, h_anti, Filter.eventually_ge_atTop (100 : ℝ)]
    with L hsumQ_ev hanti_ev hL100 E _ _ hEL N hN
  subst hEL
  have hsumQ : ∑ p ∈ E.Q, (p : ℝ)⁻¹ ≤ 2 * Real.log E.L := hsumQ_ev E.Q E.hQ_eq
  have hanti :
      (∑ q₁ ∈ E.Q.powerset, ∑ q₂ ∈ E.Q.powerset,
        if |Real.log (padProd q₁ : ℝ) - Real.log (padProd q₂ : ℝ)| < 1 then
          (4 : ℝ) ^ q₁.card * (4 : ℝ) ^ q₂.card / ((5 : ℝ) ^ (q₁ ∪ q₂).card) *
            (∏ p ∈ q₁ ∪ q₂, (p : ℝ)⁻¹) *
            (∏ p ∈ E.Q \ (q₁ ∪ q₂), (1 - (4 : ℝ) / (5 * (p : ℝ))))
        else 0) ≤
      C_anti * E.S / E.L := by
    simpa [EnvData.S] using hanti_ev E.Q E.hQ_eq
  have hstep := dens_step_bin E N hN
  have hmain := dens_main_part E C_anti hL100 hsumQ hanti
  have hcrt := crt_error_bound_aux E hL100
  have hcomb := hstep.trans (add_le_add hmain hcrt)
  set C_dens := max (2 * C_anti) 2
  have hC1 : 2 * C_anti ≤ C_dens := le_max_left _ _
  have hC2 : 2 ≤ C_dens := le_max_right _ _
  have hC3 : 1 ≤ C_dens := by linarith
  have hLpos : 0 < E.L := by linarith
  have hKpos : 0 < E.K := Real.exp_pos _
  have hSV_pos : 0 < E.S * E.V := mul_pos E.S_pos E.V_pos
  have hfinal :
      (2 * C_anti) * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) +
        2 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) +
        E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) ≤
      C_dens * E.S * E.V *
        ((2 : ℝ) ^ E.J * (E.K⁻¹ + E.L ^ (-100 : ℝ)) + Real.exp (-(E.L ^ (9 / 10 : ℝ)))) := by
    have ht1 : (2 * C_anti) * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) ≤
        C_dens * E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) := by
      have : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * E.K⁻¹) := by positivity
      nlinarith
    have ht2 : 2 * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) ≤
        C_dens * E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by
      have : 0 ≤ E.S * E.V * ((2 : ℝ) ^ E.J * E.L ^ (-100 : ℝ)) := by positivity
      nlinarith
    have ht3 : E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) ≤
        C_dens * E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by
      have : 0 ≤ E.S * E.V * Real.exp (-(E.L ^ (9 / 10 : ℝ))) := by positivity
      nlinarith
    linarith
  exact hcomb.trans hfinal

end EpsOai007DeletedEnvelope
