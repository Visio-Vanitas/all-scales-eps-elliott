import AllScalesEPSElliott.Applications.PiltzModelTransfer
import AllScalesEPSElliott.Assembly.AllScalesEPSMain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
All-scales Erdős–Pomerance–Sárközy / Hildebrand asymptotic for the `k`-fold Piltz divisor
function `d_k(n) = d_k(n + 1)` for EVERY integer `k ≥ 2` (prime or composite):
  `#{1 ≤ n ≤ X : d_k(n) = d_k(n + 1)} / X = c_{d_k} / (2 √(π log log X)) + O_k((log log X)^{-5/8})`
with `0 < c_{d_k} < 1` and `c_{d_2} = c_τ`, using ONLY the existing 4 Stage 1/Stage 2 interfaces.
-/

namespace AllScalesEPSElliott

open Finset Filter Real MeasureTheory
open scoped Classical SchwartzMap

noncomputable section

/-- Count of `1 ≤ n ≤ X` with `d_k(n) = d_k(n + 1)`. -/
def countEqPiltz (k : ℕ) (X : ℝ) : ℕ := countDiff (piltzDivisor k) X 0

/-- Dyadic count of `n ∈ [N, 2N)` with `d_k(n) = d_k(n + 1)`. -/
def piltzDyadicEqCount (k N : ℕ) : ℕ :=
  ((Ico N (2 * N)).filter fun n => piltzDivisor k n = piltzDivisor k (n + 1)).card

/-- Retained dyadic starts in `[N, 2N)` matching both `piltzRetained` and the required rough shift. -/
def piltzClassStarts (k N w : ℕ) (T H : ℝ) : Finset ℕ :=
  (Ico N (2 * N)).filter fun n =>
    dyadicSmoothPair w n ∈ piltzRetained k w T H ∧
    tauRoughDifference w n = piltzClassShift k (dyadicSmoothPair w n)

private theorem piltz_smooth_class_reduction {k : ℕ} (hk : 2 ≤ k) (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ B > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ w : ℕ in atTop,
      ∀ (N : ℕ) (T H : ℝ), 0 < N → 2 ≤ w → (w : ℝ) ≤ T → T ≤ 2 * N + 1 → 0 < H →
      |(piltzDyadicEqCount k N : ℝ) - (piltzClassStarts k N w T H).card| ≤
        4 * N / w + B * (2 * N + 1) * exp (-c * log T / log w) + 4 * D * N * log w / H := by
  obtain ⟨B, hB, c, hc, hsize⟩ := global_smooth_deletion hR
  obtain ⟨D, hD, hdiv⟩ := smooth_tau_truncation hM
  refine ⟨B, hB, c, hc, D, hD, hdiv.mono ?_⟩
  intro w hw N T H hN hw2 hwT hT hH
  let I := Ico N (2 * N)
  let S := I.filter fun n => piltzDivisor k n = piltzDivisor k (n + 1)
  let P := piltzClassStarts k N w T H
  let R := I.filter fun n => ¬Squarefree (roughPart w n) ∨ ¬Squarefree (roughPart w (n + 1))
  let A := smoothExceptional (2 * N) w T
  let F := I.filter fun n => H < (tau (smoothPart w n) : ℝ) ∨ H < (tau (smoothPart w (n + 1)) : ℝ)
  let E := (R ∪ A) ∪ F
  have agree (n : ℕ) (hn : n ∈ I) (hne : n ∉ E) : n ∈ S ↔ n ∈ P := by
    have hn' := mem_Ico.mp hn
    have hn0 := hN.trans_le hn'.1
    have hbad : n ∉ R ∧ n ∉ A ∧ n ∉ F := by simpa [E, or_assoc] using hne
    have hR' : Squarefree (roughPart w n) ∧ Squarefree (roughPart w (n + 1)) := by simpa [R, hn] using hbad.1
    have hn1 : n ∈ Icc 1 (2 * N) := mem_Icc.mpr ⟨hn0, hn'.2.le⟩
    have hA' : (smoothPart w n : ℝ) ≤ T ∧ (smoothPart w (n + 1) : ℝ) ≤ T := by
      simpa [A, smoothExceptional, hn1] using hbad.2.1
    have hF' : (tau (smoothPart w n) : ℝ) ≤ H ∧ (tau (smoothPart w (n + 1)) : ℝ) ≤ H := by
      simpa [F, hn] using hbad.2.2
    have hret : dyadicSmoothPair w n ∈ tauRetainedPairs w T H := by
      have hadm := dyadicSmoothPair_admissible (z := w) hn0
      simp only [tauRetainedPairs, dyadicSmoothPair, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨Nat.pos_of_ne_zero hadm.1, Nat.le_floor hA'.1⟩,
        ⟨Nat.pos_of_ne_zero hadm.2.1, Nat.le_floor hA'.2⟩⟩, hadm, hF'.1, hF'.2⟩
    have hclass : dyadicSmoothPair w n ∈ piltzRetained k w T H ↔ piltzCoreMatch k (dyadicSmoothPair w n) := by
      simp [piltzRetained, hret]
    have hnI : n ∈ Ico N (2 * N) := hn
    simp only [S, P, piltzClassStarts, mem_filter, hn, hnI, true_and, hclass]
    exact piltz_eq_iff_smooth_class hk hn0.ne' hR'.1 hR'.2
  have sub (S' P' : Finset ℕ) (hi : S' ⊆ I) (h : ∀ n ∈ I, n ∉ E → n ∈ S' → n ∈ P') :
      (S'.card : ℝ) ≤ (P'.card : ℝ) + E.card := by
    have Hsub : S' ⊆ P' ∪ E := fun n hn => by
      by_cases he : n ∈ E <;> [exact mem_union_right _ he; exact mem_union_left _ (h n (hi hn) he hn)]
    exact_mod_cast (card_le_card Hsub).trans (card_union_le ..)
  have hl := sub S P (filter_subset _ _) (fun n hn he => (agree n hn he).mp)
  have hr := sub P S (filter_subset _ _) (fun n hn he => (agree n hn he).mpr)
  have hs := hsize (2 * N) w T hw2 hwT (by simpa using hT)
  have hrough := rough_squarefree_dyadic_exception (w := w) hN (by omega)
  have hfst := hw (2 * N) H hH
  let Hset := (range (2 * N)).filter fun m => H < (tau (smoothPart w (m + 1)) : ℝ)
  have hsh : F.card ≤ Hset.card + Hset.card := tau_shifted_divisor_tail w N hN H
  have hsum : E.card ≤ R.card + A.card + F.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have hh : (E.card : ℝ) ≤ R.card + (A.card : ℝ) + (F.card : ℝ) := by exact_mod_cast hsum
  have hsh' : (F.card : ℝ) ≤ Hset.card + (Hset.card : ℝ) := by exact_mod_cast hsh
  push_cast at hfst hs
  change |(S.card : ℝ) - (P.card : ℝ)| ≤ _
  rw [abs_le, show 4 * D * N * log w / H = 2 * (D * (2 * N) * log w / H) by ring]
  constructor <;> linarith only [hh, hsh', hl, hr, hfst, hs, hrough]

private theorem piltz_deletion_at_scale {k : ℕ} (hk : 2 ≤ k) (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let R := U ^ (1 / 4 : ℝ)
      |(piltzDyadicEqCount k N : ℝ) - (piltzClassStarts k N ⌊U⌋₊ (exp R) U).card| ≤ K * N / U ^ (5 / 8 : ℝ) := by
  obtain ⟨B, hB, c, hc, D, hD, H⟩ := piltz_smooth_class_reduction hk hM hR
  refine ⟨8 + 3 * B + 4 * D, by positivity, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hut.eventually (tendsto_nat_floor_atTop.eventually H), hut.eventually (tau_tail_scales hc),
    hut.eventually tau_class_budget_scales, hut.eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (2 : ℕ)]
    with N h hx hs hU hN
  intro U R
  let w := ⌊U⌋₊; let Q := U ^ (5 / 8 : ℝ)
  change (3 : ℝ) ≤ U at hU
  have hu1 : 1 ≤ U := by linarith only [hU]
  have hu := zero_lt_one.trans_le hu1
  have hw2 : 2 ≤ w := Nat.le_floor (show (2 : ℝ) ≤ U by linarith only [hU])
  have hn : 0 < N := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast hN
  have hTR : exp R ≤ N := (exp_le_exp.mpr ((rpow_le_self_of_one_le hu1 (by norm_num)).trans
    (log_le_self (log_pos hN1).le))).trans_eq (exp_log (zero_lt_one.trans hN1))
  obtain ⟨hwT, htail, hdiv⟩ := hx
  have hUQ : 1 / U ≤ 1 / Q := one_div_le_one_div_of_le (rpow_pos_of_pos hu _) (rpow_le_self_of_one_le hu1 (by norm_num))
  have hfrac := hs.2.2.2.2.2
  change 2 / (w : ℝ) ≤ 4 / Q at hfrac
  change exp (-c * log (exp R) / log w) ≤ 1 / U at htail
  change log w / U ≤ 1 / Q at hdiv
  have HN := h N (exp R) U hn hw2 hwT (by linarith only [hTR, hN1]) hu
  have h1 := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2 * (N : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (htail.trans hUQ) (show 0 ≤ B * (2 * (N : ℝ) + 1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4 * D * N by positivity)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1.le hB.le) (show 0 ≤ 1 / Q by dsimp [Q]; positivity)
  apply HN.trans
  change 4 * N / w + B * (2 * N + 1) * exp (-c * log (exp R) / log w) + 4 * D * N * log w / U ≤ _ / Q
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢; linarith only [h1, h2, h3, h4]

private theorem piltz_dyadic_smoothed_count {k : ℕ} (hk : 2 ≤ k) (hθ : ModFiveThetaInput)
    (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) (hM : MertensInput)
    (η : 𝓢(ℝ, ℂ)) (h0 : η 0 = 1) (hoff : ∀ t : ℝ, 2 < |t| → η t = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let R := U ^ (1 / 4 : ℝ); let w := ⌊U⌋₊
      let S := piltzRetained k w (exp R) U
      ‖(∑ n ∈ Ico N (2 * N), tauClassTest w S
          (fun j m => smoothingKernel η R ((m : ℝ) - piltzClassShift k j)) n (tauRoughDifference w n)) -
        (N : ℂ) * ((cPiltz k * latticeGaussianMass U 0 : ℝ) : ℂ)‖ ≤ C * N / U ^ (5 / 8 : ℝ) := by
  obtain ⟨A, hA, htr⟩ := gen_dyadic_smoothed_transfer hF hT hM η (piltzClassShift k)
  obtain ⟨Ksm, hKsm, Hsm⟩ := smoothed_independent_band hM η h0 hoff
  obtain ⟨D, hD, Htail⟩ := tau_retained_model_moment_at_scale hθ hM
  let Ctot : ℝ := A + Ksm + ((k - 1 : ℕ) : ℝ) ^ 2 + D + 5
  refine ⟨Ctot, by dsimp [Ctot]; positivity, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [htr, hnat.eventually Hsm, hut.eventually Htail, hut.eventually tau_class_budget_scales,
    hut.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 : ℕ)]
    with N hN hsm htail hb hU h2
  intro U R w S
  let Q := U ^ (5 / 8 : ℝ); let J := tauRetainedPairs w (exp R) U; let g := latticeGaussianMass U 0
  have hx : sqrt (N : ℝ) / 2 ≤ N := by
    have H := sq_sqrt (Nat.cast_nonneg N); have h2' : (2 : ℝ) ≤ N := by exact_mod_cast h2
    nlinarith only [h2', H, sq_nonneg (sqrt (N : ℝ) - 1)]
  change 1 ≤ U at hU
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hwle : (w : ℝ) ≤ U := Nat.floor_le hU0.le
  obtain ⟨hw0, hg0, hg1, hR_Q, hl_Q, hw_Q⟩ := hb
  change 0 < w at hw0; change 0 ≤ g at hg0; change g ≤ 1 at hg1
  change R / U ≤ 1 / Q at hR_Q; change (log U) ^ 2 / U ≤ 1 / Q at hl_Q; change 2 / (w : ℝ) ≤ 4 / Q at hw_Q
  change 1 - ∑ j ∈ J, smoothPairModelMass w j ≤ D / Q at htail
  have hJ (j) (hj : j ∈ J) : admissibleSmoothPair w j := (tauRetainedPairs_class hj).1
  have hSadm (j) (hj : j ∈ S) : admissibleSmoothPair w j := hJ j (mem_filter.mp hj).1
  let band := modelPrimeBand w (lowPrimeCutoff N U)
  let M := primeModelSum .total (fun p : band => (p : ℕ))
  have h1 := hN w hwle S hSadm
  change ‖_ - (N : ℂ) * ∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)‖ ≤ A * N / Q at h1
  have hG (m : ℤ) : ‖smoothedPointMass M η R m - (latticeGaussianMass U m : ℂ)‖ ≤ Ksm * R / U :=
    (hsm N hx le_rfl w hwle .total m).1
  let W (j : ℕ × ℕ) := if piltzCoreMatch k j then smoothPairModelMass w j else 0
  have hW0 (j) : 0 ≤ W j := by unfold W; split <;> [exact measureReal_nonneg; exact le_rfl]
  have hW1 : ∑ j ∈ J, W j ≤ 1 :=
    (sum_le_sum fun j _ => by unfold W; split <;> [exact le_rfl; exact measureReal_nonneg]).trans
      (smoothPairModelMass_sum_le_one J hJ)
  have hshift_g (j) (hj : j ∈ J) : |latticeGaussianMass U (piltzClassShift k j) - g| ≤
      g * (((k - 1 : ℕ) : ℝ) ^ 2 * (log U) ^ 2 / U) := by
    have hm := piltzClassShift_bound hk hU hj
    let b' := (piltzClassShift k j : ℝ) ^ 2 / (4 * U)
    have hval : latticeGaussianMass U (piltzClassShift k j) = g * exp (-b') := by
      simp [g, latticeGaussianMass, b', div_eq_mul_inv, mul_comm]
    have hl1 : 1 - exp (-b') ≤ b' := by linarith only [add_one_le_exp (-b')]
    have hbnd : b' ≤ ((k - 1 : ℕ) : ℝ) ^ 2 * (log U) ^ 2 / U := by
      have hpow := mul_self_le_mul_self (abs_nonneg _) hm
      rw [← sq, sq_abs] at hpow; dsimp [b']
      rw [div_le_div_iff₀ (by positivity) hU0]; nlinarith only [mul_le_mul_of_nonneg_right hpow hU0.le]
    rw [hval, ← mul_sub_one, abs_mul, abs_of_nonneg hg0,
      abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [b']; positivity)))), neg_sub]
    exact mul_le_mul_of_nonneg_left (hl1.trans hbnd) hg0
  have hS_eq : (∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)) =
      ∑ j ∈ J, (W j : ℂ) * smoothedPointMass M η R (piltzClassShift k j) := by
    dsimp only [S, piltzRetained]; rw [sum_filter]; apply sum_congr rfl; intro j _; unfold W; split <;> simp
  have hmod_err : ‖(∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)) -
      ((cPiltz k * g : ℝ) : ℂ)‖ ≤ (Ksm + ((k - 1 : ℕ) : ℝ) ^ 2 + D + 5) / Q := by
    rw [hS_eq]
    have hpart1 : ‖(∑ j ∈ J, (W j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)) -
        (((∑ j ∈ J, W j) * g : ℝ) : ℂ)‖ ≤ Ksm * R / U + g * (((k - 1 : ℕ) : ℝ) ^ 2 * (log U) ^ 2 / U) := by
      have heq : (∑ j ∈ J, (W j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)) - (((∑ j ∈ J, W j) * g : ℝ) : ℂ) =
          ∑ j ∈ J, (W j : ℂ) * (smoothedPointMass M η R (piltzClassShift k j) - (g : ℂ)) := by
        push_cast; rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
      rw [heq]; refine (norm_sum_le ..).trans ?_
      calc _ ≤ ∑ j ∈ J, W j * (Ksm * R / U + g * (((k - 1 : ℕ) : ℝ) ^ 2 * (log U) ^ 2 / U)) := by
              apply sum_le_sum; intro j hj
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 j)]
              apply mul_le_mul_of_nonneg_left _ (hW0 j)
              refine (norm_sub_le_norm_sub_add_norm_sub _ (latticeGaussianMass U (piltzClassShift k j) : ℂ) _).trans
                (add_le_add (hG _) ?_)
              simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hshift_g j hj
           _ = (∑ j ∈ J, W j) * _ := (sum_mul ..).symm
           _ ≤ _ := mul_le_of_le_one_left (by positivity) hW1
    have hmass := piltz_smooth_mass_error hk hw0 J hJ
    have hpart2 : ‖(((∑ j ∈ J, W j) * g : ℝ) : ℂ) - ((cPiltz k * g : ℝ) : ℂ)‖ ≤
        g * ((1 - ∑ j ∈ J, smoothPairModelMass w j) + 2 / (w : ℝ)) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hg0, mul_comm]
      exact mul_le_mul_of_nonneg_left hmass hg0
    refine (norm_sub_le_norm_sub_add_norm_sub _ (((∑ j ∈ J, W j) * g : ℝ) : ℂ) _).trans ((add_le_add hpart1 hpart2).trans ?_)
    have hmt : 0 ≤ 1 - ∑ j ∈ J, smoothPairModelMass w j := sub_nonneg.mpr (smoothPairModelMass_sum_le_one _ hJ)
    have h1' := mul_le_mul_of_nonneg_left hR_Q hKsm.le
    have h2' : g * (((k - 1 : ℕ) : ℝ) ^ 2 * (log U) ^ 2 / U) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 / Q := by
      refine (mul_le_of_le_one_left (by positivity) hg1).trans ?_
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hl_Q (sq_nonneg _)).trans_eq (by ring)
    have h3' : g * ((1 - ∑ j ∈ J, smoothPairModelMass w j) + 2 / (w : ℝ)) ≤ (D + 4) / Q := by
      refine (mul_le_of_le_one_left (add_nonneg hmt (by positivity)) hg1).trans ?_
      linarith only [htail, hw_Q, show (D + 4) / Q = D / Q + 4 / Q by ring]
    rw [mul_div_assoc]
    linarith only [h1', h2', h3', show (Ksm + ((k - 1 : ℕ) : ℝ) ^ 2 + D + 5) / Q =
      Ksm * (1 / Q) + ((k - 1 : ℕ) : ℝ) ^ 2 / Q + (D + 4) / Q + 1 / Q by ring, show (0 : ℝ) ≤ 1 / Q by positivity]
  have hn : ‖(N : ℂ) * (∑ j ∈ S, (smoothPairModelMass w j : ℂ) * smoothedPointMass M η R (piltzClassShift k j)) -
      (N : ℂ) * ((cPiltz k * g : ℝ) : ℂ)‖ ≤ N * ((Ksm + ((k - 1 : ℕ) : ℝ) ^ 2 + D + 5) / Q) := by
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hmod_err (Nat.cast_nonneg N)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 hn).trans_eq (by dsimp [Ctot, Q]; ring))

private theorem piltz_classes_unsmoothing {k : ℕ} (η : 𝓢(ℝ, ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0)
    {N w : ℕ} {R H E : ℝ} (hN : 0 < N) (hR : 4 < R) (hE : 0 ≤ E) (hAP : tauProgressionEstimate N w R E) :
    let S := piltzRetained k w (exp R) H
    ‖((piltzClassStarts k N w (exp R) H).card : ℂ) -
      ∑ n ∈ Ico N (2 * N), tauClassTest w S
        (fun j m => smoothingKernel η R ((m : ℝ) - piltzClassShift k j)) n (tauRoughDifference w n)‖ ≤
      (1 + SchwartzMap.seminorm ℝ 0 0 η) * ((exp R) ^ 2 * H ^ 2 * E) := by
  intro S
  let I := Ico N (2 * N); let p := dyadicSmoothPair w; let A := I.filter fun n => p n ∈ S
  let v (n : ℕ) := tauRoughDifference w n - piltzClassShift k (p n)
  let M : Measure ℤ := ∑ n ∈ A, Measure.dirac (v n)
  have : IsFiniteMeasure M := by unfold M; infer_instance
  have hint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ → F) :
      (∫ x, G x ∂M) = ∑ n ∈ A, G (v n) := by
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]; simp only [integral_dirac]
  have mass : M.real {0} = (piltzClassStarts k N w (exp R) H).card := by
    rw [← integral_indicator_one (measurableSet_singleton 0), hint]
    simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, sum_boole]
    exact congrArg ((↑) : ℕ → ℝ) (congrArg Finset.card (by ext n; simp [A, I, S, v, piltzClassStarts, sub_eq_zero, p, and_assoc]))
  have hsm : smoothedPointMass M η R 0 = ∑ n ∈ I, tauClassTest w S
      (fun j m => smoothingKernel η R ((m : ℝ) - piltzClassShift k j)) n (tauRoughDifference w n) := by
    rw [← integral_smoothingKernel_eq M η (by linarith) 0, hint]; simp [A, v, tauClassTest, p, sum_filter]
  have hchar (a : ℝ) (ha : 1 / R ≤ |a|) (ha' : |a| ≤ 1 / 2) :
      ‖charFun (M.map ((↑) : ℤ → ℝ)) (2 * π * a)‖ ≤ (exp R) ^ 2 * H ^ 2 * E := by
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop), hint]
    have hsum_eq : (∑ n ∈ A, Complex.exp (((2 * π * a : ℝ) : ℂ) * ((v n : ℝ) : ℂ) * Complex.I)) =
        ∑ j ∈ S, additiveChar a (-piltzClassShift k j) *
          ∑ n ∈ I, if p n = j then additiveChar a (tauRoughDifference w n) else 0 := by
      simp only [mul_sum, sum_filter, A]; rw [sum_comm]; apply sum_congr rfl; intro n _
      simp only [mul_ite, mul_zero, sum_ite_eq, v, additiveChar, ← Complex.exp_add]
      split_ifs
      · congr 1; push_cast; ring
      · rfl
    rw [hsum_eq]
    have hScard : (S.card : ℝ) ≤ (exp R) ^ 2 := by
      have hc : S.card ≤ ⌊exp R⌋₊ ^ 2 :=
        (card_le_card (filter_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans (by simp [pow_two]))
      exact (by exact_mod_cast hc : (S.card : ℝ) ≤ (⌊exp R⌋₊ : ℝ) ^ 2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _)
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => H ^ 2 * E) fun j hj => ?_).trans ?_)
    · rw [norm_mul, show ‖additiveChar a (-piltzClassShift k j)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      obtain ⟨d, e⟩ := j; have hr := (mem_filter.mp hj).1
      obtain ⟨hi, hm, hdH, heH⟩ := mem_filter.mp hr; obtain ⟨hdT, heT⟩ := mem_product.mp hi
      have hdR := (Nat.le_floor_iff (exp_pos R).le).mp (mem_Icc.mp hdT).2
      have heR := (Nat.le_floor_iff (exp_pos R).le).mp (mem_Icc.mp heT).2
      have hs := tau_smooth_class_from_progressions hN hm (tauRoughPhase w (-a)) (tauRoughPhase w a) hE
      have heq (n : ℕ) : (if p n = (d, e) then additiveChar a (tauRoughDifference w n) else 0) =
          (if smoothPart w n = d ∧ smoothPart w (n + 1) = e then tauRoughPhase w (-a) n * tauRoughPhase w a (n + 1) else 0) := by
        simp only [p, dyadicSmoothPair, Prod.mk.injEq, tauRoughDifference, tauRoughPhase, additiveChar, ← Complex.exp_add]
        split_ifs
        · congr 1; push_cast; ring
        · rfl
      simp_rw [heq]; have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hdH
      refine (hs ?_).trans (mul_le_mul_of_nonneg_right (by rw [pow_two]; gcongr) hE)
      intro l hl hld t ht
      have hl' : (l : ℝ) ≤ (d : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (mul_pos (pow_pos (Nat.pos_of_ne_zero hm.1) _) (pow_pos (Nat.pos_of_ne_zero hm.2.1) _)) hld
      have hbound : (l : ℝ) ≤ exp (4 * R) := hl'.trans (by
        calc (d : ℝ) ^ 2 * (e : ℝ) ^ 2 ≤ (exp R) ^ 2 * (exp R) ^ 2 := by gcongr
          _ = exp (4 * R) := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring)
      exact hAP (-a) (by simpa only [abs_neg] using ha) (by simpa only [abs_neg] using ha') l hl hbound t ht _ _
        (coprimeGate_multiplicative (tauRoughPhase_multiplicative w (-a)) _)
        (coprimeGate_multiplicative (tauRoughPhase_multiplicative w a) _)
        (fun q hq hwq => (coprimeGate_unused_large_prime hq hwq _).trans (tauRoughPhase_prime (-a) hq hwq))
    · simpa [mul_assoc] using mul_le_mul_of_nonneg_right hScard (mul_nonneg (sq_nonneg H) hE)
  have hk := point_mass_unsmoothing M η heven hone hoff hR (by positivity) hchar 0
  rwa [mass, hsm, Complex.ofReal_natCast] at hk

/-- **All-Scales EPS–Hildebrand Asymptotic for the `k`-Fold Piltz Divisor Function `d_k(n) = d_k(n + 1)`.**
Holds unconditionally (relative to the 4 Stage 1/Stage 2 literature interfaces) for EVERY `k ≥ 2`
(prime or composite!), with `0 < c_{d_k} < 1`, `c_{d_2} = c_τ`, and explicit error `O_k((log log X)^{-5/8})`. -/
theorem all_scales_eps_piltz_divisor (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) (k : ℕ) (hk : 2 ≤ k) :
    0 < cPiltz k ∧ cPiltz k < 1 ∧ ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      let U := log (log X)
      |(countEqPiltz k X : ℝ) / X - cPiltz k / (2 * sqrt (π * U))| ≤ K / U ^ (5 / 8 : ℝ) := by
  refine ⟨cPiltz_pos hk, cPiltz_lt_one hk, ?_⟩
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  obtain ⟨Kdel, hKdel, hdel⟩ := piltz_deletion_at_scale hk proved_mertens_input proved_smooth_number_tail_input
  obtain ⟨Clow, hClow, hlow⟩ := piltz_dyadic_smoothed_count hk hθ proved_fundamental_sieve_input
    proved_smooth_number_tail_input proved_mertens_input η (hone 0 (by norm_num)) hoff
  obtain ⟨c, hc, B, hB, Hhigh⟩ := stage1_high_frequency_from_stage2 hθ hV hMRT h007
  let M := 1 + SchwartzMap.seminorm ℝ 0 0 η
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have Hdyad : ∀ᶠ N : ℕ in atTop, ∀ _i : Unit, let U := log (log N)
      |(integerDyadicDiffCount N (piltzDivisor k) 0 : ℝ) / N - cPiltz k * latticeGaussianMass U 0| ≤
        (Kdel + Clow + M * B) / U ^ (5 / 8 : ℝ) := by
    have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hdel, hlow, Hhigh, hut.eventually (tau_high_frequency_budget hc),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hut).eventually_gt_atTop 4,
      eventually_gt_atTop (0 : ℕ)] with N hdl hlw hAP hbudget hRlarge hn _
    intro U
    let R := U ^ (1 / 4 : ℝ); let Q := U ^ (5 / 8 : ℝ); let w := ⌊U⌋₊
    let E := B * N * exp (-c * sqrt U); let g := cPiltz k * latticeGaussianMass U 0
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
    have hcase := piltz_classes_unsmoothing (k := k) (H := U) η heven hone hoff hn hRlarge
      (show 0 ≤ E by dsimp [E]; positivity) hAP.2
    have hco := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hcase hlw)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hco
    have habs := (abs_sub_le _ _ _).trans (add_le_add hdl hco)
    have hp := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ M * (B * (N : ℝ)) by positivity)
    have hcnt_eq : integerDyadicDiffCount N (piltzDivisor k) 0 = piltzDyadicEqCount k N := by
      apply congrArg Finset.card; ext n; simp only [mem_filter, sub_eq_zero, Nat.cast_inj]
      exact and_congr_right fun _ => eq_comm
    rw [hcnt_eq, show (piltzDyadicEqCount k N : ℝ) / N - g = ((piltzDyadicEqCount k N : ℝ) - N * g) / N by field_simp,
      abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have habs' : |(piltzDyadicEqCount k N : ℝ) - N * g| ≤
        Kdel * N / Q + M * (B * N) * (exp R ^ 2 * U ^ 2 * exp (-c * sqrt U)) + Clow * N / Q := by
      dsimp only [Function.comp_apply, g, Q, R, E, M] at habs ⊢
      exact habs.trans_eq (by ring)
    have hp' : M * (B * (N : ℝ)) * (exp R ^ 2 * U ^ 2 * exp (-c * sqrt U)) ≤ M * (B * (N : ℝ)) * (1 / Q) := by
      dsimp only [Function.comp_apply, R, U, Q] at hp ⊢; exact hp
    have hrhs : Kdel * N / Q + M * (B * N) * (1 / Q) + Clow * N / Q = (Kdel + Clow + M * B) / Q * N := by ring
    linarith only [habs', hp', hrhs]
  obtain ⟨K, hK, hp⟩ := prefix_family_of_dyadic_gaussian (fun _ : Unit => piltzDivisor k)
    (fun _ => 0) (fun _ => cPiltz k) (fun _ => (cPiltz_pos hk).le) (fun _ => (cPiltz_lt_one hk).le)
    ⟨Kdel + Clow + M * B, by positivity, Hdyad⟩
  refine ⟨K, hK, hp.mono fun X hx => ?_⟩
  simpa [countEqPiltz, gaussianDensity, latticeGaussianMass, div_eq_mul_inv] using hx ()

end
end AllScalesEPSElliott
