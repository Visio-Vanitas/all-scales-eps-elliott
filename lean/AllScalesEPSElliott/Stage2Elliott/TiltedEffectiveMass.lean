import AllScalesEPSElliott.Stage2Elliott.GoodBandSelection
import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionPrimeSums
import AllScalesEPSElliott.HighFrequency.PrimeMassScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Topology

noncomputable section

def effectivePaddingWeight (t : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ p ∈ t, (4*r p/p)

def effectiveInclusion (p : ℕ) (r : ℕ → ℝ) : ℝ := 4*r p/((p:ℝ)+4*r p)

def effectivePaddingLaw (Q : Finset ℕ) (r : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  effectivePaddingWeight t r / effectivePaddingMass Q r

theorem effectivePaddingMass_eq_sum (Q : Finset ℕ) (r : ℕ → ℝ) :
    effectivePaddingMass Q r = ∑ t ∈ Q.powerset, effectivePaddingWeight t r :=
  Finset.prod_one_add Q

private theorem mass_pos (Q : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 < effectivePaddingMass Q r := by
  apply prod_pos
  intro p _
  have := hr p
  positivity

private theorem weight_nonneg (t : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 ≤ effectivePaddingWeight t r := by
  apply prod_nonneg
  intro p _
  have := hr p
  positivity

theorem effectivePaddingLaw_total (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) :
    ∑ t ∈ Q.powerset, effectivePaddingLaw Q r t = 1 := by
  simp only [effectivePaddingLaw, ← sum_div, ← effectivePaddingMass_eq_sum,div_self (mass_pos Q hr).ne']

theorem effectiveInclusion_le {p : ℕ} (hp : 0 < p) (r : ℕ → ℝ)
    (hr : r p ∈ Set.Icc 0 1) : effectiveInclusion p r ≤ 4/((p:ℝ)+4) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hρ := hr.1
  rw [effectiveInclusion,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hr.2 hp'.le]

/-- Each padding atom factors over the included and excluded primes, also for zero amplitudes. -/
theorem effectivePaddingLaw_bernoulli (Q t : Finset ℕ) (ht : t ⊆ Q) (r : ℕ → ℝ)
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p, 0 ≤ r p) :
    effectivePaddingLaw Q r t =
      (∏ p ∈ t, effectiveInclusion p r) * ∏ p ∈ Q \ t, (1-effectiveInclusion p r) := by
  let a (p : ℕ) := 4*r p/(p:ℝ)
  have heq (p : ℕ) (hp : p ∈ Q) :
      effectiveInclusion p r = a p / (1+a p) ∧ 1-effectiveInclusion p r = 1/(1+a p) := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hQ p hp
    have hr0 := hr p
    have hd : 0 < (p:ℝ)+4*r p := by positivity
    dsimp [effectiveInclusion,a]
    constructor <;> field_simp
    ring
  rw [effectivePaddingLaw,effectivePaddingMass,effectivePaddingWeight]
  change (∏ p ∈ t, a p) / (∏ p ∈ Q, (1+a p)) = _
  rw [prod_congr rfl (fun p hp => (heq p (ht hp)).1),
    prod_congr rfl (fun p hp => (heq p (mem_sdiff.mp hp).1).2),
    prod_div_distrib (fun p => a p) (fun p => 1+a p),
    prod_div_distrib (fun _ => (1:ℝ)) (fun p => 1+a p),prod_const_one,div_mul_div_comm,mul_one,
    mul_comm (∏ p ∈ t, (1+a p)),prod_sdiff ht]

theorem effectivePaddingMoment (Q : Finset ℕ) (r F : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hQ : ∀ p ∈ Q, 0 < p) :
    ∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, F p =
      effectivePaddingMass Q r * ∑ p ∈ Q, effectiveInclusion p r * F p := by
  induction Q using Finset.induction_on with
  | empty => simp [effectivePaddingWeight]
  | @insert a Q ha ih =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast hQ a (mem_insert_self ..)
    have hs : 0 < (a:ℝ)+4*r a := by have := hr a; positivity
    have Hz : 1+4*r a/(a:ℝ) ≠ 0 := by have := hr a; positivity
    have hA : effectiveInclusion a r = (4*r a/a)/(1+4*r a/a) := by
      unfold effectiveInclusion
      field_simp
    rw [sum_powerset_insert ha]
    have e (t : Finset ℕ) (ht : t ∈ Q.powerset) :
        effectivePaddingWeight (insert a t) r * ∑ p ∈ insert a t, F p =
          (4*r a/a)*F a*effectivePaddingWeight t r +
            (4*r a/a)*(effectivePaddingWeight t r * ∑ p ∈ t, F p) := by
      have hh := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
      simp only [effectivePaddingWeight,prod_insert hh,sum_insert hh]
      ring
    rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← mul_sum,← effectivePaddingMass_eq_sum,
      ih (fun p hp => hQ p (mem_insert_of_mem hp)),sum_insert ha,hA]
    rw [show effectivePaddingMass (insert a Q) r = (1+4*r a/a)*effectivePaddingMass Q r from prod_insert ha]
    field_simp
    ring

set_option maxRecDepth 2048 in
/-- The two sharp first moments for the actual truncated padding primes. -/
theorem padding_prime_sums_modFive (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ l : ℕ, let Q := paddingPrimes L 100 l
      (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ 4*L ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ 4*log L := by
  obtain ⟨a₁,h₁⟩ := eventually_atTop.mp (modFive_interval_reciprocal h)
  obtain ⟨a₂,h₂⟩ := eventually_atTop.mp (modFive_interval_log_weight h)
  filter_upwards [(tendsto_pow_atTop (α := ℝ) (by decide : (100:ℕ) ≠ 0)).eventually_ge_atTop
    (max (max a₁ a₂) (exp 1)),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hcut hlog hL l
  let a : ℝ := L^(100:ℕ)
  let b : ℝ := exp L
  let Q := paddingPrimes L 100 l
  let I := modFiveInterval false a b
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans hcut
  have ha2 : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans hcut
  have hex : exp 1 ≤ a := (le_max_right _ _).trans hcut
  have hap : 0 < a := (exp_pos 1).trans_le hex
  have hal : 1 ≤ log a := (le_log_iff_exp_le hap).mpr hex
  have haq : Q ⊆ I := by
    intro p hp
    obtain ⟨hp',hpL,hm,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp'
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hap.le).mpr hpL,Nat.le_floor hpx⟩,hpp,decide_eq_false hm⟩
  by_cases hab : a ≤ b
  · have hrec := (abs_le.mp (h₁ a ha1 b hab false)).2
    have hlogp := (abs_le.mp (h₂ a ha2 b hab false)).2
    simp only [b,log_exp,Bool.false_eq_true,↓reduceIte] at hrec hlogp
    have hl₀ := Real.log_nonneg hal
    have h₁' := primeMass_mono haq
    have h₂' : (∑ p ∈ Q, log p / p) ≤ ∑ p ∈ I, log p / p :=
      sum_le_sum_of_subset_of_nonneg haq fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    change ∑ p ∈ I, log p / p - _ ≤ _ at hlogp
    change primeMass I - _ ≤ _ at hrec
    change (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ _ ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ _
    simp_rw [mul_div_assoc]
    rw [← mul_sum,show (∑ p ∈ Q, 4/(p:ℝ)) = 4*primeMass Q by simp [primeMass,div_eq_mul_inv,mul_sum]]
    constructor <;> linarith only [hL,hlog,hal,hl₀,hlogp,hrec,h₁',h₂']
  · have he : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact (not_lt_of_ge (Nat.floor_mono (le_of_not_ge hab))) (hlo.trans_le hhi)
    have hQ : Q = ∅ := subset_empty.mp (he ▸ haq)
    change (∑ p ∈ Q, _) ≤ _ ∧ (∑ p ∈ Q, _) ≤ _
    simp [hQ,show 0 ≤ L by linarith only [hL],show 0 ≤ log L by linarith only [hlog]]

/-- Weighted Markov inequality for simultaneous logarithmic size and degree cutoffs. -/
private theorem retained_ge_half (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) {L : ℝ} (hL : 0 < L) (hlog : 0 < log L)
    (h1 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, log p) ≤ effectivePaddingMass Q r * (4 * L))
    (h2 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * (t.card : ℝ)) ≤ effectivePaddingMass Q r * (4 * log L)) :
    effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
      (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  let good (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  have h (t : Finset ℕ) : effectivePaddingWeight t r ≤
      (if good t then effectivePaddingWeight t r else 0) +
      effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) +
      effectivePaddingWeight t r * t.card / (100 * log L) := by
    have hw := weight_nonneg t hr
    have hsum : 0 ≤ ∑ p ∈ t, log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hc : 0 ≤ effectivePaddingWeight t r * t.card / (100 * log L) := by positivity
    have hs : 0 ≤ effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) := by positivity
    by_cases hg : good t
    · simp only [hg, ↓reduceIte]; linarith only [hs, hc]
    · simp only [hg, ↓reduceIte, zero_add]
      rcases not_and_or.mp hg with hb | hb
      · have ht : 98 * L ≤ ∑ p ∈ t, log p := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 98 * L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hc]
      · have ht : 100 * log L ≤ t.card := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 100 * log L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hs]
  have hh := Finset.sum_le_sum (s := Q.powerset) (fun t _ => h t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div,
    ← effectivePaddingMass_eq_sum] at hh
  have h1' := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 98 * L)
  have h2' := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 100 * log L)
  have e1 : effectivePaddingMass Q r * (4 * L) / (98 * L) = (4 / 98 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  have e2 : effectivePaddingMass Q r * (4 * log L) / (100 * log L) = (4 / 100 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  change _ ≤ ∑ t ∈ Q.powerset.filter good, effectivePaddingWeight t r
  linarith only [hh, h1', h2', (mass_pos Q hr).le]

theorem effectivePaddingMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (l : ℕ) (r : ℕ → ℝ), (∀ p, 0 ≤ r p) →
      let Q := paddingPrimes L 100 l
      (∀ p ∈ Q, r p ≤ 1) →
      effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
        (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  filter_upwards [padding_prime_sums_modFive h,eventually_gt_atTop (1:ℝ)] with L hsum hL
  intro l r hr Q hr1
  have hp (p : ℕ) (ht : p ∈ Q) : 0 < p :=
    (Nat.prime_of_mem_primesLE (mem_filter.mp ht).1).pos
  have H (p : ℕ) (ht : p ∈ Q) : effectiveInclusion p r ≤ 4/(p:ℝ) :=
    (effectiveInclusion_le (hp p ht) r ⟨hr p,hr1 p ht⟩).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp p ht) (by linarith))
  apply retained_ge_half _ _ hr (zero_lt_one.trans hL) (log_pos hL)
  · rw [effectivePaddingMoment Q r _ hr hp]
    apply mul_le_mul_of_nonneg_left _ (mass_pos Q hr).le
    refine (sum_le_sum ?_).trans (hsum l).1
    intro p ht
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (H p ht) (log_natCast_nonneg p)
  · have hh := effectivePaddingMoment Q r (fun _ => 1) hr hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum H).trans (hsum l).2) (mass_pos Q hr).le

end
end AllScalesEPSElliott
