import AllScalesEPSElliott.HighFrequency.RoughShiftCorrelation
import AllScalesEPSElliott.HighFrequency.UniformShortSums
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency

open Filter Real Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

def graphScale (κ X : ℝ) : ℝ := exp (κ*sqrt (log (log X)))

private theorem scale_tends {κ : ℝ} (hκ : 0 < κ) : Tendsto (graphScale κ) atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul_atTop hκ)

private theorem short_length_error :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, exp (L^(199/200:ℝ))/2 ≤ D →
      10 ≤ D ∧ log (log D) / log D ≤ 2 * L^(-(31:ℝ)/100) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<199/200 by norm_num)).eventually_ge_atTop 20,
    (tendsto_rpow_atTop (show (0:ℝ)<3/8 by norm_num)).eventually_ge_atTop 2]
    with L hL hA hR D hD
  change (20:ℝ) ≤ L^(199/200:ℝ) at hA
  change (2:ℝ) ≤ L^(3/8:ℝ) at hR
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hd : 10 ≤ D := by linarith only [hD,hA,add_one_le_exp (L^(199/200:ℝ))]
  have hDp : 0<D := by linarith
  have hlog := log_le_log (by positivity) hD
  rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at hlog
  have he : L^(62/100:ℝ)*L^(3/8:ℝ) = L^(199/200:ℝ) := by rw [← rpow_add hLp]; norm_num
  have hmid : L^(62/100:ℝ) ≤ log D := by
    have hp := mul_le_mul_of_nonneg_left hR (rpow_nonneg hLp.le (62/100:ℝ))
    rw [he] at hp
    linarith only [hA,hlog,hp,log_two_lt_d9]
  have hlogpos : 0 < log D := (rpow_pos_of_pos hLp _).trans_le hmid
  have hroot : L^(31/100:ℝ) ≤ sqrt (log D) := by
    rw [le_sqrt (rpow_nonneg hLp.le _) hlogpos.le, ← rpow_natCast _ 2, ← rpow_mul hLp.le]
    rw [show (31/100:ℝ)*((2:ℕ):ℝ) = 62/100 by norm_num]
    exact hmid
  have hlo : log (log D) ≤ 2*sqrt (log D) := by
    linarith only [log_sqrt hlogpos.le,log_le_self (sqrt_nonneg (log D))]
  refine ⟨hd,?_⟩
  calc
    _ ≤ 2*sqrt (log D)/log D := div_le_div_of_nonneg_right hlo hlogpos.le
    _ = 2 / sqrt (log D) := by
      rw [← sq_sqrt hlogpos.le]; simp [sqrt_nonneg]; field_simp
    _ ≤ _ := by
      rw [neg_div, rpow_neg hLp.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hLp _) hroot) (by norm_num)

private theorem ambient_log_scale {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, sqrt X/2 ≤ Y →
      exp (4*graphScale κ X) ≤ Y ∧ 1/(log Y)^(1/700:ℝ) ≤ (graphScale κ X)^(-(31:ℝ)/100) ∧
      exp (-sqrt (log (log X))/640) ≤ (graphScale κ X)^(-(31:ℝ)/100) := by
  let u (X : ℝ) := sqrt (log (log X))
  have hu : Tendsto u atTop atTop := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2:ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (0:ℝ),
    hu.eventually_ge_atTop 10, (scale_tends hκ).eventually_ge_atTop 2]
    with X hx hlog hu₀ hscale Y hY
  change 0 ≤ log (log X) at hlog
  let L := graphScale κ X
  have hL : 2 ≤ L := hscale
  have hXp : 0<X := by linarith
  have hYp : 0<Y := lt_of_lt_of_le (by positivity) hY
  have hU : u X ^ 2 = log (log X) := sq_sqrt hlog
  have hU' : log X = exp (u X^2) := by
    rw [hU, exp_log (log_pos (by linarith only [hx]))]
  have hly := log_le_log (by positivity) hY
  rw [log_div (sqrt_pos.mpr hXp).ne' (by norm_num),log_sqrt hXp.le] at hly
  have hbig : 700*(κ * u X) + 2 ≤ u X^2 := by
    have hk := mul_le_mul_of_nonneg_right hκ' (show 0 ≤ u X from sqrt_nonneg _)
    nlinarith only [hu₀,hk,sq_nonneg (u X-2)]
  have h3 : 4 ≤ exp (2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num, exp_add]
    nlinarith only [add_one_le_exp (1:ℝ),sq_nonneg (exp 1 - 2)]
  have h4 : L^700 ≤ log Y := by
    have he := exp_le_exp.mpr hbig
    rw [exp_add, ← hU', show exp (700 * (κ*u X)) = L^700 by simpa only [Nat.cast_ofNat, L, graphScale, u] using exp_nat_mul (κ*u X) 700] at he
    change L^700*exp 2 ≤ log X at he
    have hp : 1 ≤ L^700 := one_le_pow₀ (by linarith) 
    generalize L^700 = a at hp he ⊢
    linarith only [hly,he,mul_le_mul_of_nonneg_left h3 (show 0≤a by linarith only [hp]),hp,log_two_lt_d9]
  have h700 : 4*L ≤ L^700 := by
    calc
      _ ≤ L^2*L := mul_le_mul_of_nonneg_right (by nlinarith only [hL,sq_nonneg (L-2)]) (by linarith)
      _ = L^3 := (pow_succ L 2).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have h1 : L ≤ (log Y)^(1/700:ℝ) := by
    have hpow := rpow_le_rpow (pow_nonneg (show 0≤L by linarith) 700) h4 (show (0:ℝ) ≤ 1/700 by norm_num)
    rwa [← rpow_natCast L 700, ← rpow_mul (by linarith : 0 ≤ L), show ((700:ℕ):ℝ)*(1/700) = 1 by norm_num,
      rpow_one] at hpow
  refine ⟨(exp_le_exp.mpr (h700.trans h4)).trans_eq (exp_log hYp), ?_, ?_⟩
  · calc
      _ ≤ L⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) h1
      _ ≤ _ := by rw [← rpow_neg_one L]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · change exp (-(u X)/640) ≤ (exp (κ*u X))^(-(31:ℝ)/100)
    rw [← exp_mul, exp_le_exp]
    have hk := mul_le_mul_of_nonneg_right hκ' (show 0 ≤ u X from sqrt_nonneg _)
    linarith only [hk, sqrt_nonneg (log (log X))]

/-- Rough-shift correlation in a fixed residue class at the growing graph scale.
All analytic hypotheses are the four published prime and short-sum estimates.
The implied constant is independent of the modulus and of both test functions. -/
theorem mrt_rough_shift_correlation (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ),
      let L := graphScale κ X
      w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| → |α| ≤ 1/2 →
      sqrt X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      f 1 = 1 → (∀ a b : ℕ, 0<a → 0<b → a.Coprime b → f (a*b) = f a*f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
         (if (v:ZMod l) = b then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ K*L^(-(21:ℝ)/20) := by
  obtain ⟨B,hB,hm⟩ := high_frequency_short_sums hM hV hP hMRT
  obtain ⟨C,hC,hs⟩ := rough_shift_saving hM
  refine ⟨3+3*(4*B)*C, by positivity, ?_⟩
  filter_upwards [hm, (scale_tends hκ).eventually hs, (scale_tends hκ).eventually short_length_error,
    ambient_log_scale hκ hκ', (scale_tends hκ).eventually_ge_atTop 1]
    with X hm hs hlen hscale hL
  intro w α Y D s l _ b a f g L hw ha ha' hY₀ hY₁ hD₀ hD₁ hZ hr haw hf hg hf1 hmul hfp
  obtain ⟨hbig,herr₁,herr₂⟩ := hscale Y hY₀
  obtain ⟨h10,herr₀⟩ := hlen D hD₀
  have hDY : (D:ℝ) ≤ Y := hD₁.trans ((exp_le_exp.mpr (by change 1 ≤ L at hL; linarith only [hL])).trans hbig)
  have hmrt := hm w α Y D f hw ha ha' hY₀ hY₁ h10 hDY hf1 (fun n _ => hf n) hmul hfp
  have hshort (θ : ℝ) : (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ (4*B)*Y*D*L^(-(31:ℝ)/100) := by
    apply (hmrt θ).trans
    have herr : exp (-sqrt (log (log X))/640) + log (log D)/log D + 1/(log Y)^(1/700:ℝ)
        ≤ 4*L^(-(31:ℝ)/100) := by linarith only [herr₀,herr₁,herr₂]
    linarith only [mul_le_mul_of_nonneg_left herr (show (0:ℝ) ≤ B*D*Y by positivity)]
  have h := hs Y D s l b a f g (4*B) (by positivity) hD₀ hD₁ hbig hZ hr haw hf hg hshort
  exact h.trans_eq (by congr 2; norm_num)

private theorem divisibilityProduct (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∏ p ∈ P, (if p ∣ n then (1:ℂ) else 0)) =
      if (∏ p ∈ P,p) ∣ n then 1 else 0 := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p s hs ih =>
    have hpp := hp p (mem_insert_self p s)
    have hsp q (hq : q ∈ s) := hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hsp q hq)).mpr (fun h => hs (h ▸ hq))
    have he : p * (∏ q ∈ s,q) ∣ n ↔ p ∣ n ∧ (∏ q ∈ s,q) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [prod_insert hs,prod_insert hs,ih hsp]
    by_cases h1 : p ∣ n <;> by_cases h2 : (∏ q ∈ s,q) ∣ n <;> simp [he,h1,h2]

/-- Expand the actual centered prime-divisibility product. The removed set
contributes the reciprocal of its product and the sign of its cardinality. -/
theorem centered_divisibility_expansion (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    ∏ p ∈ P, ((if p ∣ n then (1:ℂ) else 0)-(p:ℂ)⁻¹) =
      ∑ t ∈ P.powerset, (-1:ℂ)^t.card *
        (if (∏ p ∈ P \ t, p) ∣ n then 1 else 0) * (((∏ p ∈ t,p : ℕ) : ℂ))⁻¹ := by
  rw [prod_sub]
  apply sum_congr rfl
  intro t _
  rw [divisibilityProduct _ (fun p hh => hp p (mem_sdiff.mp hh).1), prod_inv_distrib, Nat.cast_prod]

private theorem sum_multiples (N r : ℕ) (hr : 0<r) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if r ∣ n then F n else 0) = ∑ v ∈ Icc 1 (N/r), F (r*v) := by
  rw [← sum_filter]
  have hm : (Icc 1 (N/r)).image (fun v => r*v) = (Icc 1 N).filter (fun n => r ∣ n) := by
    ext n
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨v,⟨hv,hn⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hr hv, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hn⟩,
        dvd_mul_right ..⟩
    · rintro ⟨⟨h1,hN⟩,⟨v,rfl⟩⟩
      have hv : 0 < v := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1)
      exact ⟨v,⟨hv,
        (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hN)⟩,rfl⟩
  rw [← hm, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he)]

/-- Actual partial-divisibility term after removing a product `z`. The
substitution `n=rv` is exact even at the upper cutoff and in imprimitive
progressions. Both test functions remain unaltered during this step. -/
theorem centering_dilation {l : ℕ} [NeZero l] (r z N : ℕ) (b : ZMod l)
    (hr : 0 < r) (hc : r.Coprime l) (f g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if r ∣ n ∧ (n:ZMod l) = (r:ZMod l)*(b*z) then
      f n * conj (g (n + r*z)) else 0) =
    ∑ v ∈ Icc 1 (N/r), if (v:ZMod l) = b*z then f (r*v) * conj (g (r*(v+z))) else 0 := by
  let F (n : ℕ) := if (n:ZMod l) = (r:ZMod l)*(b*z) then f n*conj (g (n+r*z)) else 0
  have he (n : ℕ) : (if r ∣ n ∧ (n:ZMod l) = (r:ZMod l)*(b*z) then
      f n * conj (g (n + r*z)) else 0) = (if r ∣ n then F n else 0) := by
    by_cases h : r ∣ n <;> simp [h,F]
  simp_rw [he]
  rw [sum_multiples N r hr F]
  apply sum_congr rfl
  intro v _
  have hunit := (ZMod.isUnit_iff_coprime r l).mpr hc
  simp only [F, Nat.cast_mul, hunit.mul_right_inj, Nat.mul_add]

/-- The shift-dependent progression `v ≡ bz mod l` costs a single factor `l`
when the estimate on each fixed progression is uniform for subsets of the shifts. -/
theorem moving_progression_bound {l : ℕ} [NeZero l] (b : ZMod l)
    (Y : ℕ) (s : Finset ℕ) (a f g : ℕ → ℂ) (E : ℝ)
    (hb : ∀ t ⊆ s, ∀ c : ZMod l, ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ t, a z *
      (if (v:ZMod l)=c then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ E) :
    ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, a z *
      (if (v:ZMod l)=b*z then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ (l:ℝ)*E := by
  classical
  let term (z : ℕ) (c : ZMod l) :=
    ∑ v ∈ Icc 1 Y, a z*(if (v:ZMod l)=c then f v else 0)*conj (g (v+z))
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply split_shift_residues s (fun z => term z (b*z)*(Y:ℂ)⁻¹) E
  intro k
  let t := s.filter (fun z : ℕ => (z:ZMod l)=k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b*z) = term z (b*k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b*z))*(Y:ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht := hb t (filter_subset ..) (b*k)
  rwa [sum_comm, div_eq_mul_inv] at ht

/-- Quantitative bound for the original moving congruence of the partial
divisibility expansion, with its explicit dependence on the growing modulus. -/
theorem mrt_rough_shift_moving_correlation (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ),
      let L := graphScale κ X
      w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| → |α| ≤ 1/2 →
      sqrt X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      f 1 = 1 → (∀ a b : ℕ, 0<a → 0<b → a.Coprime b → f (a*b) = f a*f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
         (if (v:ZMod l) = b*z then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ (l:ℝ)*(K*L^(-(21:ℝ)/20)) := by
  obtain ⟨K,hK,hs⟩ := mrt_rough_shift_correlation hM hV hP hMRT hκ hκ'
  refine ⟨K,hK,?_⟩
  filter_upwards [hs] with X h
  intro w α Y D s l _ b a f g L hw hα hα' hY hY' hD hD' hz hrough ha hf hg hf1 hm hfp
  apply moving_progression_bound
  intro t ht c
  exact h w α Y D t l c a f g hw hα hα' hY hY' hD hD' (ht.trans hz)
    (fun z hzt => hrough z (ht hzt)) (fun z hzt => ha z (ht hzt)) hf hg hf1 hm hfp

/-- The raw centered sum for a fixed padding and tuple is exactly the sum of its
dilated prefix correlations. This equality precedes the noncoprime error estimate. -/
theorem raw_centered_prefix {l : ℕ} [NeZero l] (q N : ℕ) (P : Finset ℕ) (b : ZMod l)
    (hq : 0 < q) (hp : ∀ p ∈ P, p.Prime) (hc : q.Coprime (∏ p ∈ P,p))
    (hl : (q*(∏ p ∈ P,p)).Coprime l) (f g : ℕ → ℂ) :
    let d := ∏ p ∈ P,p
    (∑ n ∈ Icc 1 N, (∏ p ∈ P, ((if p ∣ n then (1:ℂ) else 0)-(p:ℂ)⁻¹)) *
      (if q ∣ n ∧ (n:ZMod l)=b*((q*d:ℕ):ZMod l)
        then f n*conj (g (n+q*d)) else 0)) =
    ∑ t ∈ P.powerset, let z := ∏ p ∈ t,p
      let r := q*(∏ p ∈ P \ t,p)
      ((-1:ℂ)^t.card*(z:ℂ)⁻¹) * ∑ v ∈ Icc 1 (N/r),
        if (v:ZMod l) = b*z then f (r*v)*conj (g (r*(v+z))) else 0 := by
  dsimp only
  simp_rw [centered_divisibility_expansion P hp, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  let z := ∏ p ∈ t,p
  let d' := ∏ p ∈ P \ t,p
  let r := q*d'
  have hprod : d'*z = ∏ p ∈ P,p := prod_sdiff (mem_powerset.mp ht)
  have hq' : q.Coprime d' := hc.of_dvd_right (hprod ▸ dvd_mul_right ..)
  have hr' : r.Coprime l := hl.of_dvd_left (by
    change q*d' ∣ q*∏ p ∈ P,p
    rw [← hprod,mul_assoc q d' z |>.symm]
    exact dvd_mul_right ..)
  have hpos : 0 < r := Nat.mul_pos hq (Finset.prod_pos fun p hh => (hp p (mem_sdiff.mp hh).1).pos)
  have heq : q*(∏ p ∈ P,p) = r*z := by rw [← hprod]; exact (Nat.mul_assoc q d' z).symm
  have hcast : b*((q*(∏ p ∈ P,p):ℕ):ZMod l) = (r:ZMod l)*(b*z) := by rw [heq,Nat.cast_mul]; ring
  have hdiv (n) : r∣n ↔ q∣n ∧ d'∣n :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hq'.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [← centering_dilation r z N b hpos hr' f g, mul_sum]
  apply sum_congr rfl
  intro n _
  change (-1:ℂ)^t.card*(if d'∣n then 1 else 0)*(z:ℂ)⁻¹* _ = _
  rw [hcast,heq]
  by_cases hq : q ∣ n <;> by_cases hd : d' ∣ n <;>
    by_cases hv : (n:ZMod l)=(r:ZMod l)*(b*z) <;> simp [hdiv,hq,hd,hv]
  exact Or.inl (by simp [z])

end

end AllScalesEPSElliott.HighFrequency
