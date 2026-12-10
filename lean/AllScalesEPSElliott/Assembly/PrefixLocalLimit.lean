import AllScalesEPSElliott.Assembly.EmpiricalDyadicLLT
import AllScalesEPSElliott.Assembly.GaussianPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open Filter Finset Real
noncomputable section

/-- Count integer dyadic shifts of any arithmetic function. -/
def integerDyadicDiffCount (N : ℕ) (f : ℕ → ℕ) (m : ℤ) : ℕ :=
  ((Ico N (2*N)).filter fun n => (f (n+1):ℤ) - f n = m).card

private theorem dyadic_rounding {x : ℝ} (hx : 1 ≤ x) (f : ℕ → ℕ) (m : ℤ) :
    |(dyadicDiffCount f m x:ℝ) - integerDyadicDiffCount ⌈x⌉₊ f m| ≤ 1 := by
  let N := ⌈x⌉₊
  let A := ((Icc 1 ⌊2*x⌋₊).filter fun (n : ℕ) =>
    x ≤ n ∧ (n:ℝ) < 2*x ∧ (f (n+1):ℤ)-f n = m)
  let B := (Ico N (2*N)).filter fun n => (f (n+1):ℤ)-f n = m
  have hxN : x ≤ (N:ℝ) := Nat.le_ceil _
  have hN : (N:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
  have hsub : A ⊆ B := by
    intro n hn
    obtain ⟨_,hx',h₂,hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hx', by exact_mod_cast (show (n:ℝ)<2*N by linarith)⟩,hm⟩
  have hmissing : B \ A ⊆ {2*N-1} := by
    intro n hn
    obtain ⟨hB,hA⟩ := mem_sdiff.mp hn
    obtain ⟨hi,hm⟩ := mem_filter.mp hB
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    have hxn := hxN.trans (Nat.cast_le.mpr hlo)
    have hn : 2*x ≤ n := le_of_not_gt fun hh => hA (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by exact_mod_cast hx.trans hxn, Nat.le_floor hh.le⟩, hxn,hh,hm⟩)
    have htail : 2*N < n+2 := by exact_mod_cast (show 2*(N:ℝ)<n+2 by linarith)
    exact mem_singleton.mpr (by omega)
  have hh := card_le_card hmissing
  rw [card_sdiff_of_subset hsub, card_singleton] at hh
  change |(A.card:ℝ) - B.card| ≤ 1
  rw [abs_sub_comm, ← Nat.cast_sub (card_le_card hsub), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hh

private theorem gaussian_bdd {U : ℝ} (hU : 1 ≤ U) (m : ℤ) :
    |gaussianDensity U m| ≤ 1 := by
  have hd : 1 ≤ √(π*U) := Real.one_le_sqrt.mpr ((one_mul (1:ℝ)) ▸ mul_le_mul (by linarith [pi_gt_three] : 1 ≤ π) hU zero_le_one pi_pos.le)
  have hnum : exp (-((m:ℝ)^2)/(4*U)) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [gaussianDensity, latticeGaussianMass, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

private theorem upper_scale {X : ℝ} (hX : 16 ≤ X) : log (log X) ≤ 2*√X := by
  have hpos : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hpos)
  rw [log_sqrt hpos.le] at h
  linarith only [h, log_le_sub_one_of_pos hlog]

private theorem gaussian_comparison {X N : ℝ} (hX : 16 ≤ X)
    (hU : 2*log 4 ≤ log (log X)) (hN : √X/2 ≤ N) (hnX : N ≤ X) (m : ℤ) :
    |gaussianDensity (log (log N)) m - gaussianDensity (log (log X)) m| ≤
      12*log 4 / (√(log (log X)))^3 := by
  let U := log (log X)
  let V := log (log N)
  have hroot : 4 ≤ √X := by
    exact (show (4:ℝ) = √16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]).le.trans (Real.sqrt_le_sqrt hX)
  have hpos : 0 < log (√X/2) := log_pos (by linarith)
  have hposN : 0 < log N := log_pos (by linarith)
  have hxle : √X/2 ≤ X/2 := by nlinarith only [sq_sqrt (show 0 ≤ X by linarith),sq_nonneg (√X-1),hX]
  have hl := (dyadic_loglog_variation hX ⟨le_rfl,hxle⟩).1.trans
    (log_le_log hpos (log_le_log (by linarith) hN))
  have hh := log_le_log hposN (log_le_log (by linarith : 0 < N) hnX)
  change U-log 4 ≤ V at hl
  change V ≤ U at hh
  change 2*log 4 ≤ U at hU
  have h4 := log_pos (by norm_num : (1:ℝ)<4)
  have hu : 0 < U := by linarith
  apply (gaussian_variance_error hu (by linarith only [hl,hU] : U/2 ≤ V) m).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  gcongr
  linarith only [hl]

/-- Uniform dyadic-to-prefix transfer for a family of arithmetic functions with
Gaussian main terms scaled by constants in the unit interval. -/
theorem prefix_family_of_dyadic_gaussian {ι : Type*} (f : ι → ℕ → ℕ) (m : ι → ℤ) (d : ι → ℝ)
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i ≤ 1)
    (hd : ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ i,
      let u := log (log N)
      |(integerDyadicDiffCount N (f i) (m i):ℝ)/N - d i*latticeGaussianMass u (m i)| ≤ C/u^(5/8:ℝ)) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ i, let u := log (log X)
      |(countDiff (f i) X (m i):ℝ)/X - d i*gaussianDensity u (m i)| ≤ K/u^(5/8:ℝ) := by
  obtain ⟨C,hC,hN⟩ := hd
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hN
  let D := 8+4*C+24*log 4
  have hlog4 := log_pos (by norm_num : (1:ℝ)<4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D+6,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (max 2 (2*log 4)),
    (tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)).eventually_ge_atTop (N₀:ℝ)]
    with X hX hU₀ hcut i
  let U := log (log X)
  let P := U^(5/8:ℝ)
  change max 2 (2*log 4) ≤ U at hU₀
  have hU := (le_max_left ..).trans hU₀
  have hU' := (le_max_right ..).trans hU₀
  have hP : 0 < P := rpow_pos_of_pos (by linarith only [hU]) _
  have hPu : P ≤ U := rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hXpos : 0 < X := by linarith
  have hpX : P ≤ 2*√X := hPu.trans (upper_scale hX)
  let density (t : ℝ) := d i * gaussianDensity t (m i)
  have hG : |density U| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hd₀ i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd₁ i)).trans
      (gaussian_bdd (show 1 ≤ U by linarith) (m i))
  have hblock (x : ℝ) (hx : x ∈ Set.Icc (√X/2) (X/2)) :
      |(dyadicDiffCount (f i) (m i) x:ℝ)-x*density U| ≤ x*(D/P) := by
    let N := ⌈x⌉₊
    let V := log (log N)
    have hx1 : 1 ≤ x := by nlinarith only [hx.1, Real.sq_sqrt hXpos.le, hX, Real.sqrt_nonneg X]
    have hxn : x ≤ (N:ℝ) := Nat.le_ceil _
    have hn : (N:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
    have hn0 : 0 < (N:ℝ) := by linarith
    have hnX : (N:ℝ) ≤ X := by linarith [hx.2]
    have hNd : N₀ ≤ N := by exact_mod_cast (le_trans hcut (hx.1.trans hxn))
    have hs := hN₀ N hNd i
    change |(integerDyadicDiffCount N (f i) (m i):ℝ)/N-density V| ≤ C/(V^(5/8:ℝ)) at hs
    have hUlow := (dyadic_loglog_variation hX hx).1.trans
      (log_le_log (log_pos (by nlinarith only [hX, hx.1, sq_sqrt hXpos.le, sqrt_nonneg X] : 1 < x))
        (log_le_log (by linarith) hxn))
    change U-log 4 ≤ V at hUlow
    have hV : 1 ≤ V := by linarith
    have hVpow : P ≤ 2*V^(5/8:ℝ) := calc
      _ ≤ (2*V)^(5/8:ℝ) := rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := by rw [mul_rpow (by norm_num) (by linarith)]; gcongr; exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hsig : P ≤ (√U)^3 := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast (by linarith : 0 ≤ U)]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hdif : |density V - density U| ≤ 12*log 4 / (√U)^3 := by
      change |d i * _ - d i * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hd₀ i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd₁ i)).trans
        (gaussian_comparison hX hU' (hx.1.trans hxn) hnX (m i))
    have hS : |(integerDyadicDiffCount N (f i) (m i):ℝ)/N-density U| ≤
        (2*C+12*log 4)/P := by
      apply (abs_sub_le _ (density V) _).trans ((add_le_add hs
        hdif).trans _)
      rw [add_div]
      exact add_le_add ((div_le_div_iff₀ (rpow_pos_of_pos (by linarith) _) hP).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hVpow hC.le])) (div_le_div_of_nonneg_left
          (by positivity) hP hsig)
    have he := abs_sub_le (dyadicDiffCount (f i) (m i) x:ℝ) (integerDyadicDiffCount N (f i) (m i))
      (x*density U)
    have hb := abs_sub_le (integerDyadicDiffCount N (f i) (m i):ℝ) ((N:ℝ)*density U) (x*density U)
    have hround := dyadic_rounding hx1 (f i) (m i)
    have hS' := mul_le_mul_of_nonneg_left hS hn0.le
    rw [← abs_of_nonneg hn0.le, ← abs_mul] at hS'
    simp only [abs_of_nonneg hn0.le, mul_sub, mul_div_cancel₀ _ hn0.ne'] at hS'
    have hG' : |(N:ℝ)*density U-x*density U| ≤ 1 := by
      rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxn)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hxn) hG).trans (by linarith)
    apply (he.trans (add_le_add hround (hb.trans (add_le_add hS' hG')))).trans
    rw [mul_div_assoc', ← add_assoc, add_comm 1, ← mul_div_assoc]
    dsimp [D]
    field_simp
    nlinarith only [hpX,hx.1, hC, hlog4, mul_le_mul_of_nonneg_right
      (show (N:ℝ) ≤ 2*x by linarith) (show 0 ≤ 2*C+12*log 4 by positivity)]
  have h := countDiff_of_dyadic (by linarith only [hX]) (div_nonneg hD hP.le) (f i) (m i) hblock
  change |(countDiff (f i) X (m i):ℝ)/X - density U| ≤ (D+6)/P
  rw [← mul_div_cancel_right₀ (density U) hXpos.ne', ← sub_div, abs_div, abs_of_pos hXpos]
  rw [mul_comm (density U) X]
  apply (div_le_iff₀ hXpos).mpr (h.trans _)
  field_simp
  have hroot := sqrt_nonneg X
  have hroot1 := Real.one_le_sqrt.mpr (show 1 ≤ X by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hG hroot, mul_le_mul_of_nonneg_right
    hpX (mul_nonneg hroot (by positivity : 0 ≤ 1+|density U|)),
    hroot1, hpX, hX, sq_sqrt hXpos.le, mul_le_mul_of_nonneg_right hG hXpos.le]
/-- Simultaneous transfer for both prime-counting modes and all shifts. -/
theorem prefix_llt_of_dyadic (hd :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ (mode : PrimeCountMode) (m : ℤ),
      let u := log (log N)
      |(dyadicDifferenceCount N mode m:ℝ)/N - latticeGaussianMass u m| ≤ C/u^(5/8:ℝ)) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (mode : PrimeCountMode) (m : ℤ),
      let u := log (log X)
      |(countDiff (modeCount mode) X m:ℝ)/X - gaussianDensity u m| ≤ K/u^(5/8:ℝ) := by
  obtain ⟨C,hC,H⟩ := hd
  have H' : ∀ᶠ N : ℕ in atTop, ∀ i : PrimeCountMode × ℤ, let u := log (log N)
      |(integerDyadicDiffCount N (modeCount i.1) i.2:ℝ)/N -
        1*latticeGaussianMass u i.2| ≤ C/u^(5/8:ℝ) := by
    filter_upwards [H] with N hN i
    have he : integerDyadicDiffCount N (modeCount i.1) i.2 = dyadicDifferenceCount N i.1 i.2 := by
      apply congrArg Finset.card
      ext n
      exact ⟨fun hn => mem_filter.mpr (mem_filter.mp hn), fun hn => mem_filter.mpr (mem_filter.mp hn)⟩
    simpa only [one_mul,he] using hN i.1 i.2
  obtain ⟨K,hK,hp⟩ := prefix_family_of_dyadic_gaussian (fun i : PrimeCountMode × ℤ => modeCount i.1)
    Prod.snd (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) ⟨C,hC,H'⟩
  refine ⟨K,hK,hp.mono fun X hX mode m => ?_⟩
  simpa only [one_mul] using hX (mode,m)

/-- The all-real-prefix LLT reduces to one remaining high-frequency bound
for the original, unaveraged arithmetic correlation. -/
theorem prefix_llt_of_high_frequency (hF : FundamentalSieveLemmaInput)
    (hT : SmoothNumberTailInput) (hM : MertensInput)
    (hhigh : ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N)
      ∀ (mode : PrimeCountMode) (a : ℝ), 1/U^(1/4:ℝ) ≤ |a| → |a| ≤ 1/2 →
        ‖dyadicPhaseCorrelation N mode a‖ ≤ B*exp (-c*sqrt U)) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (mode : PrimeCountMode) (m : ℤ),
      let U := log (log X)
      |(countDiff (modeCount mode) X m:ℝ)/X - gaussianDensity U m| ≤ K/U^(5/8:ℝ) :=
  prefix_llt_of_dyadic (dyadic_llt_of_high_frequency hF hT hM hhigh)

end
end AllScalesEPSElliott
