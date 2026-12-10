import AllScalesEPSElliott.LowFrequency.TauArithmeticModelMomentLocal
import AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionPrimeSums

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Filter Real
open scoped Classical

noncomputable section

private theorem prime_log_harmonic (hθ : ModFiveThetaInput) :
    ∃ K > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∑ p ∈ Nat.primesLE w, log p/p ≤ K*log w := by
  obtain ⟨a,ha,hest⟩ := ((eventually_ge_atTop (1:ℝ)).and (modFive_interval_log_weight hθ)).exists
  let S := ∑ p ∈ primesTo a, log p/p
  have hS : 0 ≤ S := sum_nonneg (fun p hp => div_nonneg (log_nonneg
    (by exact_mod_cast Nat.one_le_of_lt (Nat.one_lt_of_mem_primesLE hp))) (Nat.cast_nonneg _))
  refine ⟨S+3,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop a,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with w hw hlog
  let B (b : Bool) := modFiveInterval b a w
  have hb (b : Bool) := (abs_le.mp (hest w hw b)).2
  have hsub : w.primesLE ⊆ (primesTo a ∪ B true) ∪ B false := by
    intro p hp
    obtain ⟨hpw,hp'⟩ := Nat.mem_primesLE.mp hp
    by_cases hpa : p ≤ ⌊a⌋₊
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpa,hp'⟩))
    have hI : p ∈ Ioc ⌊a⌋₊ ⌊(w:ℝ)⌋₊ := mem_Ioc.mpr ⟨lt_of_not_ge hpa, by simpa only [Nat.floor_natCast] using hpw⟩
    by_cases hmod : p%5=1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hI,hp',by simp [hmod]⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hI,hp',by simp [hmod]⟩)
  have hn (p : ℕ) : 0 ≤ log p/p := by
    by_cases hp : p=0
    · simp [hp]
    · exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)) (Nat.cast_nonneg _)
  have h₀ := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p/p) hsub (fun p _ _ => hn p)
  have subadd (s t : Finset ℕ) : (∑ p ∈ s ∪ t, log p/p) ≤ (∑ p ∈ s,log p/p)+(∑ p ∈ t,log p/p) := by
    rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg (fun p _ => hn p))
  have h₁ := subadd (primesTo a ∪ B true) (B false)
  have h₂ := subadd (primesTo a) (B true)
  have he := h₀.trans (h₁.trans (add_le_add_left h₂ _))
  change _ ≤ S + (∑ p ∈ B true,log p/p) + ∑ p ∈ B false,log p/p at he
  change 1 ≤ log (w:ℝ) at hlog
  have ht := hb true
  have hf := hb false
  norm_num at ht hf
  change _ ≤ S + (∑ p ∈ modFiveInterval true a w,log p/p) + ∑ p ∈ modFiveInterval false a w,log p/p at he
  linarith only [he,ht,hf,log_nonneg ha,hlog,mul_le_mul_of_nonneg_left hlog hS]

private theorem tilt_ratio {w p : ℝ} (hw : 2 ≤ log w) (hp : 2 ≤ p) (hwp : p ≤ w) :
    let b := p^(1/log w)
    p⁻¹*b ≤ 3/4 ∧ (1-p⁻¹)/(1-p⁻¹*b) ≤ exp (8*(log p/p)/log w) := by
  intro b
  have hp' : 1 ≤ p := by linarith only [hp]
  have hp0 := zero_lt_one.trans_le hp'
  have hw0 : 0 < log w := by linarith only [hw]
  have hlog := log_nonneg hp'
  have hu : log p/log w ≤ 1 := (div_le_one hw0).mpr (log_le_log hp0 hwp)
  have hl : 0 ≤ log p/log w := div_nonneg hlog hw0.le
  have hpow : b ≤ sqrt p := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hp' (one_div_le_one_div_of_le (by norm_num) hw)
  have hroot : (4/3:ℝ) ≤ sqrt p := le_sqrt_of_sq_le (by linarith only [hp])
  have hr : p⁻¹*b ≤ 3/4 := by
    rw [inv_mul_eq_div,div_le_iff₀ hp0]
    nlinarith only [hpow,mul_le_mul_of_nonneg_right hroot (sqrt_nonneg p),sq_sqrt hp0.le]
  refine ⟨hr,?_⟩
  have hb : b-1 ≤ 2*(log p/log w) := by
    have h := (le_abs_self _).trans (abs_exp_sub_one_le (x:=log p/log w) (by rwa [abs_of_nonneg hl]))
    rw [show b = exp (log p/log w) by dsimp [b]; rw [rpow_def_of_pos hp0]; congr 1; ring]
    simpa only [abs_of_nonneg hl] using h
  have hden : 0 < 1-p⁻¹*b := by linarith only [hr]
  have herr : p⁻¹*(b-1)/(1-p⁻¹*b) ≤ 8*(log p/p)/log w := by
    rw [div_le_iff₀ hden]
    have he := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp0.le)
    have hd := mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-p⁻¹*b by linarith only [hr])
      (show 0 ≤ 8*(log p/p)/log w by positivity)
    linarith only [he,hd,show 8*(log p/p)/log w*(1/4) = p⁻¹*(2*(log p/log w)) by ring]
  rw [show (1-p⁻¹)/(1-p⁻¹*b) = 1 + p⁻¹*(b-1)/(1-p⁻¹*b) by
    conv_lhs => rw [show 1-p⁻¹ = (1-p⁻¹*b)+p⁻¹*(b-1) by ring]
    rw [add_div,div_self hden.ne']]
  rw [add_comm]
  exact (add_le_add_left herr 1).trans (add_one_le_exp _)

/-- The exponential moment of either reconstructed smooth integer is uniformly bounded
at exponent 1/log w. Markov gives the unit coefficient of -log T/log w in the tail. -/
theorem tau_model_part_exponential_moment (hθ : ModFiveThetaInput) :
    ∃ K > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∀ right : Bool,
      let μ := independentJumpLaw .total (fun p : w.primesLE => (p:ℕ))
      let f (x : w.primesLE → ℤ) := (tauModelPart w right x:ℝ)^(1/log w)
      Integrable f μ ∧ (∫ x, f x ∂μ) ≤ exp K ∧ ∀ T : ℝ, 0 < T →
        μ.real {x | T < (tauModelPart w right x:ℝ)} ≤ exp (K-log T/log w) := by
  obtain ⟨D,hD,hpr⟩ := prime_log_harmonic hθ
  refine ⟨8*D,by positivity,?_⟩
  filter_upwards [hpr,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ)]
    with w hw hlog right μ f
  change 2 ≤ log (w:ℝ) at hlog
  have hl : 0 < log (w:ℝ) := by linarith only [hlog]
  let σ := 1/log (w:ℝ)
  let b (p : w.primesLE) := ((p:ℕ):ℝ)^σ
  let r (p : w.primesLE) := ((p:ℕ):ℝ)⁻¹
  let factor (p : w.primesLE) := (1-r p)/(1-r p*b p)
  have hfac (p : w.primesLE) := tilt_ratio (p:=((p:ℕ):ℝ)) hlog
    (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2) (by exact_mod_cast (Nat.mem_primesLE.mp p.2).1)
  have hp (p : w.primesLE) : r p*b p < 1 := (hfac p).1.trans_lt (by norm_num)
  have hfactor (p : w.primesLE) : 0 < factor p := div_pos
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE p.2))) (sub_pos.mpr (hp p))
  have probs (p : w.primesLE) : IsProbabilityMeasure (jumpLaw .total (r p)) :=
    jumpLaw_isProbability _ (by dsimp [r]; positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  have he (x : w.primesLE → ℤ) : f x = ∏ p, b p ^ tauModelVal right (x p) := by
    dsimp only [f,tauModelPart,b,σ]
    push_cast
    rw [← finsetProd_rpow _ _ (fun _ _ => by positivity)]
    apply prod_congr rfl
    intro p _
    exact (rpow_pow_comm (Nat.cast_nonneg _) _ _).symm
  have hI : (∫ x, f x ∂μ) = ∏ p, factor p := by
    simp_rw [he]
    rw [show μ=Measure.pi (fun p : w.primesLE => jumpLaw .total (r p)) from rfl,
      integral_fintype_prod_eq_prod (fun p : w.primesLE => fun k : ℤ => b p ^ tauModelVal right k)]
    apply prod_congr rfl
    intro p _
    exact tau_model_geometric_moment (Nat.prime_of_mem_primesLE p.2) (rpow_nonneg (Nat.cast_nonneg _) _) (hp p) right
  have hint : Integrable f μ := .of_integral_ne_zero (hI ▸ (prod_pos (fun p _ => hfactor p)).ne')
  have hb : (∫ x, f x ∂μ) ≤ exp (8*D) := by
    rw [hI]
    apply (Finset.prod_le_prod₀ (g:=fun p : w.primesLE => exp (8*(log (p:ℕ)/(p:ℕ))/log w)) (s:=univ) (fun p _ => (hfactor p).le) (fun p _ => (hfac p).2)).trans
    rw [← exp_sum]
    have heq : (∑ p : w.primesLE, 8*(log (p:ℕ)/(p:ℕ))/log w) =
        (8*(∑ p ∈ w.primesLE, log p/p))/log w := by
      rw [← sum_div,← mul_sum, sum_coe_sort w.primesLE (fun p => log p/p)]
    rw [heq,exp_le_exp,div_le_iff₀ hl]
    linarith only [hw]
  refine ⟨hint,hb,?_⟩
  intro T hT
  let g := T^σ
  have hg : 0 < g := rpow_pos_of_pos hT _
  have H := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=f) (.of_forall (fun _ => rpow_nonneg (Nat.cast_nonneg _) _)) hint g
  have hsub : {x | T < (tauModelPart w right x:ℝ)} ⊆ {x | g ≤ f x} :=
    fun _ hx => rpow_le_rpow hT.le hx.le (one_div_pos.mpr hl).le
  have H' := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hg.le).trans (H.trans hb)
  rw [show g = exp (log T/log w) by dsimp [g,σ]; rw [rpow_def_of_pos hT]; congr 1; ring] at H'
  rw [exp_sub]
  apply (le_div_iff₀ (exp_pos _)).mpr
  simpa only [mul_comm] using H'

end
end AllScalesEPSElliott
