import AllScalesEPSElliott.LowFrequency.TauArithmeticModelMomentLocal
import AllScalesEPSElliott.LowFrequency.SmoothDeletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset MeasureTheory Filter Real ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma

noncomputable section

private theorem tau_product (w : ℕ) (right : Bool) (x : w.primesLE → ℤ) :
    tau (tauModelPart w right x) = ∏ p, (tauModelVal right (x p)+1) := by
  rw [tau,← sigma_zero_apply,tauModelPart]
  rw [IsMultiplicative.map_prod _ (isMultiplicative_sigma (k:=0))]
  · exact prod_congr rfl fun p _ => sigma_zero_apply_prime_pow (Nat.prime_of_mem_primesLE p.2)
  · intro i _ j _ hij
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE i.2) (Nat.prime_of_mem_primesLE j.2)).mpr
      (fun he => hij (Subtype.ext he))

private theorem val_mean {p : ℕ} (hp : p.Prime) (right : Bool) :
    (∫ k, (tauModelVal right k : ℝ) ∂jumpLaw .total (p:ℝ)⁻¹) = (p:ℝ)⁻¹/(1-(p:ℝ)⁻¹) := by
  let r := (p:ℝ)⁻¹
  let μ := jumpLaw .total r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr2 : r ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  let F (k : ℤ) := μ.real {k} * (tauModelVal right k:ℝ)
  have hex : (∫ k, (tauModelVal right k:ℝ) ∂μ) = ∑' k, F k := by
    rw [show μ=Measure.sum (fun k : ℤ => ENNReal.ofReal (jumpMass .total r k) • Measure.dirac k) from rfl,
      integral_sum_dirac (by simp)]
    apply tsum_congr
    intro k
    have H : μ.real {k} = jumpMass .total r k := jumpLaw_singleton _ hr hr2 k
    have hnn : 0 ≤ jumpMass .total r k := H ▸ measureReal_nonneg
    simp [F,H,ENNReal.toReal_ofReal hnn]
  have hterm (n : ℕ) : μ.real {((n:ℕ):ℤ)}*(n:ℝ) = (1-r)*((n:ℝ)*r^n) := by
    by_cases hn : n = 0
    · simp [hn]
    change (jumpLaw .total (p:ℝ)⁻¹).real {_} * _ = _
    rw [prime_jump_cardinality_law .total p hp,ite_eq_right (by exact_mod_cast hn),Int.natAbs_natCast]
    ring
  have hmean : HasSum (fun n : ℕ => μ.real {(n:ℤ)}*(n:ℝ)) (r/(1-r)) := by
    simp only [hterm]
    convert (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr')).mul_left (1-r) using 1
    field_simp
  have hs (k : ℤ) : μ.real {-k} = μ.real {k} := by simp only [μ,jumpLaw_singleton _ hr hr2,jumpMass_neg]
  have hpos : HasSum (fun n : ℕ => F n) (if right then r/(1-r) else 0) := by
    cases right <;> simp only [F,tauModelVal,Bool.false_eq_true,ite_false,ite_true,Int.toNat_natCast,
      Int.toNat_neg_natCast,Nat.cast_zero,mul_zero]
    · exact hasSum_zero
    · exact hmean
  have hneg : HasSum (fun n : ℕ => F (-n)) (if right then 0 else r/(1-r)) := by
    cases right <;> simp only [F,tauModelVal,Bool.false_eq_true,ite_false,ite_true,Int.toNat_natCast,
      Int.toNat_neg_natCast,neg_neg,Nat.cast_zero,mul_zero,hs]
    · exact hmean
    · exact hasSum_zero
  rw [hex,(hpos.of_nat_of_neg (f:=F) hneg).tsum_eq]
  cases right <;> simp [F,tauModelVal,r]

/-- Divisor-count first moment and its Markov tail for each member of the independent
pair. Its Euler product coincides with the reciprocal Mertens product. -/
theorem tau_model_part_divisor_moment (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ w : ℕ in atTop, ∀ right : Bool,
      let μ := independentJumpLaw .total (fun p : w.primesLE => (p:ℕ))
      let f (x : w.primesLE → ℤ) := (tau (tauModelPart w right x):ℝ)
      Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C*log w ∧ ∀ H : ℝ, 0 < H →
        μ.real {x | H < f x} ≤ C*log w/H := by
  obtain ⟨C,hC,HM⟩ := smooth_euler_product_le hM
  refine ⟨C,hC,HM.mono ?_⟩
  intro w hw right μ f
  let r (p : w.primesLE) := ((p:ℕ):ℝ)⁻¹
  have hr₀ (p : w.primesLE) : 0 < r p := by dsimp [r]; positivity [Nat.prime_of_mem_primesLE p.2 |>.pos]
  have hr₁ (p : w.primesLE) : r p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE p.2)
  have hprob (p : w.primesLE) : IsProbabilityMeasure (jumpLaw .total (r p)) :=
    jumpLaw_isProbability _ (hr₀ p).le (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  have : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  let F (p : w.primesLE) (k : ℤ) : ℝ := tauModelVal right k + 1
  have hlocal (p : w.primesLE) : (∫ k, F p k ∂jumpLaw .total (r p)) = (1-r p)⁻¹ := by
    have hd := val_mean (Nat.prime_of_mem_primesLE p.2) right
    change (∫ k, (tauModelVal right k:ℝ) ∂jumpLaw .total (r p)) = r p/(1-r p) at hd
    have hi : Integrable (fun k => (tauModelVal right k:ℝ)) (jumpLaw .total (r p)) :=
      .of_integral_ne_zero (hd ▸ (div_pos (hr₀ p) (sub_pos.mpr (hr₁ p))).ne')
    dsimp only [F]
    rw [integral_add hi (integrable_const _),hd,integral_const,probReal_univ,one_smul]
    field_simp [(sub_pos.mpr (hr₁ p)).ne']
    ring
  have he (x : w.primesLE → ℤ) : f x = ∏ p,F p (x p) := by
    dsimp only [f,F]
    rw [tau_product]
    push_cast
    rfl
  have hI : (∫ x, f x ∂μ) = ∏ p : w.primesLE, (1-r p)⁻¹ := by
    simp_rw [he]
    rw [show μ=Measure.pi (fun p : w.primesLE => jumpLaw .total (r p)) from rfl, integral_fintype_prod_eq_prod F]
    exact prod_congr rfl fun p _ => hlocal p
  have hint : Integrable f μ := .of_integral_ne_zero (hI ▸ (prod_pos
    (fun p _ => inv_pos.mpr (sub_pos.mpr (hr₁ p)))).ne')
  have hb : (∫ x, f x ∂μ) ≤ C*log w := by
    rw [hI,prod_coe_sort w.primesLE (fun p => (1-(p:ℝ)⁻¹)⁻¹)]
    exact hw
  refine ⟨hint,hb,?_⟩
  intro H hH
  have h := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=f) (.of_forall (fun _ => Nat.cast_nonneg _)) hint H
  apply (le_div_iff₀ hH).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (show {x | H < f x} ⊆ {x | H ≤ f x} from
    fun x hx => (show H < f x from hx).le)) hH.le).trans (h.trans hb)

end
end AllScalesEPSElliott
