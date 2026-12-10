import AllScalesEPSElliott.LowFrequency.SmoothPairAggregation
import AllScalesEPSElliott.LowFrequency.SmoothDeletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott

open MeasureTheory Finset Real
noncomputable section

/-- The probability of the unrepresented model atoms follows from the total
empirical mass retained and the discrepancy on represented atoms. -/
private theorem finite_test_transfer {α β γ : Type*} [DecidableEq β] [MeasurableSpace γ]
    [Countable γ] [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ]
    (I : Finset α) (S : Finset β) (g : α → β) (e : β → γ) (hinj : Set.InjOn e S)
    (F : γ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ n ∈ I, F (e (g n))) - (I.card : ℂ) * ∫ x, F x ∂μ‖ ≤
      2*B * (((I.filter (fun n ↦ g n ∉ S)).card : ℝ) +
        ∑ d ∈ S, |((I.filter (fun n ↦ g n = d)).card : ℝ) - I.card * μ.real {e d}|) := by
  classical
  let count (d : β) := ((I.filter (fun n ↦ g n = d)).card : ℝ)
  let A := I.filter (fun n ↦ g n ∈ S)
  let U := I.filter (fun n ↦ g n ∉ S)
  let N : ℝ := I.card
  let T := S.image e
  let D := ∑ d ∈ S, |count d - N*μ.real {e d}|
  have hT : MeasurableSet (T : Set γ) := T.measurableSet
  have hFi : Integrable F μ := .of_bound (measurable_of_countable _).aestronglyMeasurable B
    (.of_forall hF)
  have hcard : (A.card : ℝ) + U.card = N := by
    dsimp only [A,U,N]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun n ↦ g n ∈ S)
  have hsumcount : ∑ d ∈ S, count d = A.card := by
    dsimp only [count,A]
    exact_mod_cast (sum_card_fiberwise_eq_card_filter I S g)
  have hmass : ∑ d ∈ S, μ.real {e d} = μ.real T := by
    rw [← sum_image (f := fun x ↦ μ.real {x}) hinj, sum_measureReal_singleton]
  have hcomp : N*μ.real (T:Set γ)ᶜ ≤ U.card + D := by
    rw [measureReal_compl hT, probReal_univ]
    have HD := abs_sum_le_sum_abs (fun d ↦ count d - N*μ.real {e d}) S
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hsumcount] at HD
    change |_ - _| ≤ D at HD
    linarith only [le_abs_self ((A.card:ℝ)-N*μ.real T),HD,hcard]
  have hret : ∑ n ∈ A, F (e (g n)) = ∑ d ∈ S, (count d : ℂ) * F (e d) := by
    rw [← sum_fiberwise_eq_sum_filter' I S g (fun d ↦ F (e d))]
    simp [count]
  have hmodel : (∫ x in (T : Set γ), F x ∂μ) = ∑ d ∈ S, (μ.real {e d} : ℂ)*F (e d) := by
    rw [setIntegral_finset T hFi.integrableOn]
    simpa [Complex.real_smul, smul_eq_mul, T] using
      (sum_image (f := fun x ↦ (μ.real {x} : ℂ)*F x) hinj)
  have hdiff : ‖(∑ n ∈ A, F (e (g n))) - (N:ℂ)*∫ x in (T:Set γ), F x ∂μ‖ ≤ B*D := by
    rw [hret,hmodel,Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [show B*D = ∑ d ∈ S, |count d-N*μ.real {e d}| * B by dsimp [D]; rw [← Finset.sum_mul, mul_comm]]
    apply sum_le_sum
    intro d _
    rw [← mul_assoc, ← sub_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)
  have htail : ‖∑ n ∈ U, F (e (g n))‖ ≤ B*U.card := by
    apply (norm_sum_le _ _).trans
    simpa [mul_comm] using sum_le_sum (s:=U) (fun n _ ↦ hF (e (g n)))
  have hmtail : ‖(N:ℂ)*∫ x in (T:Set γ)ᶜ, F x ∂μ‖ ≤ B*(U.card+D) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have HB := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (T:Set γ)ᶜ) (fun x _ ↦ hF x)
    calc
      _ ≤ N*(B*μ.real (T:Set γ)ᶜ) := mul_le_mul_of_nonneg_left HB (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hcomp hB
  have hsplit : (∑ n ∈ I, F (e (g n))) = (∑ n ∈ A, F (e (g n))) + ∑ n ∈ U, F (e (g n)) :=
    (sum_filter_add_sum_filter_not I (fun n ↦ g n ∈ S) _).symm
  rw [hsplit, ← integral_add_compl hT hFi, mul_add]
  change ‖_ + _ - ((N:ℂ)*_+(N:ℂ)*_)‖ ≤ 2*B*(U.card+D)
  rw [show ∀ a b c d : ℂ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
  exact (norm_add_le ..).trans ((add_le_add hdiff ((norm_sub_le ..).trans (add_le_add htail hmtail))).trans_eq (by ring))

def dyadicSmoothPair (z n : ℕ) := (smoothPart z n, smoothPart z (n+1))

def smoothState (z : ℕ) (j : ℕ × ℕ) := (fun p : Nat.primesLE z ↦ pairValuation j.1 j.2 p)

theorem dyadicSmoothPair_admissible {z n : ℕ} (hn : 0 < n) : admissibleSmoothPair z (dyadicSmoothPair z n) := by
  have hs (m p : ℕ) (hp : p ∈ (smoothPart z m).primeFactors) : p ≤ z := by
    obtain ⟨q,hq,hd⟩ := ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff (S:=m.primeFactors.filter (· ≤ z)) (fun q ↦ q ^ m.factorization q)).mp
      (Nat.dvd_of_mem_primeFactors hp : p ∣ smoothPart z m)
    have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have heq := ((Nat.dvd_prime hqp).mp ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow hd)).resolve_left
      (Nat.prime_of_mem_primeFactors hp).ne_one
    exact heq ▸ (mem_filter.mp hq).2
  exact ⟨ne_zero_of_dvd_ne_zero hn.ne' (smoothPart_dvd z n),
    ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) (smoothPart_dvd z (n+1)),
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).coprime_dvd_left
      (smoothPart_dvd z n) |>.coprime_dvd_right (smoothPart_dvd z (n+1)), hs n, hs (n+1)⟩

/-- Dyadic transfer of bounded tests of the entire signed valuation vector.
Only one global exceptional set and the aggregated sieve discrepancy enter. -/
theorem smoothPair_dyadic_test_transfer (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ {N z : ℕ} {v : ℝ}, 1 < (N:ℝ) → 8 ≤ v → v ≤ log N/4 →
    2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) →
    ∀ (F : (Nat.primesLE z → ℤ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
      ‖(∑ n ∈ Ico N (2*N), F (smoothState z (dyadicSmoothPair z n))) -
        (N:ℂ)*∫ x, F x ∂(independentJumpLaw .total (fun p : Nat.primesLE z ↦ (p:ℕ)))‖ ≤
        B*K*N*exp (-c*v) := by
  classical
  obtain ⟨K₁,hK₁,hS⟩ := smoothPairSieve_truncated_l1 hF
  obtain ⟨K₂,hK₂,c,hc,hD⟩ := global_smooth_deletion hT
  refine ⟨2*(3*K₂+K₁), by positivity, min c 1, lt_min hc zero_lt_one, ?_⟩
  intro N z v hN hv hvN hz hzc F B hB htest
  let T := (N:ℝ)^(1/v:ℝ)
  let I := Ico N (2*N)
  let good := I.filter (fun n ↦ (smoothPart z n:ℝ) ≤ T ∧ (smoothPart z (n+1):ℝ) ≤ T)
  let S := good.image (dyadicSmoothPair z)
  have hN0 := zero_lt_one.trans hN
  have hn (n : ℕ) (hi : n ∈ I) : 0 < n := lt_of_lt_of_le (by exact_mod_cast hN0) (mem_Ico.mp hi).1
  have hs (d : ℕ × ℕ) (hd : d ∈ S) : admissibleSmoothPair z d ∧ (d.1:ℝ) ≤ T ∧ (d.2:ℝ) ≤ T := by
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hd
    obtain ⟨hi,hg⟩ := mem_filter.mp hn'
    exact ⟨dyadicSmoothPair_admissible (hn n hi),hg⟩
  have probs (i : Nat.primesLE z) : IsProbabilityMeasure (jumpLaw .total ((i:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE i.2))
  let μ := independentJumpLaw .total (fun p : Nat.primesLE z ↦ (p:ℕ))
  have : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  have H := finite_test_transfer μ I S (dyadicSmoothPair z) (smoothState z)
    (fun i hi j hj eq ↦ admissible_pairValuation_injective (hs i hi).1 (hs j hj).1 eq) F hB htest
  have hcard : I.card = N := by simp [I, Nat.card_Ico]; omega
  have hcnt (d : ℕ × ℕ) : (I.filter (fun n ↦ dyadicSmoothPair z n = d)).card =
      smoothPairDyadicCount N z d := by
    dsimp [I, smoothPairDyadicCount, dyadicSmoothPair]
    simp [Prod.ext_iff]
  simp only [hcard,hcnt] at H
  have htv := hS hv hvN hz hzc S hs
  have htpos : 0 < T := Real.rpow_pos_of_pos hN0 _
  have hv0 : 0 < v := by linarith
  have hzT : (z:ℝ) ≤ T := hzc.trans (rpow_le_rpow_of_exponent_le hN.le (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hv0) hv0]; nlinarith only [hv,sq_nonneg (v-1)]))
  have hTN : T ≤ N := by
    calc T ≤ (N:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hN.le ((div_le_one hv0).mpr (by linarith))
         _ = _ := rpow_one _
  have hdel := hD (2*N) z T hz hzT (by push_cast; linarith)
  have hbad : I.filter (fun n ↦ dyadicSmoothPair z n ∉ S) ⊆ smoothExceptional (2*N) z T := by
    intro n h
    obtain ⟨hi,hs'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn _ hi,(mem_Ico.mp hi).2.le⟩,?_⟩
    by_contra! h'
    exact hs' (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h'⟩))
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hl := log_le_log (by exact_mod_cast (show 0 < z by omega)) hzc
  rw [log_rpow hN0] at hl
  have hvlog : v ≤ log T/log z := by
    rw [le_div_iff₀ hlogz, show log T = (1/v)*log N from log_rpow hN0 _]
    calc v*log z ≤ v*((1/v^2)*log N) := mul_le_mul_of_nonneg_left hl hv0.le
         _ = _ := by field_simp
  have he : exp (-c*log T/log z) ≤ exp (-(min c 1)*v) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hvlog hc.le, mul_le_mul_of_nonneg_right (min_le_left c 1) hv0.le,
      show -c*log T/log z = -(c*(log T/log z)) by ring]
  have he' : exp (-v) ≤ exp (-(min c 1)*v) := by
    apply exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c 1) hv0.le]
  have hD' : ((I.filter (fun n ↦ dyadicSmoothPair z n ∉ S)).card : ℝ) ≤
      (3*K₂)*N*exp (-(min c 1)*v) := by
    apply (show ((I.filter (fun n ↦ dyadicSmoothPair z n ∉ S)).card:ℝ) ≤ _ from
      Nat.cast_le.mpr (card_le_card hbad)).trans (hdel.trans ?_)
    push_cast
    apply mul_le_mul _ he (exp_pos _).le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hN.le hK₂.le]
  apply H.trans
  change 2*B*(_+∑ d ∈ S, |(smoothPairDyadicCount N z d:ℝ)-N*smoothPairModelMass z d|) ≤ _
  have herr := htv.trans (mul_le_mul_of_nonneg_left he' (show 0 ≤ K₁*N by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add hD' herr) (by positivity : 0 ≤ 2*B)).trans_eq (by ring)

end
end AllScalesEPSElliott
