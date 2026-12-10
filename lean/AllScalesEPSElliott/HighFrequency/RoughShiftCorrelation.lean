import AllScalesEPSElliott.HighFrequency.RoughMean
import AllScalesEPSElliott.HighFrequency.RoughEnergyScales

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! The Fourier orthogonality and integral comparison follow the finite arguments of
`UniformDyadicChowla.Spectral.StridedRoughShifts` and `StridedRoughCorrelation`.
Here the two test functions can be different complex functions and the first can
contain a residue indicator. -/

namespace AllScalesEPSElliott.HighFrequency

open MeasureTheory ComplexConjugate
open scoped BigOperators

noncomputable section
local notation "Torus" => AddCircle (1 : ℝ)
local notation "circleHaar" => (@AddCircle.haarAddCircle 1 inferInstance)

private abbrev shortPolynomial (a : ℕ → ℂ) (D : ℕ) :=
  trigSum (Finset.Icc 1 D) (fun z => (z : ℤ)) a

private theorem shortPolynomial_parseval (a : ℕ → ℂ) (D : ℕ) :
    (∫ θ, ‖shortPolynomial a D θ‖ ^ 2 ∂circleHaar) = ∑ m ∈ Finset.Icc 1 D, ‖a m‖ ^ 2 := by
  let P := shortPolynomial a D
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ)
    Nat.cast_injective
  have hs := ho.inner_sum a a (Finset.Icc 1 D)
  have ht : ContinuousMap.toLp 2 circleHaar ℂ P =
      ∑ m ∈ Finset.Icc 1 D, a m • fourierLp 2 (m : ℤ) := by
    simp [P, trigSum, map_sum, map_smul, fourierLp]
  change (∫ θ, ‖P θ‖ ^ 2 ∂circleHaar) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp circleHaar, ht]
  exact hs.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem integrable_cont {f : Torus → ℝ} (h : Continuous f) : Integrable f circleHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The regular part uses the sum of the two Fourier energies.
On the exceptional part one power of the multiplier is absorbed directly in its fourth moment. -/
private theorem roughFourier_transfer {ι : Type*} (V : Finset ι)
    (B : C(Torus, ℂ)) (F G : ι → C(Torus, ℂ))
    {τ g k : ℝ} (hτ : 0 < τ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hG : ∀ i ∈ V, ∀ θ, ‖G i θ‖ ≤ g)
    (hF : ∀ θ, ∑ i ∈ V, ‖F i θ‖ ≤ k) :
    (∫ θ, ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * ‖G i θ‖) ∂circleHaar) ≤
      τ / 2 * (∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂circleHaar) + ∫ θ, ‖G i θ‖ ^ 2 ∂circleHaar)) +
        (g * k / τ ^ 3) * (∫ θ, ‖B θ‖ ^ 4 ∂circleHaar) := by
  let energy (θ : Torus) := ∑ i ∈ V, (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2)
  have henergy (θ) : 0 ≤ energy θ :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : (∫ θ, energy θ ∂circleHaar) =
      ∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂circleHaar) + ∫ θ, ‖G i θ‖ ^ 2 ∂circleHaar) := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => integrable_cont (by fun_prop))]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_add <;> apply integrable_cont <;> fun_prop
  rw [← he, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono
    · apply integrable_cont
      fun_prop
    · apply integrable_cont
      dsimp [energy]
      fun_prop
    intro θ
    by_cases hb : ‖B θ‖ ≤ τ
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ τ * (‖F i θ‖ * ‖G i θ‖) := by gcongr
        _ ≤ τ / 2 * (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2) := by
          nlinarith only [mul_nonneg hτ.le (sq_nonneg (‖F i θ‖ - ‖G i θ‖))]
    · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (henergy θ))
      have hsmall : ‖B θ‖ * τ ^ 3 ≤ ‖B θ‖ ^ 4 := by
        calc
          _ ≤ ‖B θ‖ * ‖B θ‖ ^ 3 := by gcongr; exact le_of_not_ge hb
          _ = _ := by ring
      calc
        _ ≤ ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * g) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          exact hG i hi θ
        _ = ‖B θ‖ * (∑ i ∈ V, ‖F i θ‖) * g := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ ≤ ‖B θ‖ * k * g := by gcongr; apply hF
        _ = (g * k / τ ^ 3) * (‖B θ‖ * τ ^ 3) := by field_simp
        _ ≤ _ := by gcongr
  · apply integrable_cont
    dsimp [energy]
    fun_prop
  · apply integrable_cont
    fun_prop

private theorem coeff_integral (a : ℕ → ℂ) {n D : ℕ} (hn : n ∈ Finset.Icc 1 D) :
    (∫ θ : Torus, fourier (n : ℤ) θ * conj (shortPolynomial a D θ) ∂circleHaar) = conj (a n) := by
  rw [← MeasureTheory.ContinuousMap.inner_toLp circleHaar]
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ) Nat.cast_injective
  simp only [shortPolynomial, trigSum, map_sum, map_smul]
  simpa [fourierLp, Function.comp_def] using ho.inner_left_sum a hn

/-- Fourier multiplier for any finite weighted set of shifts. -/
private abbrev roughMultiplier (Z : Finset ℕ) (w : ℕ → ℂ) : C(Torus, ℂ) :=
  trigSum Z (fun z => (z:ℤ)) w

/-- Fourier orthogonality imposes the integer equation `a = m + z` in the translated sum. -/
private theorem roughConvolution (D : ℕ) (Z : Finset ℕ) (w f g : ℕ → ℂ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ *
        conj (shortPolynomial g (3 * D) θ) ∂circleHaar) =
      ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D, w z * f m * conj (g (z + m)) := by
  let P := shortPolynomial g (3 * D)
  have he (θ : Torus) :
      roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) =
        ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D,
          (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ)) := by
    simp only [roughMultiplier, shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Nat.cast_add, fourier_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro m _
    ring
  change (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) ∂circleHaar) = _
  simp_rw [he]
  have hi (z m : ℕ) : Integrable (fun θ : Torus =>
      (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ))) circleHaar :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro z hz
  rw [integral_finsetSum _ (fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro m hm
  have hz' := hZ z hz
  have hm' := Finset.mem_Icc.mp hm
  rw [integral_const_mul, coeff_integral g (Finset.mem_Icc.mpr (by omega) : z + m ∈ Finset.Icc 1 (3 * D))]

private theorem supBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) (θ : Torus) :
    ‖shortPolynomial f D θ‖ ≤ D := by
  simp only [shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ => by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hf m
    _ = _ := by simp

private theorem energyBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) :
    (∫ θ, ‖shortPolynomial f D θ‖^2 ∂circleHaar) ≤ D := by
  rw [shortPolynomial_parseval]
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf m) 2
    _ = _ := by simp

private theorem roughFourier_bound (Y D : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hD : 0 < D)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (B : C(Torus, ℂ))
    (hmoment : (∫ θ, ‖B θ‖ ^ 4 ∂circleHaar) ≤ C₄ / D * L ^ (-(396 : ℝ) / 100))
    (hshort : ∀ θ : Torus, (∑ v ∈ Finset.range Y,
        ‖shortPolynomial (fun m => f (v+m)) D θ‖) ≤
          Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) :
    (∫ θ, ∑ v ∈ Finset.range Y, ‖B θ‖ *
        (‖shortPolynomial (fun m => f (v+m)) D θ‖ *
         ‖shortPolynomial (fun m => g (v+m)) (3 * D) θ‖)
        ∂circleHaar) ≤ (2 + 3 * Cexp * C₄) * Y * D * L ^ (-(105 : ℝ) / 100) := by
  let F (v : ℕ) := shortPolynomial (fun m => f (v+m)) D
  let G (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let τ := L ^ (-(105 : ℝ) / 100)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hτ : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound := roughFourier_transfer (Finset.range Y) B F G
    (g := 3 * (D : ℝ)) hτ (by positivity) (by positivity : 0 ≤ Cexp * Y * D * L ^ (-(31 : ℝ) / 100))
    (fun i _ θ => by simpa [G] using supBound (fun m => g (i+m)) (fun m => hg (i+m)) (3 * D) θ) hshort
  have hen : (∑ i ∈ Finset.range Y, ((∫ θ, ‖F i θ‖ ^ 2 ∂circleHaar) +
      ∫ θ, ‖G i θ‖ ^ 2 ∂circleHaar)) ≤ (Y : ℝ) * (4 * D) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range Y, ((D : ℝ) + (3 * D : ℕ)) :=
        Finset.sum_le_sum fun i _ => add_le_add (energyBound _ (fun m => hf (i+m)) D)
          (energyBound _ (fun m => hg (i+m)) (3*D))
      _ = _ := by simp; ring
  have hpow : L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100) ≤ τ := by
    dsimp [τ]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hLpos.le, ← Real.rpow_sub hLpos,
      ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
  apply hbound.trans
  calc
    _ ≤ τ / 2 * ((Y : ℝ) * (4 * D)) +
        (3 * D * (Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) / τ ^ 3) *
            (C₄ / D * L ^ (-(396 : ℝ) / 100)) := by gcongr
    _ = 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) *
        (L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100)) := by
      field_simp
      ring
    _ ≤ 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) * τ := by gcongr
    _ = _ := by dsimp [τ]; ring

private theorem prefix_difference (F : ℕ → ℂ) (W : ℝ) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y t : ℕ) :
    ‖(∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1)‖ ≤ 2*t*W := by
  let g (n : ℕ) := F (n+1)
  have hs := (Finset.sum_range_add g Y t).symm.trans
    ((congrArg (fun n => ∑ i ∈ Finset.range n, g i) (Nat.add_comm Y t)).trans
      (Finset.sum_range_add g t Y))
  have heq : (∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1) =
      (∑ v ∈ Finset.range t, g v) - ∑ v ∈ Finset.range t, g (Y+v) := by
    simpa only [g, Nat.add_comm t] using sub_eq_sub_iff_add_eq_add.mpr hs
  have hb (q : ℕ) : ‖∑ v ∈ Finset.range t, g (q+v)‖ ≤ t * W := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.range t) (g := fun _ => W)
      (fun v _ => hW (q+v+1))
  rw [heq]
  exact (norm_sub_le ..).trans (by have H := hb 0; simp only [zero_add] at H; linarith only [H,hb Y])

private theorem shift_prefix (F : ℕ → ℂ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y D : ℕ) :
    ‖(D:ℂ) * (∑ v ∈ Finset.range Y, F (v+1)) -
      ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+m)‖ ≤ D*(2*D*W) := by
  rw [show (D:ℂ)*(∑ v ∈ Finset.range Y, F (v+1)) =
        ∑ _m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+1) by simp, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, 2*(D:ℝ)*W := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1,hmD⟩ := Finset.mem_Icc.mp hm
      have he := prefix_difference F W hW Y (m-1)
      simp only [Nat.add_assoc, Nat.sub_add_cancel hm1] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le m 1).trans hmD) (by norm_num)) hW0)
    _ = _ := by simp

/-- Correlation against arbitrary complex rough-shift weights. The tested
progression may have arbitrary positive modulus and residual class. -/
theorem rough_progression_correlation {l : ℕ} [NeZero l] (b : ZMod l)
    (Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) (s : Finset ℕ)
    (w f g : ℕ → ℂ) (hs : s ⊆ Finset.Ico D (2*D))
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (hmom : (∫ θ, ‖trigSum s (fun z => (z:ℤ)) w θ‖^4 ∂circleHaar) ≤
      C₄ / D * L^(-(396:ℝ)/100))
    (hshort : ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤
      Cexp * Y * D * L^(-(31:ℝ)/100)) :
    ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, w z *
      (if (v:ZMod l) = b then f v else 0) * conj (g (v+z))) / (Y:ℂ)‖ ≤
      (2+3*Cexp*C₄)*L^(-(105:ℝ)/100) + 2*D*(∑ z ∈ s, ‖w z‖)/Y := by
  let f₁ (v : ℕ) := if (v : ZMod l) = b then f v else 0
  let B := roughMultiplier s w
  let F (v) := ∑ z ∈ s, w z*f₁ v*conj (g (v+z))
  let W := ∑ z ∈ s, ‖w z‖
  have normF₁ (v) : ‖f₁ v‖ ≤ 1 := by dsimp [f₁]; split <;> simp [hf]
  have normF (v) : ‖F v‖ ≤ W := by
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [norm_mul,norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (mul_le_mul (normF₁ v) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let V := Finset.range Y
  let P (v : ℕ) := shortPolynomial (fun m => f₁ (v+m)) D
  let Q (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let integrand (v : ℕ) (θ : Torus) := B θ * P v θ * conj (Q v θ)
  have hint (v : ℕ) : (∫ θ, integrand v θ ∂circleHaar) = ∑ m ∈ Finset.Icc 1 D, F (v+m) := by
    change (∫ θ, B θ * P v θ * conj (Q v θ) ∂circleHaar) = _
    rw [show (∫ θ, B θ * P v θ * conj (Q v θ) ∂circleHaar) = _ from
      roughConvolution D s w (fun m => f₁ (v+m)) (fun m => g (v+m))
        (fun z hz => (Finset.mem_Ico.mp (hs hz)).2.le), Finset.sum_comm]
    simp [F, Nat.add_left_comm, Nat.add_comm]
  have hb := roughFourier_bound Y D f₁ g normF₁ hg hD hL h₄ hC B hmom
    (residue_short_polynomial_mean b f D Y _ hshort)
  let T := ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ V, F (v+m)
  have hT : ‖T‖ ≤ (2+3*Cexp*C₄)*Y*D*L^(-(105:ℝ)/100) := by
    calc
      _ = ‖∑ v ∈ V, ∫ θ, integrand v θ ∂circleHaar‖ := by simp_rw [hint]; rw [Finset.sum_comm]
      _ ≤ ∑ v ∈ V, (∫ θ, ‖integrand v θ‖ ∂circleHaar) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_integral_le_integral_norm _)
      _ = (∫ θ, ∑ v ∈ V, ‖B θ‖*(‖P v θ‖*‖Q v θ‖) ∂circleHaar) := by
        rw [integral_finsetSum]
        · simp [integrand, mul_assoc]
        · intro v _
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          fun_prop
      _ ≤ _ := hb
  have hp := shift_prefix F W (Finset.sum_nonneg fun _ _ => norm_nonneg _) normF Y D
  have he := (norm_add_le ((D:ℂ)*(∑ v ∈ V, F (v+1)) - T) T).trans (add_le_add hp hT)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at he
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hS : (∑ v ∈ Finset.Icc 1 Y, F v) = ∑ v ∈ V, F (v+1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [V, add_comm]
  change ‖(∑ v ∈ Finset.Icc 1 Y, F v)/(Y:ℂ)‖ ≤ _ + 2*D*W/Y
  rw [hS, norm_div, Complex.norm_natCast, div_le_iff₀ hYp, add_mul, div_mul_cancel₀ _ hYp.ne']
  apply le_of_mul_le_mul_left _ hDp
  linarith only [he]

private theorem reciprocal_mass (s : Finset ℕ) {D : ℕ} (hDp : (0:ℝ) < D)
    (hs : s ⊆ Finset.Ico D (2*D)) (a : ℕ → ℂ) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
    calc
      _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
          (inv_anti₀ hDp (by exact_mod_cast (Finset.mem_Ico.mp (hs hz)).1))
      _ = s.card / (D:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast (show s.card ≤ D from
        by simpa [two_mul] using Finset.card_le_card hs))

private theorem ratio_scale {L : ℝ} (hlarge : 2 ≤ L) (hLp : 0 < L) : Real.exp (2*L-4*L) * 2 ≤ L^(-(105:ℝ)/100) := by
    rw [show Real.exp (2*L-4*L)*2 = Real.exp (2*L-4*L+Real.log 2) by rw [Real.exp_add, Real.exp_log (by norm_num)], Real.rpow_def_of_pos hLp, Real.exp_le_exp]
    linarith only [Real.log_le_sub_one_of_pos hLp, Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)), hlarge]

/-- Uniform rough-shift estimate on each bin piece once the MRT short mean
has its power saving. The same constant works for every positive modulus. -/
theorem rough_shift_saving (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in Filter.atTop, ∀ (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ) (Cexp : ℝ),
      0 ≤ Cexp → Real.exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ Real.exp (2*L) →
      Real.exp (4*L) ≤ (Y:ℝ) → s ⊆ Finset.Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (Real.exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      (∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ Cexp*Y*D*L^(-(31:ℝ)/100)) →
      ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤
        (3+3*Cexp*C)*L^(-(105:ℝ)/100) := by
  obtain ⟨C,hC,hL⟩ := weighted_rough_fourier hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hL, Filter.eventually_ge_atTop (2:ℝ)] with L hfour hlarge
  intro Y D s l _ b a f g Cexp hCexp hd₀ hd₁ hy hs hr ha hf hg hshort
  have hLp : 0 < L := by linarith only [hlarge]
  have hDp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hd₀
  have hYp : 0 < (Y:ℝ) := (Real.exp_pos _).trans_le hy
  have hD : 0 < D := by exact_mod_cast hDp
  have hY : 0 < Y := by exact_mod_cast hYp
  have hmom := (hfour D s 1 a (by norm_num) hd₀ hs hr ha).2
  simp only [one_mul, neg_div] at hmom ⊢
  apply (rough_progression_correlation b Y D hY hD s (fun z => a z/z) f g hs hf hg
    (L := L) (C₄ := C) (Cexp := Cexp) (by linarith only [hlarge]) hC.le hCexp (by simpa only [neg_div] using hmom) hshort).trans
  have hmass := reciprocal_mass s hDp hs a ha
  have hscale := ratio_scale hlarge hLp
  have hend : 2*(D:ℝ)*(∑ z ∈ s, ‖a z/(z:ℂ)‖)/Y ≤ L^(-(105:ℝ)/100) := by
    calc
      _ ≤ 2*Real.exp (2*L)*1/Real.exp (4*L) := by gcongr
      _ = Real.exp (2*L-4*L)*2 := by rw [Real.exp_sub]; ring
      _ ≤ _ := hscale
  linarith only [hend]

end

end AllScalesEPSElliott.HighFrequency
