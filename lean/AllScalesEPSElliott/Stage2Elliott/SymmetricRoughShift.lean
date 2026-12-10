import AllScalesEPSElliott.Stage2Elliott.RoughMovingCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Right-factor symmetric rough-shift correlation: puts the short exponential-sum
input (MRT) on the second multiplicative factor `g` instead of `f`, keeping the
exact same fourth-moment Fourier bound and zero new external hypotheses.
-/

namespace AllScalesEPSElliott.HighFrequency

open Finset Real Filter MeasureTheory ComplexConjugate
open scoped BigOperators

noncomputable section

local notation "Torus" => AddCircle (1 : ℝ)
local notation "circleHaar" => (@AddCircle.haarAddCircle 1 inferInstance)

private abbrev shortPoly (a : ℕ → ℂ) (D : ℕ) : C(Torus, ℂ) :=
  trigSum (Icc 1 D) (fun z => (z : ℤ)) a

private abbrev roughMult (Z : Finset ℕ) (w : ℕ → ℂ) : C(Torus, ℂ) :=
  trigSum Z (fun z => (z : ℤ)) w

private theorem integrable_cont {f : Torus → ℝ} (h : Continuous f) : Integrable f circleHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem shortPoly_parseval (a : ℕ → ℂ) (D : ℕ) :
    (∫ θ, ‖shortPoly a D θ‖ ^ 2 ∂circleHaar) = ∑ m ∈ Icc 1 D, ‖a m‖ ^ 2 := by
  let P := shortPoly a D
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ) Nat.cast_injective
  have hs := ho.inner_sum a a (Icc 1 D)
  have ht : ContinuousMap.toLp 2 circleHaar ℂ P =
      ∑ m ∈ Icc 1 D, a m • fourierLp 2 (m : ℤ) := by
    simp [P, trigSum, map_sum, map_smul, fourierLp]
  change (∫ θ, ‖P θ‖ ^ 2 ∂circleHaar) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp circleHaar, ht]
  exact hs.trans (sum_congr rfl fun _ _ => mul_comm _ _)

private theorem supBound_r (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) (θ : Torus) :
    ‖shortPoly f D θ‖ ≤ D := by
  simp only [shortPoly, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _m ∈ Icc 1 D, (1 : ℝ) := sum_le_sum fun m _ => by
            rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hf m
       _ = _ := by simp

private theorem energyBound_r (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) :
    (∫ θ, ‖shortPoly f D θ‖ ^ 2 ∂circleHaar) ≤ D := by
  rw [shortPoly_parseval]
  calc _ ≤ ∑ _m ∈ Icc 1 D, (1 : ℝ) := sum_le_sum fun m _ =>
            by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf m) 2
       _ = _ := by simp

private theorem coeff_integral_r (a : ℕ → ℂ) {n D : ℕ} (hn : n ∈ Icc 1 D) :
    (∫ θ : Torus, fourier (n : ℤ) θ * conj (shortPoly a D θ) ∂circleHaar) = conj (a n) := by
  rw [← MeasureTheory.ContinuousMap.inner_toLp circleHaar]
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ) Nat.cast_injective
  simp only [shortPoly, trigSum, map_sum, map_smul]
  simpa [fourierLp, Function.comp_def] using ho.inner_left_sum a hn

private theorem roughConv_r (D : ℕ) (Z : Finset ℕ) (w f g : ℕ → ℂ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughMult Z w θ * shortPoly f D θ * conj (shortPoly g (3 * D) θ) ∂circleHaar) =
      ∑ z ∈ Z, ∑ m ∈ Icc 1 D, w z * f m * conj (g (z + m)) := by
  let P := shortPoly g (3 * D)
  have he (θ : Torus) :
      roughMult Z w θ * shortPoly f D θ * conj (P θ) =
        ∑ z ∈ Z, ∑ m ∈ Icc 1 D,
          (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ)) := by
    simp only [roughMult, shortPoly, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, sum_mul, mul_sum, Nat.cast_add, fourier_add]
    rw [sum_comm]
    apply sum_congr rfl; intro z _; apply sum_congr rfl; intro m _; ring
  change (∫ θ, roughMult Z w θ * shortPoly f D θ * conj (P θ) ∂circleHaar) = _
  simp_rw [he]
  have hi (z m : ℕ) : Integrable (fun θ : Torus =>
      (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ))) circleHaar :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun m _ => hi z m)]
  apply sum_congr rfl; intro z hz
  rw [integral_finsetSum _ (fun m _ => hi z m)]
  apply sum_congr rfl; intro m hm
  have hz' := hZ z hz; have hm' := mem_Icc.mp hm
  rw [integral_const_mul, coeff_integral_r g (mem_Icc.mpr (by omega) : z + m ∈ Icc 1 (3 * D))]

private theorem roughFourier_transfer_r {ι : Type*} (V : Finset ι)
    (B : C(Torus, ℂ)) (F G : ι → C(Torus, ℂ))
    {τ g k : ℝ} (hτ : 0 < τ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hG : ∀ i ∈ V, ∀ θ, ‖G i θ‖ ≤ g)
    (hF : ∀ θ, ∑ i ∈ V, ‖F i θ‖ ≤ k) :
    (∫ θ, ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * ‖G i θ‖) ∂circleHaar) ≤
      τ / 2 * (∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂circleHaar) + ∫ θ, ‖G i θ‖ ^ 2 ∂circleHaar)) +
        (g * k / τ ^ 3) * (∫ θ, ‖B θ‖ ^ 4 ∂circleHaar) := by
  let energy (θ : Torus) := ∑ i ∈ V, (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2)
  have henergy (θ) : 0 ≤ energy θ := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : (∫ θ, energy θ ∂circleHaar) =
      ∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂circleHaar) + ∫ θ, ‖G i θ‖ ^ 2 ∂circleHaar) := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => integrable_cont (by fun_prop))]
    exact sum_congr rfl fun i _ => integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))
  rw [← he, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono (integrable_cont (by fun_prop)) (integrable_cont (by dsimp [energy]; fun_prop))
    intro θ
    by_cases hb : ‖B θ‖ ≤ τ
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold energy; rw [mul_sum]
      apply sum_le_sum; intro i _
      calc _ ≤ τ * (‖F i θ‖ * ‖G i θ‖) := by gcongr
           _ ≤ τ / 2 * (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2) := by
              nlinarith only [mul_nonneg hτ.le (sq_nonneg (‖F i θ‖ - ‖G i θ‖))]
    · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (henergy θ))
      have hsmall : ‖B θ‖ * τ ^ 3 ≤ ‖B θ‖ ^ 4 := by
        calc _ ≤ ‖B θ‖ * ‖B θ‖ ^ 3 := by gcongr; exact le_of_not_ge hb
             _ = _ := by ring
      calc _ ≤ ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * g) :=
              sum_le_sum fun i hi => by gcongr; exact hG i hi θ
           _ = ‖B θ‖ * (∑ i ∈ V, ‖F i θ‖) * g := by simp [mul_sum, sum_mul, mul_assoc]
           _ ≤ ‖B θ‖ * k * g := by gcongr; apply hF
           _ = (g * k / τ ^ 3) * (‖B θ‖ * τ ^ 3) := by field_simp
           _ ≤ _ := by gcongr
  · exact integrable_cont (by dsimp [energy]; fun_prop)
  · exact integrable_cont (by fun_prop)

private theorem roughFourier_bound_right (Y D : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hD : 0 < D)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (B : C(Torus, ℂ))
    (hmoment : (∫ θ, ‖B θ‖ ^ 4 ∂circleHaar) ≤ C₄ / D * L ^ (-(396 : ℝ) / 100))
    (hshort : ∀ θ : Torus, (∑ v ∈ range Y, ‖shortPoly (fun m => g (v + m)) (3 * D) θ‖) ≤
      Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100)) :
    (∫ θ, ∑ v ∈ range Y, ‖B θ‖ *
        (‖shortPoly (fun m => f (v + m)) D θ‖ *
         ‖shortPoly (fun m => g (v + m)) (3 * D) θ‖)
        ∂circleHaar) ≤ (2 + 3 * Cexp * C₄) * Y * D * L ^ (-(105 : ℝ) / 100) := by
  let P (v : ℕ) := shortPoly (fun m => f (v + m)) D
  let Q (v : ℕ) := shortPoly (fun m => g (v + m)) (3 * D)
  let τ := L ^ (-(105 : ℝ) / 100)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hτ : 0 < τ := rpow_pos_of_pos hLpos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcomm : (∫ θ, ∑ v ∈ range Y, ‖B θ‖ * (‖P v θ‖ * ‖Q v θ‖) ∂circleHaar) =
      ∫ θ, ∑ v ∈ range Y, ‖B θ‖ * (‖Q v θ‖ * ‖P v θ‖) ∂circleHaar := by
    congr 1; ext θ; apply sum_congr rfl; intro v _; ring
  rw [hcomm]
  have hbound := roughFourier_transfer_r (range Y) B Q P
    (g := (D : ℝ)) hτ (by positivity)
    (by positivity : 0 ≤ Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100))
    (fun i _ θ => by simpa [P] using supBound_r (fun m => f (i + m)) (fun m => hf (i + m)) D θ)
    hshort
  have hen : (∑ i ∈ range Y, ((∫ θ, ‖Q i θ‖ ^ 2 ∂circleHaar) +
      ∫ θ, ‖P i θ‖ ^ 2 ∂circleHaar)) ≤ (Y : ℝ) * (4 * D) := by
    calc _ ≤ ∑ _i ∈ range Y, ((3 * D : ℕ) + (D : ℝ)) :=
            sum_le_sum fun i _ => add_le_add (energyBound_r _ (fun m => hg (i + m)) (3 * D))
              (energyBound_r _ (fun m => hf (i + m)) D)
         _ = _ := by simp; ring
  have hpow : L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100) ≤ τ := by
    dsimp [τ]
    rw [← rpow_natCast _ 3, ← rpow_mul hLpos.le, ← rpow_sub hLpos, ← rpow_add hLpos]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  apply hbound.trans
  calc _ ≤ τ / 2 * ((Y : ℝ) * (4 * D)) +
          ((D : ℝ) * (Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100)) / τ ^ 3) *
            (C₄ / D * L ^ (-(396 : ℝ) / 100)) := by gcongr
       _ = 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) *
            (L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100)) := by field_simp; ring
       _ ≤ 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) * τ := by gcongr
       _ = _ := by dsimp [τ]; ring

private theorem prefix_diff_r (F : ℕ → ℂ) (W : ℝ) (hW : ∀ n, ‖F n‖ ≤ W) (Y t : ℕ) :
    ‖(∑ v ∈ range Y, F (v + 1)) - ∑ v ∈ range Y, F (v + t + 1)‖ ≤ 2 * t * W := by
  let g (n : ℕ) := F (n + 1)
  have hs := (sum_range_add g Y t).symm.trans
    ((congrArg (fun n => ∑ i ∈ range n, g i) (Nat.add_comm Y t)).trans (sum_range_add g t Y))
  have heq : (∑ v ∈ range Y, F (v + 1)) - ∑ v ∈ range Y, F (v + t + 1) =
      (∑ v ∈ range t, g v) - ∑ v ∈ range t, g (Y + v) := by
    simpa only [g, Nat.add_comm t] using sub_eq_sub_iff_add_eq_add.mpr hs
  have hb (q : ℕ) : ‖∑ v ∈ range t, g (q + v)‖ ≤ t * W := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := range t) (g := fun _ => W) (fun v _ => hW (q + v + 1))
  rw [heq]
  exact (norm_sub_le ..).trans (by have H := hb 0; simp only [zero_add] at H; linarith only [H, hb Y])

private theorem shift_prefix_r (F : ℕ → ℂ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ n, ‖F n‖ ≤ W) (Y D : ℕ) :
    ‖(D : ℂ) * (∑ v ∈ range Y, F (v + 1)) - ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, F (v + m)‖ ≤
      D * (2 * D * W) := by
  rw [show (D : ℂ) * (∑ v ∈ range Y, F (v + 1)) = ∑ _m ∈ Icc 1 D, ∑ v ∈ range Y, F (v + 1) by simp,
    ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _m ∈ Icc 1 D, 2 * (D : ℝ) * W := by
          apply sum_le_sum; intro m hm
          obtain ⟨hm1, hmD⟩ := mem_Icc.mp hm
          have he := prefix_diff_r F W hW Y (m - 1)
          simp only [Nat.add_assoc, Nat.sub_add_cancel hm1] at he
          exact he.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le m 1).trans hmD) (by norm_num)) hW0)
       _ = _ := by simp

/-- Right-factor symmetric rough progression correlation: MRT short-sum control is placed
on `g` (at length `3*D`) instead of `f`, while `f` is an arbitrary bounded sequence. -/
theorem rough_progression_correlation_right {l : ℕ} [NeZero l] (b : ZMod l)
    (Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) (s : Finset ℕ)
    (w f g : ℕ → ℂ) (hs : s ⊆ Ico D (2 * D))
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (hmom : (∫ θ, ‖trigSum s (fun z => (z : ℤ)) w θ‖ ^ 4 ∂circleHaar) ≤
      C₄ / D * L ^ (-(396 : ℝ) / 100))
    (hshort : ∀ θ : ℝ, (∫ x in (0 : ℝ)..Y, ‖shortSum g θ ((3 * D : ℕ) : ℝ) x‖) ≤
      Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100)) :
    ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, w z *
      (if (v : ZMod l) = b then f v else 0) * conj (g (v + z))) / (Y : ℂ)‖ ≤
      (2 + 3 * Cexp * C₄) * L ^ (-(105 : ℝ) / 100) + 2 * D * (∑ z ∈ s, ‖w z‖) / Y := by
  let f₁ (v : ℕ) := if (v : ZMod l) = b then f v else 0
  let B := roughMult s w
  let F (v) := ∑ z ∈ s, w z * f₁ v * conj (g (v + z))
  let W := ∑ z ∈ s, ‖w z‖
  have normF₁ (v) : ‖f₁ v‖ ≤ 1 := by dsimp [f₁]; split <;> simp [hf]
  have normF (v) : ‖F v‖ ≤ W := by
    apply (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro z _
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (mul_le_mul (normF₁ v) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let V := range Y
  let P (v : ℕ) := shortPoly (fun m => f₁ (v + m)) D
  let Q (v : ℕ) := shortPoly (fun m => g (v + m)) (3 * D)
  let integrand (v : ℕ) (θ : Torus) := B θ * P v θ * conj (Q v θ)
  have hint (v : ℕ) : (∫ θ, integrand v θ ∂circleHaar) = ∑ m ∈ Icc 1 D, F (v + m) := by
    change (∫ θ, B θ * P v θ * conj (Q v θ) ∂circleHaar) = _
    rw [show (∫ θ, B θ * P v θ * conj (Q v θ) ∂circleHaar) = _ from
      roughConv_r D s w (fun m => f₁ (v + m)) (fun m => g (v + m))
        (fun z hz => (mem_Ico.mp (hs hz)).2.le), sum_comm]
    simp [F, Nat.add_left_comm, Nat.add_comm]
  have hshortG : ∀ θ : Torus, (∑ v ∈ range Y, ‖shortPoly (fun m => g (v + m)) (3 * D) θ‖) ≤
      Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100) := by
    intro θ
    have hr := residue_short_polynomial_mean (l := 1) (0 : ZMod 1) g (3 * D) Y
      (Cexp * Y * (3 * D) * L ^ (-(31 : ℝ) / 100)) hshort θ
    refine le_trans ?_ hr
    apply sum_le_sum; intro v _
    apply le_of_eq; congr 1
    simp only [shortPoly, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    apply sum_congr rfl; intro m _
    rw [ite_eq_left (Subsingleton.elim _ _)]
  have hb := roughFourier_bound_right Y D f₁ g normF₁ hg hD hL h₄ hC B hmom hshortG
  let T := ∑ m ∈ Icc 1 D, ∑ v ∈ V, F (v + m)
  have hT : ‖T‖ ≤ (2 + 3 * Cexp * C₄) * Y * D * L ^ (-(105 : ℝ) / 100) := by
    calc _ = ‖∑ v ∈ V, ∫ θ, integrand v θ ∂circleHaar‖ := by simp_rw [hint]; rw [sum_comm]
         _ ≤ ∑ v ∈ V, (∫ θ, ‖integrand v θ‖ ∂circleHaar) :=
              (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_integral_le_integral_norm _)
         _ = (∫ θ, ∑ v ∈ V, ‖B θ‖ * (‖P v θ‖ * ‖Q v θ‖) ∂circleHaar) := by
              rw [integral_finsetSum]
              · simp [integrand, mul_assoc]
              · intro v _; exact integrable_cont (by fun_prop)
         _ ≤ _ := hb
  have hp := shift_prefix_r F W (sum_nonneg fun _ _ => norm_nonneg _) normF Y D
  have he := (norm_add_le ((D : ℂ) * (∑ v ∈ V, F (v + 1)) - T) T).trans (add_le_add hp hT)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at he
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  have hYp : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hS : (∑ v ∈ Icc 1 Y, F v) = ∑ v ∈ V, F (v + 1) := by
    rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]; simp [V, add_comm]
  change ‖(∑ v ∈ Icc 1 Y, F v) / (Y : ℂ)‖ ≤ _ + 2 * D * W / Y
  rw [hS, norm_div, Complex.norm_natCast, div_le_iff₀ hYp, add_mul, div_mul_cancel₀ _ hYp.ne']
  apply le_of_mul_le_mul_left _ hDp
  linarith only [he]

private def zeroAtOriginR (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

private theorem zeroAtOriginR_norm (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖zeroAtOriginR f n‖ ≤ 1 := by
  by_cases hn : n = 0 <;> simp [zeroAtOriginR, hn, Nat.pos_of_ne_zero, hf]

private theorem shortSum_conj_zeroAtOriginR (g : ℕ → ℂ) (θ D x : ℝ) :
    ‖shortSum (fun n => conj (zeroAtOriginR g n)) θ D x‖ = ‖shortSum g (-θ) D x‖ := by
  have hconj : shortSum (fun n => conj (zeroAtOriginR g n)) θ D x = conj (shortSum g (-θ) D x) := by
    unfold shortSum
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    have hn' : 0 < n := (le_max_left 1 _).trans (mem_Icc.mp hn).1
    simp only [zeroAtOriginR, hn'.ne', ↓reduceIte, map_mul, additiveChar, ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj, Complex.norm_conj]

private theorem reciprocal_sum_le_r (D : ℕ) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Ico D (2 * D)) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z / (z : ℂ)‖) ≤ 1 := by
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  calc _ ≤ ∑ _z ∈ s, (D : ℝ)⁻¹ := sum_le_sum fun z hz => by
            rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
            exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
              (inv_anti₀ hDp (by exact_mod_cast (mem_Ico.mp (hs hz)).1))
       _ = s.card / D := by simp [div_eq_mul_inv]
       _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast
            (show s.card ≤ D from by simpa [two_mul] using card_le_card hs))

theorem moving_rough_fixed_residue_right (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      IsOneBoundedMultiplicative g → 0 < X → X / 2 ≤ (Y : ℝ) → (Y : ℝ) ≤ X ^ 2 →
      L ^ (1000 : ℝ) ≤ log X → L ≤ exp (elliottMStar g X / 40) →
      exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ exp (2 * L) → 0 < h → (h : ℝ) ≤ L →
      s ⊆ Ico D (2 * D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L ^ (99 / 100 : ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z / z) *
        (if (v : ZMod l) = b then f v else 0) * g (v + h * z)) / (Y : ℂ)‖ ≤
          C * (L ^ (-(21 / 20 : ℝ)) + h * L ^ (-(31 / 20 : ℝ))) := by
  obtain ⟨C, hC, hshort⟩ := elliott_rough_short_mean hmrt
  obtain ⟨K, hK, hfour⟩ := weighted_rough_fourier hM
  refine ⟨4 + 3 * C * K, by positivity, ?_⟩
  filter_upwards [hshort, hfour, eventually_ge_atTop (10 : ℝ)] with L hm hs hL
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hDr : 0 < (D : ℝ) := lt_of_lt_of_le (by positivity) hD₀
  have hDp : 0 < D := by exact_mod_cast hDr
  have hYp : 0 < Y := by exact_mod_cast (show 0 < (Y : ℝ) by linarith)
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hpow : 8 * L ≤ L ^ (1000 : ℝ) := by
    have hz : 8 ≤ L ^ (999 : ℝ) :=
      (show (8 : ℝ) ≤ L by linarith).trans (self_le_rpow_of_one_le hLm (by norm_num))
    calc _ ≤ L ^ ((1 : ℝ)) * L ^ (999 : ℝ) := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hz hLp.le
         _ = _ := by rw [← rpow_add hLp]; norm_num
  have hybig : exp (6 * L) ≤ (Y : ℝ) := by
    rw [← le_log_iff_exp_le (by exact_mod_cast hYp)]
    have hhlog := log_le_log hX (by linarith only [hXY] : X ≤ (Y : ℝ) * 2)
    rw [log_mul (by exact_mod_cast hYp.ne') (by norm_num)] at hhlog
    linarith only [hhlog, hpow, hLX, log_two_lt_d9, hL]
  have heh : (h : ℝ) ≤ exp L := hhL.trans (by linarith only [add_one_le_exp L])
  have h3exp : (3 : ℝ) ≤ exp L := by linarith only [add_one_le_exp L, hL]
  have hdmax3 : (↑(3 * (h * D)) : ℝ) ≤ exp (4 * L) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, show 4 * L = L + (L + 2 * L) by ring, exp_add, exp_add]
    gcongr
  have hdmin3 : exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (↑(3 * (h * D)) : ℝ) :=
    hD₀.trans (by exact_mod_cast (Nat.le_mul_of_pos_left D hh).trans (Nat.le_mul_of_pos_left (h * D) (by decide)))
  let t := s.image (h * ·)
  let w (k : ℕ) := a (k / h) / (k / h : ℕ)
  have inj : Set.InjOn (h * ·) s := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  have hw (z : ℕ) : w (h * z) = a z / z := by simp [w, Nat.mul_div_cancel_left _ hh]
  have ht : t ⊆ Ico (h * D) (2 * (h * D)) := by
    intro k hk; obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hset hz)
    exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ hlo, by simpa only [mul_left_comm] using Nat.mul_lt_mul_of_pos_left hhi hh⟩
  have hmom := (hs D s h a (by exact_mod_cast hh.ne') hD₀ hset hrough ha).2
  have hpoly : trigSum t (fun k => (k : ℤ)) w = trigSum s (fun z => (h : ℤ) * z) (fun z => a z / z) := by
    simp only [t, trigSum, sum_image inj, hw, Nat.cast_mul]
  have hfour' : (∫ θ, ‖trigSum t (fun k => (k : ℤ)) w θ‖ ^ 4 ∂circleHaar) ≤
      (K * h) / ((h * D : ℕ) : ℝ) * L ^ (-(396 : ℝ) / 100) := by
    rw [hpoly, Nat.cast_mul, mul_comm K (h : ℝ), mul_div_mul_left _ _ hr.ne']
    simpa only [neg_div] using hmom
  have he (θ : ℝ) := hm X Y (3 * (h * D) : ℕ) g hg hX hXY hYX hLX hMstar hdmin3
    (hdmax3.trans ((exp_le_exp.mpr (by linarith only [hL])).trans hybig)) (-θ)
  have hshort' (θ : ℝ) :
      (∫ x in (0 : ℝ)..Y, ‖shortSum (fun n => conj (zeroAtOriginR g n)) θ ((3 * (h * D) : ℕ) : ℝ) x‖) ≤
        (C * L ^ (-(1 / 2 : ℝ))) * Y * (3 * ((h * D : ℕ) : ℝ)) * L ^ (-(31 : ℝ) / 100) := by
    simp_rw [shortSum_conj_zeroAtOriginR]
    apply (he θ).trans_eq
    rw [show -(81 / 100 : ℝ) = -(1 / 2 : ℝ) + (-(31 : ℝ) / 100) by norm_num, rpow_add hLp]
    push_cast; ring
  have hb := rough_progression_correlation_right b Y (h * D) hYp (Nat.mul_pos hh hDp)
    t w (zeroAtOriginR f) (fun n => conj (zeroAtOriginR g n)) ht (zeroAtOriginR_norm f hf)
    (fun n => by simpa using zeroAtOriginR_norm g hg.2.1 n) hLm (by positivity : 0 ≤ K * (h : ℝ))
    (by positivity : 0 ≤ C * L ^ (-(1 / 2 : ℝ))) hfour' hshort'
  have hcorr : (∑ v ∈ Icc 1 Y, ∑ k ∈ t, w k * (if (v : ZMod l) = b then zeroAtOriginR f v else 0) *
        conj (conj (zeroAtOriginR g (v + k)))) =
      ∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z / z) * (if (v : ZMod l) = b then f v else 0) * g (v + h * z) := by
    apply sum_congr rfl; intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    rw [sum_image inj]; apply sum_congr rfl; intro z _
    simp [hw, zeroAtOriginR, hv'.ne']
  rw [hcorr] at hb
  have hmass : (∑ k ∈ t, ‖w k‖) ≤ 1 := by
    simpa only [t, sum_image inj, hw] using reciprocal_sum_le_r D hDp s a hset ha
  have hdmax : (↑(h * D) : ℝ) ≤ exp (3 * L) := by
    rw [Nat.cast_mul, show 3 * L = L + 2 * L by ring, exp_add]; gcongr
  have hend : 2 * ((h * D : ℕ) : ℝ) * (∑ k ∈ t, ‖w k‖) / Y ≤ 2 * L ^ (-(21 / 20 : ℝ)) := by
    calc _ ≤ 2 * exp (3 * L) * 1 / exp (6 * L) := by gcongr
         _ = 2 * exp (-(3 * L)) := by rw [show -(3 * L) = 3 * L - 6 * L by ring, exp_sub]; ring
         _ ≤ _ := by rw [rpow_def_of_pos hLp]; gcongr; linarith only [log_le_sub_one_of_pos hLp, hL]
  have heq : L ^ (-(1 / 2 : ℝ)) * L ^ (-(105 : ℝ) / 100) = L ^ (-(31 / 20 : ℝ)) := by
    rw [← rpow_add hLp]; norm_num
  have h105 : -(105 : ℝ) / 100 = -(21 / 20 : ℝ) := by norm_num
  apply hb.trans
  calc _ ≤ (2 + 3 * (C * L ^ (-(1 / 2 : ℝ))) * (K * h)) * L ^ (-(105 : ℝ) / 100) +
            2 * L ^ (-(21 / 20 : ℝ)) := add_le_add le_rfl hend
       _ = 4 * L ^ (-(21 / 20 : ℝ)) + (3 * C * K) * (h * L ^ (-(31 / 20 : ℝ))) := by
            rw [← heq, h105]; ring
       _ ≤ _ := by
            have h₁ := mul_nonneg (show 0 ≤ 3 * C * K by positivity) (rpow_nonneg hLp.le (-(21 / 20 : ℝ)))
            have h₂ := mul_nonneg (show 0 ≤ (h : ℝ) by positivity) (rpow_nonneg hLp.le (-(31 / 20 : ℝ)))
            linarith only [h₁, h₂]

theorem moving_rough_residue_right (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      IsOneBoundedMultiplicative g → 0 < X → X / 2 ≤ (Y : ℝ) → (Y : ℝ) ≤ X ^ 2 →
      L ^ (1000 : ℝ) ≤ log X → L ≤ exp (elliottMStar g X / 40) →
      exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ exp (2 * L) → 0 < h → (h : ℝ) ≤ L →
      s ⊆ Ico D (2 * D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L ^ (99 / 100 : ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z / z) *
        (if (v : ZMod l) = b * z then f v else 0) * g (v + h * z)) / (Y : ℂ)‖ ≤
          l * (C * (L ^ (-(21 / 20 : ℝ)) + h * L ^ (-(31 / 20 : ℝ)))) := by
  obtain ⟨C, hC, hest⟩ := moving_rough_fixed_residue_right hM hmrt
  refine ⟨C, hC, ?_⟩
  filter_upwards [hest] with L hest
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  let term (z : ℕ) (c : ZMod l) := ∑ v ∈ Icc 1 Y,
    (a z / z) * (if (v : ZMod l) = c then f v else 0) * g (v + h * z)
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply split_shift_residues s (fun z => term z (b * z) * (Y : ℂ)⁻¹)
  intro k
  let t := s.filter (fun z : ℕ => (z : ZMod l) = k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b * z) = term z (b * k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b * z)) * (Y : ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht : t ⊆ s := filter_subset ..
  have hres := hest X Y D h l (b * k) t a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL
    (ht.trans hset) (fun z hz => hrough z (ht hz)) (fun z hz => ha z (ht hz))
  rwa [sum_comm, div_eq_mul_inv] at hres

end
end AllScalesEPSElliott.HighFrequency
