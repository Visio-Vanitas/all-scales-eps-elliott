import AllScalesEPSElliott.Stage2Elliott.MovingCenteringTerms
import AllScalesEPSElliott.Stage2Elliott.RoughMovingCorrelation
import AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter DirectedSpectral
open scoped Classical
noncomputable section

private theorem fiber_dyadic (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hL : 1 < G.L) {j q t : ℕ} (hs : (G.missingShifts j q t).Nonempty) :
    ∃ D ∈ G.missingShifts j q t, exp (G.L^(199/200:ℝ))/2 ≤ (D:ℝ) ∧ (D:ℝ) ≤ exp (2*G.L) ∧
      G.missingShifts j q t ⊆ Ico D (2*D) ∧
      ∀ z ∈ G.missingShifts j q t, ∀ p ∈ primesTo (exp (G.L^(99/100:ℝ))), ¬p ∣ z := by
  let s := G.missingShifts j q t
  let D := s.min' hs
  have hd : D ∈ s := min'_mem _ _
  have geom (z : ℕ) (hz : z ∈ s) := G.partial_divisor_geometry ha hL
    (mem_product.mp (mem_filter.mp (mem_filter.mp hz).2.2).1).1 (dvd_mul_left z t) (mem_filter.mp hz).2.1
  obtain ⟨hm,hM,_⟩ := geom D hd
  refine ⟨D,hd,by linarith only [hm,exp_pos (G.L^(199/200:ℝ))],hM,?_,fun z hz => (geom z hz).2.2⟩
  intro z hz
  have hz' := (mem_filter.mp hz).2
  have hd' := (mem_filter.mp hd).2
  have hx := (exp_pos _).trans_le ha.2.1
  have hy := G.splitPrefix_scale ha hz'.2 rfl (by omega : 0 < z)
  have hy' := G.splitPrefix_scale ha hd'.2 rfl (by omega : 0 < D)
  have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
  have heta : G.η ≤ 1/2 := by
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hh : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  have hbound : (G.X*(1/2))*(z:ℝ) < G.X*D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hx.le) (Nat.cast_nonneg _)).trans_lt
      (hy.1.trans_le hy'.2)
  rw [mul_assoc,mul_lt_mul_iff_right₀ hx] at hbound
  exact mem_Ico.mpr ⟨min'_le _ _ hz,by exact_mod_cast (show (z:ℝ) < 2*D by linarith only [hbound])⟩

private theorem pad_weight_total (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) :
    (∑ q ∈ G.padLabels, u q/q) = G.S := by
  unfold padLabels
  rw [sum_image (G.q_paddingProduct_injOn ha)]
  have hs : G.S = effectivePaddingMass G.Q (fun _ => 1) := by simp [S,effectivePaddingMass]
  rw [hs,effectivePaddingMass_eq_sum]
  apply sum_congr rfl
  intro t ht
  rw [u,G.q_paddingFactors ha (mem_powerset.mp ht)]
  simp [effectivePaddingWeight,paddingProduct,prod_div_distrib]

private theorem fiber_factor (G : Stage2Graph.Data) (j q t : ℕ) (f g : ℕ → ℂ) :
    let Y := ⌊G.T j⌋₊/(q*t)
    ∑ z ∈ G.missingShifts j q t, G.mainTerm f g j q t z =
      ((G.T j:ℂ)⁻¹*(u q:ℂ)*(‖f (q*t)*g (q*t)‖:ℂ)) *
        ∑ v ∈ Icc 1 Y, ∑ z ∈ G.missingShifts j q t,
          (signedPhase f g z/z)*(if (v:ZMod G.l) = (G.b:ZMod G.l)*z then f v else 0)*g (v+G.h*z) := by
  dsimp only
  rw [sum_comm (s:=Icc 1 _) (t:=G.missingShifts j q t),mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [mainTerm,scalarPrefix,mul_assoc]
  congr 1
  rw [mul_sum]
  congr 2
  apply sum_congr rfl
  intro v _
  split <;> simp

/-- Partial centering summed over the actual integer bins. Each nonempty shift
fiber lies in the dyadic interval beginning at its smallest missing product. -/
theorem partial_centering_transfer (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ},
      G.L=L → G.Admissible A → 1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      L ≤ exp (elliottMStar f G.X/40) →
      ‖∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors.filter (fun t => t≠e.1),
        G.mainTerm f g j e.2 t (e.1/t)‖ ≤ G.S*G.V*
          (C*G.l/G.η*2^G.J*(L^(-(1/20:ℝ)) + G.h*L^(-(11/20:ℝ)))) := by
  obtain ⟨C,hC,hest⟩ := HighFrequency.moving_rough_residue hM hmrt
  refine ⟨101*C,by positivity,?_⟩
  filter_upwards [hest,eventually_ge_atTop (10:ℝ)] with L hest hL G A hGL ha hA hW f g hf hg hMstar
  subst L
  let : NeZero G.l := ⟨Nat.ne_of_gt ha.2.2.2.2.1⟩
  have hx := (exp_pos _).trans_le ha.2.1
  have hLp : 0 < G.L := by linarith
  have hLX : G.L^(1000:ℝ) ≤ log G.X :=
    (rpow_le_rpow_of_exponent_le ha.1 hA).trans ((le_log_iff_exp_le hx).mpr ha.2.1)
  let E := (G.l:ℝ)*(C*(G.L^(-(21/20:ℝ))+G.h*G.L^(-(31/20:ℝ))))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hη : 0 < G.η := exp_pos _
  have hu (q : ℕ) : 0 ≤ u q := by unfold u; positivity
  have hbin (j q t : ℕ) :
      ‖∑ z ∈ G.missingShifts j q t,G.mainTerm f g j q t z‖ ≤ (u q/q)*(t:ℝ)⁻¹*E := by
    by_cases! hn : (G.missingShifts j q t).Nonempty
    · obtain ⟨D,hd,hlo,hhi,hset,hrough⟩ := fiber_dyadic G ha (by linarith) hn
      obtain ⟨hz,he⟩ := (mem_filter.mp hd).2
      obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
      have ht : t ≠ 0 := fun h => hsq.ne_zero (by simp [h])
      have hr := Nat.mul_pos hq (Nat.pos_of_ne_zero ht)
      let Y := ⌊G.T j⌋₊/(q*t)
      have hY := G.binPair_quotient_range ha hA hL he rfl hz
      have hYp : 0 < (Y:ℝ) := (half_pos hx).trans_le hY.1
      have hh := ha.2.2.2.1.trans (rpow_le_self_of_one_le ha.1 (by norm_num))
      have hcoeff (z : ℕ) : ‖signedPhase f g z‖ ≤ 1 := by
        simpa [signedPhase,extractionPhase] using norm_sgn0_le_one (f z*g z)
      have hc := hest G.X Y D G.h G.l G.b (G.missingShifts j q t) (signedPhase f g) f g
        hf hg.2.1 hx hY.1 hY.2 hLX hMstar hlo hhi ha.2.2.1 hh hset hrough (fun z _ => hcoeff z)
      change ‖_/(Y:ℂ)‖ ≤ E at hc
      rw [norm_div,Complex.norm_natCast,div_le_iff₀ hYp] at hc
      rw [fiber_factor]
      simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu q),
        abs_norm,abs_of_pos (show 0 < G.T j from mul_pos hx (exp_pos _))]
      have hval : ‖f (q*t)*g (q*t)‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ hr)).trans (hf.2.1 _ hr)
      rw [norm_mul] at hval
      have hT := mul_pos hx (exp_pos ((j:ℝ)*G.η))
      change 0 < G.T j at hT
      have hfloor : (Y:ℝ) ≤ G.T j/(q*t:ℕ) := Nat.cast_div_le.trans
        (div_le_div_of_nonneg_right (Nat.floor_le hT.le) (Nat.cast_nonneg _))
      calc
        _ ≤ ((G.T j)⁻¹*u q*1)*(E*(G.T j/(q*t:ℕ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hval (mul_nonneg (inv_nonneg.mpr hT.le) (hu q)))
            (hc.trans (mul_le_mul_of_nonneg_left hfloor hE)) (norm_nonneg _) (by simpa using mul_nonneg (inv_nonneg.mpr hT.le) (hu q))
        _ = u q/q*(t:ℝ)⁻¹*E := by push_cast; field_simp [ht,hq.ne',hT.ne']
    · rw [hn,sum_empty,norm_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (hu q) (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hE
  have regroup (j : ℕ) := partial_divisor_fibers G j (fun q t z => G.mainTerm f g j q t z)
  simp_rw [regroup]
  have hpoint (j : ℕ) : ‖∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels,
      ∑ z ∈ G.missingShifts j q t,G.mainTerm f g j q t z‖ ≤ G.S*(2^G.J*G.V)*E := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels, (u q/q)*(t:ℝ)⁻¹*E :=
        sum_le_sum fun q _ => (norm_sum_le ..).trans (sum_le_sum fun t _ => hbin j q t)
      _ = G.S*(∑ t ∈ G.subLabels,(t:ℝ)⁻¹)*E := by
        simp_rw [← sum_mul,← mul_sum]
        rw [← sum_mul,pad_weight_total G ha]
      _ ≤ _ := by
        have hm := G.divisor_union_mass ha hW
        have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.1.trans hm.2) hS) hE
  have hb : (G.bins.card:ℝ) ≤ 101*G.L/G.η := by
    have hh : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    simp only [bins,Nat.card_Icc,Nat.sub_zero,Nat.cast_add_one]
    have hl := Nat.floor_le (by positivity : 0 ≤ 100*G.L/G.η)
    rw [le_div_iff₀ hη] at hl ⊢
    linarith only [hl,hL,hh]
  have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hV : 0 ≤ G.V := prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ G.bins, G.S*(2^G.J*G.V)*E := sum_le_sum fun j _ => hpoint j
    _ ≤ (101*G.L/G.η)*(G.S*(2^G.J*G.V)*E) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      have hpow (a b : ℝ) (hab : 1+a=b) : G.L*G.L^a=G.L^b := by
        calc
          _ = G.L^(1:ℝ)*G.L^a := by rw [rpow_one]
          _ = _ := by rw [← rpow_add hLp,hab]
      rw [← hpow (-(21/20:ℝ)) (-(1/20:ℝ)) (by norm_num),
        ← hpow (-(31/20:ℝ)) (-(11/20:ℝ)) (by norm_num)]
      dsimp only [E]
      ring

end
end AllScalesEPSElliott.Stage2Graph.Data
