import AllScalesEPSElliott.Stage2Elliott.RoughMRTScale
import AllScalesEPSElliott.HighFrequency.RoughShiftCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott.HighFrequency
open Real Finset Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section

private def zeroAtOrigin (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else f n

private theorem zeroAtOrigin_norm (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖zeroAtOrigin f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [zeroAtOrigin,hn,Nat.pos_of_ne_zero,hf]

private theorem shortSum_zeroAtOrigin (f : ℕ → ℂ) (θ D x : ℝ) :
    shortSum (zeroAtOrigin f) θ D x = shortSum f θ D x := by
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (le_max_left 1 _).trans (mem_Icc.mp hn).1
  simp [zeroAtOrigin,hn'.ne']

private theorem reciprocal_sum_le (D : ℕ) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Ico D (2*D)) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
      apply sum_le_sum
      intro z hz
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
        (inv_anti₀ hDp (by exact_mod_cast (mem_Ico.mp (hs hz)).1))
    _ = s.card/D := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast
      (show s.card ≤ D from by simpa [two_mul] using card_le_card hs))

/-- Dilation of the frequency set by h allows a Fourier window of length hD.
The short mean saves an additional half power on its fourth-moment term. -/
theorem moving_rough_fixed_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ))) := by
  obtain ⟨C,hC,hshort⟩ := elliott_rough_short_mean hmrt
  obtain ⟨K,hK,hfour⟩ := weighted_rough_fourier hM
  refine ⟨4+3*C*K,by positivity,?_⟩
  filter_upwards [hshort,hfour,eventually_ge_atTop (10:ℝ)] with L hm hs hL
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hDr : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD₀
  have hDp : 0 < D := by exact_mod_cast hDr
  have hYp : 0 < Y := by exact_mod_cast (show 0 < (Y:ℝ) by linarith)
  have hr : 0 < (h:ℝ) := by exact_mod_cast hh
  have hpow : 8*L ≤ L^(1000:ℝ) := by
    have hz : 8 ≤ L^(999:ℝ) := by
      apply (show (8:ℝ) ≤ L by linarith).trans (self_le_rpow_of_one_le hLm (by norm_num))
    calc
      _ ≤ L^((1:ℝ))*L^(999:ℝ) := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hz hLp.le
      _ = _ := by rw [← rpow_add hLp]; norm_num
  have hybig : exp (6*L) ≤ (Y:ℝ) := by
    rw [← le_log_iff_exp_le (by exact_mod_cast hYp)]
    have hhlog := log_le_log hX (by linarith only [hXY] : X ≤ (Y:ℝ)*2)
    rw [log_mul (by exact_mod_cast hYp.ne') (by norm_num)] at hhlog
    linarith only [hhlog,hpow,hLX,log_two_lt_d9,hL]
  have heh : (h:ℝ) ≤ exp L := hhL.trans (by linarith only [add_one_le_exp L])
  have hdmax : (↑(h*D):ℝ) ≤ exp (3*L) := by
    rw [Nat.cast_mul,show 3*L=L+2*L by ring,exp_add]
    gcongr
  have hdmin : exp (L^(199/200:ℝ))/2 ≤ (↑(h*D):ℝ) := hD₀.trans
    (by exact_mod_cast Nat.le_mul_of_pos_left D hh)
  let t := s.image (h*·)
  let w (k : ℕ) := a (k/h)/(k/h:ℕ)
  have inj : Set.InjOn (h*·) s := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  have hw (z : ℕ) : w (h*z) = a z/z := by simp [w,Nat.mul_div_cancel_left _ hh]
  have ht : t ⊆ Ico (h*D) (2*(h*D)) := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (hset hz)
    exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ hlo,by
      simpa only [mul_left_comm] using Nat.mul_lt_mul_of_pos_left hhi hh⟩
  have hmom := (hs D s h a (by exact_mod_cast hh.ne') hD₀ hset hrough ha).2
  have hpoly : trigSum t (fun k => (k:ℤ)) w =
      trigSum s (fun z => (h:ℤ)*z) (fun z => a z/z) := by
    simp only [t,trigSum,sum_image inj,hw,Nat.cast_mul]
  have hfour' : (∫ θ, ‖trigSum t (fun k => (k:ℤ)) w θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      (K*h)/((h*D:ℕ):ℝ)*L^(-(396:ℝ)/100) := by
    rw [hpoly,Nat.cast_mul,mul_comm K (h:ℝ),mul_div_mul_left _ _ hr.ne']
    simpa only [neg_div] using hmom
  have he (θ : ℝ) := hm X Y (h*D:ℕ) f hf hX hXY hYX hLX hMstar hdmin
    (hdmax.trans ((exp_le_exp.mpr (by linarith only [hL])).trans hybig)) θ
  have hshort' (θ : ℝ) : (∫ x in (0:ℝ)..Y, ‖shortSum (zeroAtOrigin f) θ (h*D:ℕ) x‖) ≤
      (C*L^(-(1/2:ℝ)))*Y*(h*D:ℕ)*L^(-(31:ℝ)/100) := by
    simp_rw [shortSum_zeroAtOrigin]
    apply (he θ).trans_eq
    rw [show -(81/100:ℝ)= -(1/2:ℝ)+ (-(31:ℝ)/100) by norm_num,rpow_add hLp]
    ring
  have hb := rough_progression_correlation b Y (h*D) hYp (Nat.mul_pos hh hDp)
    t w (zeroAtOrigin f) (fun n => conj (zeroAtOrigin g n)) ht (zeroAtOrigin_norm f hf.2.1)
    (fun n => by simpa using zeroAtOrigin_norm g hg n) hLm (by positivity : 0 ≤ K*(h:ℝ))
    (by positivity : 0 ≤ C*L^(-(1/2:ℝ))) hfour' hshort'
  have hcorr : (∑ v ∈ Icc 1 Y, ∑ k ∈ t, w k*(if (v:ZMod l)=b then zeroAtOrigin f v else 0) *
        conj (conj (zeroAtOrigin g (v+k)))) =
      ∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z)*(if (v:ZMod l)=b then f v else 0)*g (v+h*z) := by
    apply sum_congr rfl
    intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    rw [sum_image inj]
    apply sum_congr rfl
    intro z _
    simp [hw,zeroAtOrigin,hv'.ne']
  rw [hcorr] at hb
  have hmass : (∑ k ∈ t, ‖w k‖) ≤ 1 := by
    simpa only [t,sum_image inj,hw] using reciprocal_sum_le D hDp s a hset ha
  have hend : 2*((h*D:ℕ):ℝ)*(∑ k ∈ t, ‖w k‖)/Y ≤ 2*L^(-(21/20:ℝ)) := by
    calc
      _ ≤ 2*exp (3*L)*1/exp (6*L) := by gcongr
      _ = 2*exp (-(3*L)) := by rw [show -(3*L)=3*L-6*L by ring,exp_sub]; ring
      _ ≤ _ := by
        rw [rpow_def_of_pos hLp]
        gcongr
        linarith only [log_le_sub_one_of_pos hLp,hL]
  have heq : L^(-(1/2:ℝ))*L^(-(105:ℝ)/100) = L^(-(31/20:ℝ)) := by
    rw [← rpow_add hLp]; norm_num
  have h105 : -(105:ℝ)/100 = -(21/20:ℝ) := by norm_num
  apply hb.trans
  calc
    _ ≤ (2+3*(C*L^(-(1/2:ℝ)))*(K*h))*L^(-(105:ℝ)/100) + 2*L^(-(21/20:ℝ)) := add_le_add le_rfl hend
    _ = 4*L^(-(21/20:ℝ)) + (3*C*K)*(h*L^(-(31/20:ℝ))) := by
      rw [← heq,h105]
      ring
    _ ≤ _ := by
      have h₁ := mul_nonneg (show 0 ≤ 3*C*K by positivity) (rpow_nonneg hLp.le (-(21/20:ℝ)))
      have h₂ := mul_nonneg (show 0 ≤ (h:ℝ) by positivity) (rpow_nonneg hLp.le (-(31/20:ℝ)))
      linarith only [h₁,h₂]

/-- Summing the residue fibers costs at most the modulus. -/
theorem moving_rough_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b*z then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          l*(C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ)))) := by
  obtain ⟨C,hC,hest⟩ := moving_rough_fixed_residue hM hmrt
  refine ⟨C,hC,?_⟩
  filter_upwards [hest] with L hest
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  let term (z : ℕ) (c : ZMod l) := ∑ v ∈ Icc 1 Y,
    (a z/z)*(if (v:ZMod l)=c then f v else 0)*g (v+h*z)
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply split_shift_residues s (fun z => term z (b*z)*(Y:ℂ)⁻¹)
  intro k
  let t := s.filter (fun z : ℕ => (z:ZMod l)=k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b*z) = term z (b*k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b*z))*(Y:ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht : t ⊆ s := filter_subset ..
  have hres := hest X Y D h l (b*k) t a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL
    (ht.trans hset) (fun z hz => hrough z (ht hz)) (fun z hz => ha z (ht hz))
  rwa [sum_comm,div_eq_mul_inv] at hres

end
end AllScalesEPSElliott.HighFrequency
