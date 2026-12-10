import AllScalesEPSElliott.Stage2Elliott.UniformRate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AllScalesEPSElliott
open Finset Real
noncomputable section

/-- A common lower bound at both prefix endpoints. The character and height
ranges use 2X and the prime cutoff uses X/2. -/
def ElliottIntervalDistanceLower (f : ℕ → ℂ) (X m : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (log (2*(2*X)^2))^(1/125:ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (2*X)^2 →
      m ≤ squaredDistance f (twistedChar χ t) (X/2)

/-- The exact sum on X < n ≤ X+H. This convention makes prefix subtraction exact. -/
def elliottIntervalSum (f g : ℕ → ℂ) (X H : ℝ) (h l : ℕ) (b : ℤ) :=
  ∑ n ∈ Ioc ⌊X⌋₊ ⌊X+H⌋₊, if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f n*g (n+h) else 0

private theorem common_distance_le {f : ℕ → ℂ} {X Y m : ℝ} (hX : 3 ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ 2*X) (hf : IsOneBoundedMultiplicative f)
    (hcommon : ElliottIntervalDistanceLower f X m) : m ≤ elliottMStar f Y := by
  have h₁ : 0 < X := by linarith
  have h₂ := h₁.trans_le hXY
  have hcond : 1 ≤ (log (2 * Y^2))^(1/125:ℝ) :=
    one_le_rpow ((le_log_iff_exp_le (by positivity)).mpr (exp_one_lt_three.le.trans
      (by nlinarith only [hX,hXY,sq_nonneg (Y-1)]))) (by norm_num)
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using hcond,1,0,by simpa only [abs_zero] using sq_nonneg Y,rfl⟩
  · rintro x ⟨q,hq,hq',χ,t,ht,rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    have hYY : Y^2 ≤ (2*X)^2 := pow_le_pow_left₀ h₂.le hY _
    have hcap : (q:ℝ) ≤ (log (2*(2*X)^2))^(1/125:ℝ) := by
      apply hq'.trans
      gcongr
      exact log_nonneg (by nlinarith only [hX,hXY,sq_nonneg (Y-1)])
    have hc := hcommon q hq hcap χ t (ht.trans hYY)
    exact hc.trans (squaredDistance_mono_of_bounded f _ (fun p hp => hf.2.1 _ hp.pos)
      (norm_twistedChar_le χ t) (by linarith : X/2 ≤ Y/2))

private theorem interval_prefix_split (f g : ℕ → ℂ) (X H : ℝ) (hH : 0 ≤ H)
    (h l : ℕ) (b : ℤ) :
    elliottIntervalSum f g X H h l b =
      elliottProgressionSum f g (X+H) h l b - elliottProgressionSum f g X h l b := by
  unfold elliottIntervalSum elliottProgressionSum
  have hN := Nat.floor_mono (show X ≤ X+H by linarith)
  have hun : Icc 1 ⌊X+H⌋₊ = Icc 1 ⌊X⌋₊ ∪ Ioc ⌊X⌋₊ ⌊X+H⌋₊ := by ext; simp; omega
  rw [hun,sum_union (disjoint_left.mpr (fun n hn hs => (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hs).1))]
  abel

private theorem interval_norm_bound {A lam C δ : ℝ} (hA : 0 < A) (hlam : 0 < lam)
    (hC : 0 ≤ C) (rate : ElliottUnnormalizedRate A lam C) {X H : ℝ}
    (hX : 3 ≤ X) (hH : 0 ≤ H) (hHX : H ≤ X) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (hcommon : ElliottIntervalDistanceLower f X (δ*log (log X))) (h l : ℕ) (b : ℤ)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ (log X)^(min (1/A) (δ/40)/100))
    (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ (log X)^(lam*min (1/A) (δ/40)/2)) :
    (l:ℝ)*‖elliottIntervalSum f g X H h l b‖ ≤ 3*C*X*(log X)^(-(lam*min (1/A) (δ/40)/2)) := by
  let σ := min (1/A) (δ/40)
  let K := (log X)^σ
  let c₀ := lam*σ/2
  have hx : 0 < X := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hx).mpr (exp_one_lt_three.le.trans hX)
  have hlogp := zero_lt_one.trans_le hlog
  have hK : 0 < K := rpow_pos_of_pos hlogp _
  have hprefix (Y : ℝ) (hXY : X ≤ Y) (hY : Y ≤ 2*X) :
      ‖elliottProgressionSum f g Y h l b‖ ≤ C*Y*K^(-lam) := by
    have hp := hx.trans_le hXY
    have hs : K ≤ elliottScaleL A (1/40) f Y := by
      apply le_min
      · exact (rpow_le_rpow_of_exponent_le hlog (min_le_left ..)).trans
          (rpow_le_rpow hlogp.le (log_le_log hx hXY) (by positivity))
      · rw [show K=exp (log (log X)*σ) by exact rpow_def_of_pos hlogp σ,exp_le_exp]
        have hc := common_distance_le hX hXY hY hf hcommon
        have hm := mul_le_mul_of_nonneg_left (min_le_right (1/A) (δ/40)) (log_nonneg hlog)
        dsimp [σ] at *
        linarith only [hc,hm]
    have hhK : (h:ℝ) ≤ K^(1/100:ℝ) := by
      dsimp only [K]
      rw [← rpow_mul hlogp.le,show σ*(1/100)=σ/100 by ring]
      exact hh'
    have hb := rate Y (hX.trans hXY) f g hf hg h l b hh
      (hhK.trans (rpow_le_rpow hK.le hs (by norm_num))) hl
    have hr := mul_le_mul_of_nonneg_left (antitoneOn_rpow_Ioi_of_exponent_nonpos
      (neg_nonpos.mpr hlam.le) hK (hK.trans_le hs) hs) hC
    have hb' := hb.trans hr
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hp] at hb'
    change _ ≤ C*K^(-lam)*Y at hb'
    linarith only [hb']
  have h₁ := hprefix X le_rfl (by linarith)
  have h₂ := hprefix (X+H) (by linarith) (by linarith)
  rw [interval_prefix_split f g X H hH]
  have hscale : K^(-lam)*(log X)^c₀ = (log X)^(-c₀) := by
    dsimp only [K,c₀]
    rw [← rpow_mul hlogp.le,← rpow_add hlogp]
    congr 1
    ring
  have hpow : 0 ≤ K^(-lam) := rpow_nonneg hK.le _
  have ht : ‖elliottProgressionSum f g (X+H) h l b - elliottProgressionSum f g X h l b‖ ≤
      3*C*X*K^(-lam) := by
    refine (norm_sub_le ..).trans ((add_le_add h₂ h₁).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHX hC) hpow]
  calc
    _ ≤ (log X)^c₀*(3*C*X*K^(-lam)) := mul_le_mul hl' ht (norm_nonneg _) (rpow_nonneg hlogp.le _)
    _ = 3*C*X*(K^(-lam)*(log X)^c₀) := by ring
    _ = _ := by rw [hscale]

/-- With a common distance δ log log X, c₀ is the normalized prefix exponent.
A dyadic interval keeps c₀, and the near-full interval keeps c₀/2. -/
def ElliottIntervalDecay (A lam C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → let σ := min (1/A) (δ/40)
    let c₀ := lam*σ/2
    0 < c₀ ∧ ∀ (X : ℝ), 3 ≤ X → ∀ (f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      IsOneBoundedMultiplicative g → ElliottIntervalDistanceLower f X (δ*log (log X)) →
      ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h:ℝ) ≤ (log X)^(σ/100) → 1 ≤ l → (l:ℝ) ≤ (log X)^c₀ →
        (l/X)*‖elliottIntervalSum f g X X h l b‖ ≤ 3*C*(log X)^(-c₀) ∧
        ∀ H : ℝ, X*(log X)^(-c₀/2) ≤ H → H ≤ X →
          (l/H)*‖elliottIntervalSum f g X H h l b‖ ≤ 3*C*(log X)^(-c₀/2)

theorem dyadic_and_near_full_interval_elliott_of_rate {A lam C : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hC : 0 ≤ C) (rate : ElliottUnnormalizedRate A lam C) :
    ElliottIntervalDecay A lam C := by
  intro δ hδ σ c₀
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hc : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨hc,?_⟩
  intro X hX f g hf hg hcommon h l b hh hh' hl hl'
  have hx : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hbound (H : ℝ) (hH : 0 ≤ H) (hHX : H ≤ X) :=
    interval_norm_bound hA hlam hC rate hX hH hHX f g hf hg hcommon h l b hh hh' hl hl'
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [hbound X hx.le le_rfl]
  · intro H hlo hhi
    have hH := (mul_pos hx (rpow_pos_of_pos hlog _)).trans_le hlo
    have hpow : (log X)^(-c₀/2)*(log X)^(-c₀/2) = (log X)^(-c₀) := by
      rw [← rpow_add hlog]
      congr 1
      ring
    rw [div_mul_eq_mul_div,div_le_iff₀ hH]
    apply (hbound H hH.le hhi).trans
    change 3*C*X*(log X)^(-c₀) ≤ _
    rw [← hpow]
    have hm := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 3*C*(log X)^(-c₀/2) by positivity)
    linarith only [hm]

end
end AllScalesEPSElliott
