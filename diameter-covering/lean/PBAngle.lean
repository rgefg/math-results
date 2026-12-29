import PBBase

noncomputable section
open Complex

namespace PB

lemma cosine (θ : ℝ) :
    1 ≤ (1+θ^2/8) * ((7+(Real.cos θ)^2)/8) := by
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h₂ : 0 ≤ 3 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h₃ : 0 ≤ θ^2 - 2*(1-Real.cos θ) := by linarith
  nlinarith only [mul_nonneg h₃ (by positivity : 0 ≤ 7+(Real.cos θ)^2),
    mul_nonneg h₂ (sq_nonneg (1-Real.cos θ))]

lemma quad_angle (t θ : ℝ) :
    (1-t^2) * ((7+(Real.cos θ)^2)/8) ≤
      (quad t ((1/3:ℂ) * Complex.exp (θ*I))).re := by
  let c := Real.cos θ
  have h₁ : ((1/3:ℂ)*Complex.exp (θ*I)).re = c/3 := by
    rw [show (1/3:ℂ) = ((1/3:ℝ):ℂ) by norm_num,mul_re,ofReal_re,ofReal_im,
      exp_ofReal_mul_I_re]
    unfold c
    ring
  have h₂ : ((1/3:ℂ)*Complex.exp (θ*I)).im = Real.sin θ/3 := by
    rw [show (1/3:ℂ) = ((1/3:ℝ):ℂ) by norm_num,mul_im,ofReal_re,ofReal_im,
      exp_ofReal_mul_I_im]
    ring
  have h₃ : (Real.sin θ)^2 = 1-c^2 := by unfold c; linarith [Real.sin_sq_add_cos_sq θ]
  rw [quad_re,h₁,h₂,div_pow,h₃]
  change (1-t^2) * ((7+c^2)/8) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 7+c^2)
  nlinarith only [sq_nonneg (3*(7+c^2)*t-8*c), sq_nonneg (1-c^2)]

lemma angle_aux (t θ : ℝ) (ht : t^2 < 1) :
    B 0 0 t θ 0 ≤ -(θ^2 / 240) := by
  have hp : 0 < 1-t^2 := by linarith
  have hq : 0 < 1+θ^2/8 := by positivity
  have ha : 1-t^2 ≤ (1+θ^2/8) * (quad t ((1/3:ℂ) * Complex.exp (θ*I))).re := by
    have h₁ := mul_le_mul_of_nonneg_left (cosine θ) hp.le
    have h₂ := mul_le_mul_of_nonneg_left (quad_angle t θ) hq.le
    linarith
  simp only [B, sub_zero, ofReal_zero, zero_add]
  linarith [ratio hp hq ha]

theorem angle_estimate (t θ : ℝ) (ht : |t| ≤ Real.sqrt (1/3)) :
    B 0 0 t θ 0 ≤ -(θ^2 / 240) := by
  apply angle_aux
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  nlinarith [sq_abs t, abs_nonneg t]

theorem angle_strict (t θ : ℝ) (ht : t^2 < 1) (hne : t ≠ 1/3 ∨ θ ≠ 0) :
    B 0 0 t θ 0 < 0 := by
  by_cases h : θ = 0
  · subst θ
    have hw : (1-t^2) < ‖quad t (1/3)‖ := by
      apply lt_of_lt_of_le _ (re_le_norm _)
      rw [quad_re]
      have he := hne.resolve_right (not_not.mpr rfl)
      have hs : 0 < (t-1/3)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
      norm_num
      nlinarith
    have hlog := Real.log_lt_log (by linarith : 0 < 1-t^2) hw
    norm_num [B]
    linarith
  · have he := sq_pos_of_ne_zero h
    linarith [angle_aux t θ ht]

#print axioms angle_estimate

end PB
