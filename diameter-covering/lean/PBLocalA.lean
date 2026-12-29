import PBBase

noncomputable section
open Complex

namespace PB

lemma lin_err {x t b d R : ℝ} (hb : b = x+1-3*t) (hx : 0 ≤ x)
    (ht : t ≤ 1/3) (hR : R = b^2+d^2) (hsmall : R ≤ 0.000000000000000000000001)
    {u : ℂ} (hu : u = (1/3 : ℂ)*Complex.exp ((x+15*b : ℝ)+(d:ℂ)*I)) :
    |3*u.re-3*t-16*b| ≤ 256*R ∧ |3*u.im-d| ≤ 256*R := by
  let z : ℂ := ((x+15*b : ℝ) : ℂ)+(d:ℂ)*I
  have hr : z.re = x+15*b := by simp [z]
  have hi : z.im = d := by simp [z]
  have hs : ‖z‖^2 ≤ 256*R := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
    have hxb : x ≤ b := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (show 0 ≤ x+31*b by linarith)]
  have hz : ‖z‖ ≤ 1 := by nlinarith
  have he := (Complex.norm_exp_sub_one_sub_id_le hz).trans hs
  have hr' := (abs_re_le_norm _).trans he
  have hi' := (abs_im_le_norm _).trans he
  rw [sub_re, sub_re, one_re, hr] at hr'
  rw [sub_im, sub_im, one_im, hi] at hi'
  have hu' : 3*u = Complex.exp z := by rw [hu, ← mul_assoc]; norm_num [z]
  rw [← hu', mul_re, re_ofNat, im_ofNat] at hr'
  rw [← hu', mul_im, re_ofNat, im_ofNat] at hi'
  constructor
  · rwa [show 3*u.re-3*t-16*b = (3*u.re-0*u.im-1)-(x+15*b) by linarith]
  · simpa using hi'

lemma qerr {b d R a c : ℝ} (hR : R = b^2+d^2) (hsmall : R ≤ 0.000000000000000000000001)
    (hb : |b| ≤ 0.00000000000002) (hd : |d| ≤ 0.00000000000002)
    (ha : |3*a-16*b| ≤ 256*R) (hc : |3*c-d| ≤ 256*R) :
    (256*b^2-d^2)/9-0.00000001*R ≤ a^2-c^2 := by
  have hr : 0 ≤ R := by rw [hR]; positivity
  have h₁ := mul_le_mul hb ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hd hc (abs_nonneg _) (by norm_num)
  have h₃ : |3*c-d| ≤ 0.000000000001 := by linarith
  have h₄ := mul_le_mul h₃ hc (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂
  rw [← sq, sq_abs] at h₄
  nlinarith only [hr,(abs_le.mp h₁).1,(abs_le.mp h₂).2,h₄,sq_nonneg (3*a-16*b)]

lemma quad_err {x t b d R : ℝ} (hb : b = x+1-3*t) (hx : 0 ≤ x) (ht : t ≤ 1/3)
    (hR : R = b^2+d^2) (hsmall : R ≤ 0.000000000000000000000001)
    (hb' : |b| ≤ 0.00000000000002) (hd : |d| ≤ 0.00000000000002) :
    1-t^2+(256*b^2-d^2)/9-0.00000001*R ≤
    (quad t ((1/3 : ℂ)*Complex.exp ((x+15*b : ℝ)+(d:ℂ)*I))).re := by
  let u := (1/3 : ℂ)*Complex.exp ((x+15*b : ℝ)+(d:ℂ)*I)
  have h := lin_err hb hx ht hR hsmall (u := u) rfl
  have ha : |3*(u.re-t)-16*b| ≤ 256*R := by rw [mul_sub]; exact h.1
  have he := qerr hR hsmall hb' hd ha h.2
  change _ ≤ (quad t u).re
  rw [quad_re]
  linarith

end PB
