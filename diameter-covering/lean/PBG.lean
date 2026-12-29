import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

noncomputable section
open Complex Set Metric

namespace PB

def g (z : ℂ) : ℂ :=
  -(0.05 : ℝ) * z - (1.7 : ℝ)*z^3 + (1.03 : ℝ)*z^4 - (0.12 : ℝ)*z^5

def h (z : ℂ) : ℂ :=
  (0.0005 : ℝ) * (-(0.0625 : ℝ) - (0.5 : ℝ)*z - (0.125 : ℝ)*z^2)

lemma norm_eq {z : ℂ} (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  have e := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at e
  nlinarith

private lemma scalar_est {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0.02 ≤ -1.92*x^5+8.24*x^4-4.4*x^3-6.24*x^2+4.45*x+0.03 := by
  have hp : 0 ≤ -192*x^4+824*x^3-440*x^2-624*x+445 := by
    have h1 : 0 ≤ (1-(x-0.9)^2) := by nlinarith
    have h2 : 0 ≤ (x-0.9)+1 := by linarith
    nlinarith only [mul_nonneg h1 (sq_nonneg (x-0.9)), mul_nonneg h2 (sq_nonneg (x-0.9)),
      sq_nonneg (x-0.9+0.026448), sq_nonneg (x-0.9)]
  nlinarith only [mul_nonneg hx hp]

lemma g_re (z : ℂ) : (g z).re =
    -0.05*z.re - 1.7*(z.re^3 - 3*z.re*z.im^2) +
      1.03*(z.re^4 - 6*z.re^2*z.im^2 + (z.im^2)^2) -
      0.12*(z.re^5 - 10*z.re^3*z.im^2 + 5*z.re*(z.im^2)^2) := by
  simp only [g, pow_succ, pow_zero, one_mul, sub_re, add_re, mul_re, mul_im, neg_re, neg_im,
     ofReal_re, ofReal_im]
  ring

lemma g_boundary {z : ℂ} (hz : ‖z‖ = 1) (hx : 0 ≤ z.re) :
    z.im^2 - z.re^2 + 0.02 ≤ (g z).re := by
  have he : z.im^2 = 1-z.re^2 := by linarith [norm_eq hz]
  rw [g_re,he]
  nlinarith only [scalar_est hx ((re_le_norm z).trans hz.le)]

lemma g_diameter {z : ℂ} (hz : z.re = 0) : 0 ≤ (g z).re := by
  rw [g_re,hz]
  nlinarith [sq_nonneg (z.im^2)]

lemma h_re {z : ℂ} (hz : ‖z‖ = 1) :
    (h z).re = 0.0005 * (0.0625 - 0.5*z.re - 0.25*z.re^2) := by
  simp only [h, sq, sub_re, add_re, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im]
  nlinarith [norm_eq hz]

lemma h_left {z : ℂ} (hz : ‖z‖ = 1) (hx : z.re ≤ 0) :
    0.00003 ≤ (h z).re := by
  have hl : -1 ≤ z.re := (abs_le.mp ((abs_re_le_norm z).trans hz.le)).1
  rw [h_re hz]
  nlinarith

lemma h_right {z : ℂ} (hz : ‖z‖ = 1) (hx : 0 ≤ z.re) :
    (g ((0.01 : ℝ) * z)).re + 0.00002 ≤ (h z).re := by
  have hl : z.re ≤ 1 := (re_le_norm z).trans hz.le
  let w : ℂ := (0.01 : ℝ) * z
  have hw : ‖w‖ = 0.01 := by
    dsimp [w]
    rw [norm_mul,hz,Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.01)]
    ring
  have hwr : w.re = 0.01 * z.re := by simp [w,mul_re]
  have h3 := (abs_le.mp (abs_re_le_norm (w^3))).1
  have h4 := (abs_le.mp (abs_re_le_norm (w^4))).2
  have h5 := (abs_le.mp (abs_re_le_norm (w^5))).1
  rw [norm_pow,hw] at h3 h4 h5
  change (g w).re + 0.00002 ≤ (h z).re
  rw [h_re hz]
  simp only [g, sub_re, add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, hwr]
  nlinarith

end PB
