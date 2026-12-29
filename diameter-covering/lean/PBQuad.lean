import PBBase
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Complex

namespace PB

def u (x y θ δ : ℝ) : ℂ :=
  (1/3 : ℂ) * Complex.exp ((x-δ : ℝ) + (y+θ : ℝ) * Complex.I)

def C (x y t θ δ : ℝ) : ℝ :=
  (δ^2 - θ^2) / 15 + Real.log (max (2/3) (1-t^2)) / 2 -
    Real.log ‖quad t (u x y θ δ)‖ / 2

lemma C_eq (x y t θ δ : ℝ) (ht : t^2 ≤ 1/3) : C x y t θ δ = B x y t θ δ := by
  unfold C
  rw [max_eq_right (by linarith : 2/3 ≤ 1-t^2)]
  rfl

lemma den_lower {t : ℝ} (ht : |t| ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 0.5) :
    (1-‖w‖)^2 ≤ ‖quad t w‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [quad_re]
  have h₁ := Complex.abs_re_le_norm w
  have h₂ : 0 ≤ 1-‖w‖-|w.re| := by linarith
  have h₃ : t*w.re ≤ |w.re| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg w.re)
  have h₄ := Complex.normSq_eq_norm_sq w
  rw [normSq_apply] at h₄
  nlinarith only [mul_nonneg h₂ (sub_nonneg.mpr h₁),h₃,h₄,sq_abs w.re]

lemma u_norm (x y θ δ : ℝ) :
    ‖u x y θ δ‖ = Real.exp (x-δ)/3 := by
  have c : ‖(1/3:ℂ)‖ = 1/3 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    exact Complex.norm_of_nonneg (by norm_num)
  rw [u, norm_mul, c, Complex.norm_exp]
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  ring

lemma u_small {x y θ δ : ℝ} (hx : x-δ ≤ 0.1) : ‖u x y θ δ‖ ≤ 0.4 := by
  rw [u_norm]
  have h := Real.add_one_le_exp (-(x-δ))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  nlinarith [Real.exp_pos (x-δ)]

lemma u_one {x y θ : ℝ} (hx : x ≤ 0.001) : ‖u x y θ 1‖ ≤ 0.124 := by
  rw [u_norm]
  have h₁ : 2.7 ≤ Real.exp (1-x) := by
    rw [sub_eq_add_neg,Real.exp_add]
    have hm : 0.999 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    exact le_trans (by norm_num : (2.7:ℝ) ≤ 2.7182818283 * 0.999)
      (mul_le_mul Real.exp_one_gt_d9.le hm (by norm_num) (Real.exp_pos _).le)
  rw [show x-1= -(1-x) by ring,Real.exp_neg, ← one_div]
  have h₂ : 1/Real.exp (1-x) ≤ 0.372 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  linarith

lemma outside_log {w : ℂ} (hw : 0.876^2 ≤ ‖w‖) :
    Real.log (2/3) - Real.log ‖w‖ ≤ -0.134 := by
  have h₁ : 0 < ‖w‖ := by linarith
  have h₂ : (2/3)/‖w‖ ≤ 0.933^2 := (div_le_iff₀ h₁).mpr (by linarith)
  rw [← Real.log_div (by norm_num) h₁.ne']
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.933)]

lemma outside_bound (x y t θ : ℝ) (hx : x ≤ 0.001) (ht : |t| ≤ 1)
    (ht' : 1/3 ≤ t^2) : C x y t θ 1 ≤ -0.0003 := by
  have h₁ : ‖u x y θ 1‖ ≤ 0.124 := u_one hx
  have h₂ := den_lower ht (by linarith : ‖u x y θ 1‖ ≤ 0.5)
  have h₃ := outside_log (show 0.876^2 ≤ ‖quad t (u x y θ 1)‖ by nlinarith)
  unfold C
  rw [max_eq_left (by linarith : 1-t^2 ≤ 2/3)]
  nlinarith

end PB
