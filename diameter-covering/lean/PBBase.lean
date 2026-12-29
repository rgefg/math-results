import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Complex

namespace PB

def quad (t : ℝ) (u : ℂ) : ℂ := 1-2*(t:ℂ)*u+u^2

def B (x y t θ δ : ℝ) : ℝ :=
  let u : ℂ := (1/3 : ℂ) * Complex.exp ((x-δ : ℝ) + (y+θ : ℝ) * Complex.I)
  (δ^2 - θ^2) / 15 + Real.log (1-t^2) / 2 - Real.log ‖quad t u‖ / 2

lemma quad_re (t : ℝ) (u : ℂ) :
    (quad t u).re = 1-t^2 + (u.re-t)^2 - u.im^2 := by
  simp only [quad, sq, add_re, sub_re, mul_re, mul_im, one_re, one_im,
    ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  ring

lemma ratio {D h : ℝ} {w : ℂ} (hd : 0 < D) (hh : 0 < h)
    (he : D ≤ h * w.re) :
    Real.log D - Real.log ‖w‖ ≤ h - 1 := by
  have ha := he.trans (mul_le_mul_of_nonneg_left (re_le_norm w) hh.le)
  have hw : 0 < ‖w‖ := by nlinarith
  rw [← Real.log_div hd.ne' hw.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hd hw)).trans
    (sub_le_sub_right ((div_le_iff₀ hw).mpr ha) 1)

end PB
