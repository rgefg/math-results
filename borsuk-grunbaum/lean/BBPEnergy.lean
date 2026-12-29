import BBPCore
noncomputable section
open MeasureTheory Filter
namespace BU.Arc
variable {n : ℕ} {f : E n → ℝ}

def D (f : E n → ℝ) (z : Z n) := (fderiv ℝ f z.1) z.2

theorem D_meas (f : E n → ℝ) : Measurable (D f) := by
  have h : Continuous (fun p : (E n →L[ℝ] ℝ) × E n => p.1 p.2) := by fun_prop
  exact h.measurable.comp (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)

theorem D_int (hl : LipschitzWith 10 f) : Integrable (fun z => D f z ^ 2) (μ n) := by
  apply ((lift_int (snd n) (ga_int n)).const_mul 100).mono'
  · exact ((D_meas f).pow_const _).aestronglyMeasurable
  filter_upwards with z
  have h : ‖fderiv ℝ f z.1‖ ≤ 10 := by
    simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀:=z.1) hl)
  have h' : ‖D f z‖ ≤ 10 * ‖z.2‖ :=
    ((fderiv ℝ f z.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hs := pow_le_pow_left₀ (norm_nonneg _) h' 2
  norm_num [Real.norm_eq_abs, mul_pow] at hs
  simpa only [sq_abs] using hs

theorem D_bound (hl : LipschitzWith 10 f) :
    (∫ z, D f z ^ 2 ∂μ n) ≤ 100 := by
  rw [integral_prod _ (D_int hl)]
  have hi := (D_int hl).integral_prod_left
  have ht : (∫ _ : E n, (100 : ℝ) ∂ga n) = 100 := by simp
  refine le_trans ?_ ht.le
  apply integral_mono hi (integrable_const _)
  intro x
  change (∫ y, (fderiv ℝ f x y)^2 ∂ga n) ≤ 100
  rw [ga_linear_sq]
  have h : ‖fderiv ℝ f x‖ ≤ 10 := by
    simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hl)
  nlinarith [norm_nonneg (fderiv ℝ f x)]

def G (f : E n → ℝ) (t : ℝ) (z : Z n) := -(D f (X t z, Y t z)) * f z.1

theorem G_meas (hl : LipschitzWith 10 f) (t : ℝ) : Measurable (G f t) :=
  ((D_meas f).comp (rot n t).measurable).neg.mul (hl.continuous.measurable.comp measurable_fst)

theorem G_bound (hl : LipschitzWith 10 f) (t : ℝ) (hi : Integrable (G f t) (μ n)) :
    |∫ z, G f t z ∂μ n| ≤ 100 + (1/4) * ∫ x, (f x)^2 ∂ga n := by
  have hd := lift_int (rot n t) (D_int hl)
  have hf := (lift_int (fst n) (ga_sq_lip hl)).const_mul (1/4)
  apply le_trans abs_integral_le_integral_abs
  refine le_trans (integral_mono hi.abs (hd.add hf) ?_) ?_
  · intro z
    change |-(D f (X t z, Y t z))*f z.1| ≤ D f (X t z, Y t z)^2 + 1/4 * f z.1^2
    rw [abs_mul, abs_neg, ← sq_abs (D f _), ← sq_abs (f _)]
    nlinarith [sq_nonneg (|D f (X t z, Y t z)| - |f z.1|/2)]
  · simp only [Pi.add_apply]
    rw [integral_add hd hf, integral_const_mul, lift_eq (rot n t) (D_int hl),
      lift_eq (fst n) (ga_sq_lip hl)]
    exact add_le_add_right (D_bound hl) _

end BU.Arc
