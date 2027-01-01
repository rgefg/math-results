import BBPPath
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory
namespace BU
namespace Arc

theorem mean_zero {n : ℕ} {f : E n → ℝ} (hl : LipschitzWith 10 f)
    (hme : (∫ x, f x ∂ga n) = 0) : (∫ x, (f x)^2 ∂ga n) ≤ 400 := by
  have ha : A f 0 = ∫ x, (f x)^2 ∂ga n := by
    simpa only [A, F, X, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, add_zero, sq] using
      (lift_eq (fst n) (ga_sq_lip hl))
  have hb : A f (Real.pi/2) = 0 := by
    simp only [A, F, X, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_smul,
      one_smul, zero_add]
    have he : (fun z : Z n => f z.2 * f z.1) = fun z => f z.1 * f z.2 := by
      funext z; exact mul_comm _ _
    rw [he, integral_prod_mul f f, hme, mul_zero]
  have hd : Differentiable ℝ (A f) := fun u => (A_der hl u).2.differentiableAt
  have hp : 0 < Real.pi / 2 := by positivity
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope (A f) hp hd.continuous.continuousOn
    hd.differentiableOn
  obtain ⟨hi, hd'⟩ := A_der hl t
  rw [hd'.deriv, ha, hb, sub_zero, eq_div_iff hp.ne'] at ht
  have hgt := G_bound hl t hi
  have hV : 0 ≤ ∫ x, (f x)^2 ∂ga n := integral_nonneg (fun _ => sq_nonneg _)
  have hgt' := (abs_le.mp hgt).1
  have hp' : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have h₁ := mul_le_mul_of_nonneg_right hgt' hp.le
  have h₂ := mul_le_mul_of_nonneg_left hp'
    (show 0 ≤ 100 + 1/4 * ∫ x, (f x)^2 ∂ga n by positivity)
  linarith only [ht, h₁, h₂]

end Arc

theorem ga_poincare (n : ℕ) (f : E n → ℝ) (hl : LipschitzWith 10 f) :
    (∫ x, (f x - ∫ y, f y ∂ga n)^2 ∂ga n) ≤ 10000 := by
  let g := fun x => f x - ∫ y, f y ∂ga n
  have hg : LipschitzWith 10 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [show dist (g x) (g y) = dist (f x) (f y) by
      unfold g; rw [dist_eq_norm, sub_sub_sub_cancel_right, dist_eq_norm]]
    exact hl.dist_le_mul _ _
  have hm : (∫ x, g x ∂ga n) = 0 := by
    unfold g
    rw [integral_sub (ga_int_lip hl) (integrable_const _)]
    simp
  exact (Arc.mean_zero hg hm).trans (by norm_num)

#print axioms ga_prob
#print axioms ga_iso
#print axioms ga_int
#print axioms ga_moment
#print axioms ga_rot
#print axioms ga_poincare
end BU
