import BBBase
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace BU

set_option maxHeartbeats 700000 in
theorem ga_moment (n : ℕ) : (∫ x : E n, ‖x‖^2 ∂ga n) = n := by
  let F := fun (a : ℝ) (x : E n) => Real.exp (-(a ^ 2 / 2) * ‖x‖ ^ 2)
  let G := fun (a : ℝ) (x : E n) => -(a * ‖x‖^2) * F a x
  have hG (a : ℝ) (x : E n) : HasDerivAt (fun b => F b x) (G a x) a := by
    unfold G F
    convert ((((hasDerivAt_id' a).pow 2).div_const 2).neg.mul_const (‖x‖^2)).exp using 1
    ring
  let B := fun x : E n => 32 * F (1/4) x
  have hB (x : E n) (a : ℝ) (ha : a ∈ Metric.ball (1:ℝ) (1/2)) :
      ‖G a x‖ ≤ B x := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha
    have ha₁ : (1:ℝ)/2 < a := by linarith
    have ha₂ : a ≤ 2 := by linarith
    have ha₃ : (1:ℝ)/4 ≤ a^2 := by nlinarith
    unfold G B F
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have h : (‖x‖^2) / 16 ≤ Real.exp (‖x‖^2 / 16) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    calc
      _ ≤ 32 * Real.exp (‖x‖^2 / 16) * Real.exp (-(a^2 / 2) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖x‖]) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right ha₃ (sq_nonneg ‖x‖), sq_nonneg ‖x‖]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (E n))) (F := F) (F' := G) (bound := B) (x₀ := (1:ℝ))
    (by norm_num : (0:ℝ)<1/2)
    (Eventually.of_forall (fun _ => by unfold F; apply Continuous.aestronglyMeasurable; fun_prop))
    (rawInt n 1 one_pos)
    (by unfold G F; apply Continuous.aestronglyMeasurable; fun_prop)
    (ae_of_all _ hB)
    ((rawInt n (1/4) (by norm_num)).const_mul 32)
    (ae_of_all _ (fun x a _ => hG a x))
  let C := Real.sqrt (2 * Real.pi)
  have heq : (fun a => ∫ x : E n, F a x) =ᶠ[𝓝 (1:ℝ)] (fun a => C^n / a^n) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with a ha
    exact (rawGauss n a ha).trans (div_pow _ _ _)
  have hd' : HasDerivAt (fun a : ℝ => C^n / a^n) (-(n : ℝ) * C^n) 1 := by
    convert (hasDerivAt_const (1:ℝ) (C^n)).div ((hasDerivAt_id' (1:ℝ)).pow n) (by simp) using 1
    simp
    ring
  have hi := (hd.2.congr_of_eventuallyEq heq.symm).unique hd'
  rw [ga_integral]
  have hf : (fun x : E n => density x * ‖x‖^2) =
      fun x => (-1/C^n)*G 1 x := by
    funext x
    unfold density G F C
    ring_nf
  rw [hf, integral_const_mul, hi]
  have hc : 0 < C := by unfold C; positivity
  field_simp

theorem ga_int (n : ℕ) : Integrable (fun x : E n => ‖x‖^2) (ga n) := by
  cases n with
  | zero =>
    have heq : (fun x : E 0 => ‖x‖^2) = fun _ => (0:ℝ) := by
      funext x
      rw [Subsingleton.elim x 0]
      simp
    rw [heq]
    exact integrable_const _
  | succ n =>
    apply Integrable.of_integral_ne_zero
    rw [ga_moment]
    positivity

end BU
