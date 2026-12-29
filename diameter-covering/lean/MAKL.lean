import MARec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 600000

theorem kl_scalar {u v c : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    2*c*(u * log (u/v) - u + v) ≤ (u-v)^2 := by
  let f (x : ℝ) := (u-x)^2 - 2*c*(u*(log u - log x)-u+x)
  let g (x : ℝ) := 2*(x-u)*(1-c/x)
  have hd : ∀ x, c ≤ x → HasDerivAt f (g x) x := by
    intro x hx
    have hx' := ne_of_gt (hc.trans_le hx)
    have h1 := ((hasDerivAt_id' x).const_sub u).pow 2
    have h2 := (((((Real.hasDerivAt_log hx').const_sub (log u)).const_mul u).sub_const u).add
      (hasDerivAt_id' x)).const_mul (2*c)
    convert h1.sub h2 using 1
    unfold g
    field_simp
    <;> ring
  have hz : f u = 0 := by simp [f]
  have hn : f u ≤ f v := by
    rcases lt_trichotomy u v with hlt|he|hgt
    · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hlt
        (fun y hy => (hd y (hu.trans hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hd y (hu.trans hy.1.le))
      have h1 := hu.trans hx.1.le
      have h2 : 0 ≤ g x := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1.le))
        (sub_nonneg.mpr ((div_le_one (hc.trans_le h1)).mpr h1))
      rw [he,le_div_iff₀ (sub_pos.mpr hlt)] at h2
      linarith
    · exact he ▸ le_rfl
    · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hgt
        (fun y hy => (hd y (hv.trans hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hd y (hv.trans hy.1.le))
      have h1 := hv.trans hx.1.le
      have h2 : g x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hx.2.le))
        (sub_nonneg.mpr ((div_le_one (hc.trans_le h1)).mpr h1))
      rw [he,div_le_iff₀ (sub_pos.mpr hgt)] at h2
      linarith
  rw [Real.log_div (hc.trans_le hu).ne' (hc.trans_le hv).ne']
  exact sub_nonneg.mp (hz ▸ hn : 0 ≤ f v)

theorem step_sq (hn : (0:ℝ) < n) (θ : ℝ) (y m : E n) :
    (∑ w, (step θ y w - step θ m w)^2) = θ^2/(2*(n:ℝ)^2) * ‖y-m‖^2 := by
  rw [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [step,sign_true,sign_false,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  field_simp
  <;> ring

theorem step_lower {y : E n} (hy : ∀ j, |θ*y j| ≤ b) (w : Obs n) :
    (1-b)/(2*(n:ℝ)) ≤ step θ y w := by
  have hs : |sign w.2 * (θ*y w.1)| ≤ b := by rw [abs_mul,sign_abs,one_mul]; exact hy _
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hs).1]) (by positivity)

theorem kl_bound (hn : (0:ℝ) < n) (hb : b < 1) {y m : E n}
    (hy : ∀ j, |θ*y j| ≤ b) (hm : ∀ j, |θ*m j| ≤ b) :
    kl θ y m ≤ Δ n θ * ‖y-m‖^2 / (2*(1-b)) := by
  have hc : 0 < (1-b)/(2*(n:ℝ)) := div_pos (sub_pos.mpr hb) (by positivity)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    kl_scalar hc (step_lower hy w) (step_lower hm w))
  rw [step_sq hn,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    sum_step hn,sum_step hn,sub_add_cancel] at hs
  unfold kl Δ
  have h1 := sub_pos.mpr hb
  field_simp at hs ⊢
  rw [div_le_div_iff₀ (by positivity : 0 < 2*(n:ℝ)) (by positivity)] at hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  linarith

include h hp
theorem unitInfo_bound : unitInfo x p θ ≤ Δ n θ * var x p / (2*(1-b)) := by
  unfold unitInfo var
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (kl_bound h.npos h.blt (h.small i) (avg_small h hp)) (hp.nonneg _)

theorem info_step (k : ℕ) :
    info x p θ (k+1) - info x p θ k ≤ Δ n θ * n * v x p θ k / (2*(1-b)) := by
  induction k generalizing p with
  | zero =>
    rw [info_rec h hp,info_zero h hp]
    simp only [info_zero h (upd_law h hp _),mul_zero,Finset.sum_const_zero,add_zero,sub_zero]
    rw [v,V_zero hp,mul_assoc,mul_div_cancel₀ _ h.npos.ne']
    exact unitInfo_bound h hp
  | succ k ih =>
    rw [info_rec h hp (k+1),info_rec h hp k,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
      v_rec h hp k,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro w _
    rw [← mul_sub,mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ih (upd_law h hp w)) (pred_pos h hp w).le

#print axioms info_step
end MM
