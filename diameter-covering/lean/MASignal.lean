import MAAv
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 600000

def dir (w : Obs n) : E n := EuclideanSpace.single w.1 (sign w.2)
def noise (θ : ℝ) (m : E n) (w : Obs n) : E n :=
  EuclideanSpace.single w.1 (sign w.2 - θ*m w.1)

theorem av_noise (hn : (0:ℝ) < n) (θ : ℝ) (m y z : E n) :
    av (step θ y) (fun w => ⟪z,noise θ m w⟫) = θ/n * ⟪z,y-m⟫ := by
  rw [av,Fintype.sum_prod_type,PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp [step,noise,EuclideanSpace.inner_single_right,sign]
  field_simp
  <;> ring

theorem av_dir (hn : (0:ℝ) < n) (θ : ℝ) (y z : E n) :
    av (step θ y) (fun w => ⟪z,dir w⟫) = θ/n * ⟪z,y⟫ := by
  simpa only [noise,dir,PiLp.zero_apply,mul_zero,sub_zero] using av_noise hn θ 0 y z

include h hp

theorem signal :
    av (pred x p θ) (fun w => ⟪avg x (upd x p θ w),noise θ (avg x p) w⟫) =
      θ/n * var x p := by
  simp only [← av_inner x]
  rw [av_upd h hp (fun w i => ⟪x i,noise θ (avg x p) w⟫)]
  simp only [av_noise h.npos,inner_sub_right,real_inner_self_eq_norm_sq,av_scale,av_sub,av_inner,
    var_eq x hp]

theorem signal_dir :
    av (pred x p θ) (fun w => ⟪avg x (upd x p θ w)-avg x p,dir w⟫) = θ/n * var x p := by
  simp only [inner_sub_left,av_sub,← av_inner x]
  rw [av_upd h hp (fun w i => ⟪x i,dir w⟫)]
  simp_rw [av_inner x p]
  unfold pred
  simp only [av_dir h.npos,real_inner_self_eq_norm_sq,av_scale,var_eq x hp,mul_sub]

theorem gain :
    (θ/n * var x p)^2 ≤
      av (pred x p θ) (fun w => ‖avg x (upd x p θ w)-avg x p‖^2) := by
  rw [← signal_dir h hp]
  refine (av_sq (pred_law h hp) _).trans (av_mono (pred_law h hp) ?_)
  intro w
  dsimp
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (abs_real_inner_le_norm (avg x (upd x p θ w)-avg x p) (dir w)).trans_eq (by
    rw [dir,EuclideanSpace.norm_single,Real.norm_eq_abs,sign_abs,mul_one])

theorem v_drop_zero : Δ n θ * (v x p θ 0)^2 ≤ v x p θ 0 - v x p θ 1 := by
  have hn := h.npos
  have hk := gain h hp
  rw [eq_sub_iff_add_eq'.mpr (var_total h hp)] at hk
  simp only [v,V_zero hp,V_rec h hp 0,V_zero (upd_law h hp _),Δ]
  change θ^2 / n * (var x p / n)^2 ≤ var x p / n -
    av (pred x p θ) (fun w => var x (upd x p θ w))/n
  rw [← sub_div,le_div_iff₀ hn]
  apply le_trans _ hk
  apply le_of_eq
  field_simp; ring

theorem v_drop (k : ℕ) :
    Δ n θ * (v x p θ k)^2 ≤ v x p θ k - v x p θ (k+1) := by
  induction k generalizing p with
  | zero => exact v_drop_zero h hp
  | succ k ih =>
    rw [v_rec h hp (k+1),v_rec h hp k]
    change Δ n θ * (av (pred x p θ) _)^2 ≤ av (pred x p θ) _ - av (pred x p θ) _
    refine (mul_le_mul_of_nonneg_left (av_sq (pred_law h hp) _) (by unfold Δ; positivity)).trans ?_
    rw [← av_scale,← av_sub]
    exact av_mono (pred_law h hp) fun w => ih (upd_law h hp w)

#print axioms signal
#print axioms v_drop
end MM
