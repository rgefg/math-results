import MARec
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 400000

def av (p f : ι → ℝ) := ∑ i, p i * f i

theorem av_const (hp : Law p) (u : ℝ) : av p (fun _ => u) = u := by
  rw [av,← Finset.sum_mul,hp.total,one_mul]

theorem av_add (p f g : ι → ℝ) :
    av p (fun i => f i + g i) = av p f + av p g := by
  simp only [av,mul_add,Finset.sum_add_distrib]

theorem av_sub (p f g : ι → ℝ) :
    av p (fun i => f i - g i) = av p f - av p g := by
  simp only [av,mul_sub,Finset.sum_sub_distrib]

theorem av_scale (p f : ι → ℝ) (r : ℝ) :
    av p (fun i => r * f i) = r * av p f := by
  simp only [av,Finset.mul_sum,mul_left_comm r]

theorem av_shift (p f : ι → ℝ) (r : ℝ) :
    av p (fun i => f i * r) = av p f * r := by
  simp only [av,Finset.sum_mul,mul_assoc]

theorem av_mono (hp : Law p) {f g : ι → ℝ} (hh : ∀ i, f i ≤ g i) :
    av p f ≤ av p g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hp.nonneg i)

theorem av_eq {p f g : ι → ℝ} (hh : ∀ i, f i = g i) : av p f = av p g := by
  rw [funext hh]

theorem av_sq (hp : Law p) (f : ι → ℝ) : (av p f)^2 ≤ av p (fun i => (f i)^2) := by
  have h1 := av_mono hp (f := fun i => 2 * av p f * f i - (av p f)^2)
    (g := fun i => (f i)^2) (fun i => by dsimp; nlinarith [sq_nonneg (f i-av p f)])
  rw [av_sub,av_scale,av_const hp] at h1
  linarith

theorem av_inner (x : ι → E n) (p : ι → ℝ) (z : E n) :
    av p (fun i => ⟪x i,z⟫) = ⟪avg x p,z⟫ := by
  simp only [av,avg,sum_inner,real_inner_smul_left]

theorem av_inner' (x : ι → E n) (p : ι → ℝ) (z : E n) :
    av p (fun i => ⟪z,x i⟫) = ⟪z,avg x p⟫ := by
  simp only [av,avg,inner_sum,real_inner_smul_right]

theorem var_eq (x : ι → E n) (hp : Law p) :
    var x p = av p (fun i => ‖x i‖^2) - ‖avg x p‖^2 := by
  change av p (fun i => ‖x i-avg x p‖^2) = _
  simp only [norm_sub_sq_real,av_sub,av_add,av_scale,av_const hp,av_inner,real_inner_self_eq_norm_sq]
  ring

theorem av_dist (x : ι → E n) (hp : Law p) (z : E n) :
    av p (fun i => ‖x i - z‖^2) = var x p + ‖avg x p-z‖^2 := by
  simp only [norm_sub_sq_real,av_sub,av_add,av_scale,av_const hp,av_inner,var_eq x hp]
  ring

include h hp
theorem pair_diam {q : ι → ℝ} (hq : Law q) :
    var x p + var x q + ‖avg x p - avg x q‖^2 ≤ (n:ℝ) := by
  have hh : ∀ j, var x p + ‖avg x p-x j‖^2 ≤ (n:ℝ) := by
    intro j
    rw [← av_dist x hp]
    exact (av_mono hp (g := fun _ => (n:ℝ)) (fun i => h.diam i j)).trans_eq (av_const hp _)
  have ht := av_mono hq (f := fun j => var x p + ‖avg x p - x j‖^2)
    (g := fun _ => (n:ℝ)) hh
  simp_rw [norm_sub_rev (avg x p)] at ht
  rw [av_add,av_const hq,av_const hq,av_dist x hq,norm_sub_rev] at ht
  linarith

theorem pred_law : Law (pred x p θ) :=
  ⟨fun w => (pred_pos h hp w).le,sum_step h.npos θ (avg x p)⟩

theorem av_upd (F : Obs n → ι → ℝ) :
    av (pred x p θ) (fun w => av (upd x p θ w) (F w)) =
      av p (fun i => av (step θ (x i)) (fun w => F w i)) := by
  simp only [av,Finset.mul_sum,← mul_assoc,upd_eq h hp]
  rw [Finset.sum_comm]

theorem av_iter (f : ι → ℝ) :
    av (pred x p θ) (fun w => av (upd x p θ w) f) = av p f := by
  rw [av_upd h hp (fun _ => f)]
  refine av_eq (fun i => ?_)
  exact av_const ⟨fun w => (step_pos h i w).le,sum_step h.npos θ _⟩ _

theorem av_posterior (z : E n) :
    av (pred x p θ) (fun w => ⟪avg x (upd x p θ w),z⟫) = ⟪avg x p,z⟫ := by
  simp only [← av_inner x,av_iter h hp]

theorem var_total :
    av (pred x p θ) (fun w => var x (upd x p θ w)) +
      av (pred x p θ) (fun w => ‖avg x (upd x p θ w)-avg x p‖^2) = var x p := by
  simp only [var_eq x (upd_law h hp _),av_sub,av_iter h hp,norm_sub_sq_real,av_add,
    av_const (pred_law h hp),av_scale,av_posterior h hp,real_inner_self_eq_norm_sq,var_eq x hp]
  ring

#print axioms var_total
#print axioms pair_diam
end MM
