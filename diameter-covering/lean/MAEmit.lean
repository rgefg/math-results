import MASignal
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 600000

def fair (n : ℕ) (_ : Obs n) : ℝ := 1/(2*(n:ℝ))

def flip (g : Obs n) : Obs n := (g.1,!g.2)

def emit (θ b : ℝ) (m : E n) (g : Obs n) (s : Bool) : ℝ :=
  (1+sign s * (θ*m g.1)) * (1+sign g.2 * ((1-b)*(sign s - θ*m g.1))) / 2

theorem fair_law (hn : (0:ℝ) < n) : Law (fair n) := by
  refine ⟨fun _ => by unfold fair; positivity,?_⟩
  simpa only [step,zero_mul,mul_zero,add_zero,fair] using sum_step hn 0 0

theorem av_flip (F : Obs n → ℝ) : av (fair n) (fun g => F (flip g)) = av (fair n) F := by
  simp only [av,Fintype.sum_prod_type,Fintype.sum_bool,fair,flip,Bool.not_true,Bool.not_false]
  simp only [add_comm]

theorem dir_flip (g : Obs n) : dir (flip g) = -dir g := by
  obtain ⟨i,s⟩ := g
  ext j
  cases s <;> by_cases he : j = i <;> simp [dir,flip,sign,EuclideanSpace.single_apply,he]

theorem fair_dir (z : E n) : av (fair n) (fun g => ⟪z,dir g⟫) = 0 := by
  simp only [av,Fintype.sum_prod_type,Fintype.sum_bool,fair,dir]
  simp [EuclideanSpace.inner_single_right,sign]

theorem fair_sq (hn : (0:ℝ) < n) (z : E n) (c : ℝ) :
    av (fair n) (fun g => ‖z+c • dir g‖^2 / 2) = (‖z‖^2+c^2)/2 := by
  have hu : ∀ g : Obs n, ‖dir g‖ = 1 := by
    intro g
    rw [dir,EuclideanSpace.norm_single,Real.norm_eq_abs,sign_abs]
  simp only [div_eq_mul_inv,norm_add_sq_real,real_inner_smul_right,norm_smul,hu,
    mul_one,Real.norm_eq_abs,sq_abs,av_shift,av_add,av_const (fair_law hn),av_scale,fair_dir]
  ring

theorem emit_law {m : E n} (hb : b < 1) (hm : ∀ j, |θ*m j| ≤ b) (g : Obs n) :
    Law (emit θ b m g) := by
  constructor
  · intro s
    have hs : |sign s * (θ*m g.1)| ≤ b := by rw [abs_mul,sign_abs,one_mul]; exact hm _
    have ht : |sign g.2 * ((1-b)*(sign s - θ*m g.1))| ≤ 1 := by
      rw [abs_mul,sign_abs,one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.le)]
      have hz : |sign s - θ*m g.1| ≤ 1+b := by
        simpa only [sign_abs] using (abs_sub (sign s) _).trans (add_le_add le_rfl (hm g.1))
      exact (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb.le)).trans (by nlinarith [sq_nonneg b])
    exact div_nonneg (mul_nonneg (by linarith [(abs_le.mp hs).1])
      (by linarith [(abs_le.mp ht).1])) (by norm_num)
  · rw [Fintype.sum_bool]
    simp only [emit,sign_true,sign_false]
    ring

theorem av_emit (θ b : ℝ) (m : E n) (F : Obs n → ℝ) :
    av (fair n) (fun g => av (emit θ b m g) (fun s => F (g.1,s))) = av (step θ m) F := by
  simp only [av,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,emit,fair,step,sign_true,sign_false]
  ring

theorem av_emit_dir (θ b : ℝ) (m : E n) (F : Obs n → E n) :
    av (fair n) (fun g => av (emit θ b m g) (fun s => ⟪F (g.1,s),dir g⟫)) =
      (1-b) * av (step θ m) (fun w => ⟪F w,noise θ m w⟫) := by
  simp only [av,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,emit,fair,step,sign_true,sign_false,noise,dir,
    EuclideanSpace.inner_single_right]
  ring

def learn (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (F : Obs n → Obs n → ℝ) :=
  av (fair n) fun g => av (emit θ b (avg x p) g) fun s => F g (g.1,s)

include h hp

theorem learn_mean (z : E n) (c : ℝ) :
    learn x p θ b (fun g w => ⟪avg x (upd x p θ w),z+c • dir g⟫) =
      ⟪avg x p,z⟫ + c * ((1-b) * (θ/n * var x p)) := by
  simp only [learn,inner_add_right,real_inner_smul_right,av_add,av_scale]
  rw [av_emit θ b _ (fun w => ⟪avg x (upd x p θ w),z⟫),
    av_emit_dir θ b _ (fun w => avg x (upd x p θ w))]
  exact congrArg₂ (· + ·) (av_posterior h hp z) (congrArg (fun t => c*((1-b)*t)) (signal h hp))

theorem learn_sq (z : E n) (c : ℝ) :
    learn x p θ b (fun g _ => ‖z+c • dir g‖^2 / 2) = (‖z‖^2+c^2)/2 := by
  simp only [learn,av_const (emit_law h.blt (avg_small h hp) _),fair_sq h.npos]

#print axioms learn_mean
#print axioms learn_sq
end MM
