import MCVar
import MAJoint
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}

lemma log_upper {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    log (a/b) ≤ 2 * |a-b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  apply (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hb']
  nlinarith [le_abs_self (a-b),mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b))]

lemma log_inc {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |log (a/b)| ≤ 2 * |a-b| := by
  apply abs_le.mpr
  refine ⟨?_,log_upper ha hb⟩
  rw [neg_le,←Real.log_inv,inv_div]
  rw [abs_sub_comm]
  exact log_upper hb ha

lemma norm_sq (x : E n) : ‖x‖^2 = ∑ j, (x j)^2 := by
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs]

lemma avg_diam (h : Setup x θ b) (hp : Law p) (i : ι) :
    ∑ j, (x i j-avg x p j)^2 ≤ n := by
  calc
    _ ≤ ∑ j, ex p (fun l => (x i j - x l j)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hq := ex_cauchy hp (fun l => x i j - x l j)
      rw [ex_sub,ex_const hp] at hq
      rw [avg_apply]
      exact hq
    _ = ex p (fun l => ‖x i - x l‖^2) := by
      simp only [ex,norm_sq,PiLp.sub_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := ex_bound hp (fun j => h.diam i j)

lemma step_log (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (i : ι) (w : Obs n) :
    |log (step θ (x i) w / pred x p θ w)| ≤ 2 * |θ*(x i w.1 - avg x p w.1)| := by
  have h₁ : |sign w.2 * (θ*x i w.1)| ≤ 1/2 := by
    rw [abs_mul,sign_abs,one_mul]
    exact (h.small _ _).trans hb
  have h₂ : |sign w.2 * (θ*avg x p w.1)| ≤ 1/2 := by
    rw [abs_mul,sign_abs,one_mul]
    exact (avg_small h hp _).trans hb
  have hd : (2:ℝ)*n ≠ 0 := by have := h.npos; positivity
  rw [pred,step,step,div_div_div_cancel_right₀ hd]
  apply le_trans (log_inc (by linarith [(abs_le.mp h₁).1]) (by linarith [(abs_le.mp h₂).1]))
  rw [add_sub_add_left_eq_sub,← mul_sub,← mul_sub,abs_mul (sign _),sign_abs,one_mul]

lemma step_sq (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (i : ι) :
    ex (step θ (x i)) (fun w => (log (step θ (x i) w / pred x p θ w))^2) ≤ 4*θ^2 := by
  calc
    _ ≤ ∑ w : Obs n, step θ (x i) w * (4*θ^2*(x i w.1 - avg x p w.1)^2) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (step_pos h i w).le
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (step_log h hb hp i w) 2
      rw [sq_abs,mul_pow,sq_abs,mul_pow] at h₁
      norm_num at h₁
      simpa only [mul_assoc] using h₁
    _ = (4*θ^2/n) * ∑ j, (x i j - avg x p j)^2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      simp only [step,sign_true,sign_false]
      have := h.npos
      field_simp
      <;> ring
    _ ≤ _ := by
      have := h.npos
      exact (mul_le_mul_of_nonneg_left (avg_diam h hp i) (by positivity : 0 ≤ 4 * θ^2 / n)).trans_eq
        (div_mul_cancel₀ _ this.ne')
#print axioms step_sq
end MM.MC
