import MAJoint
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 600000

theorem lik_zero (θ : ℝ) (y : E n) (z : Hist n 0) : lik θ y z = 1 := by simp [lik]

include hp in
theorem mass_zero (x : ι → E n) (θ : ℝ) (z : Hist n 0) : mass x p θ z = 1 := by
  simp [mass,lik_zero,hp.total]

include hp in
theorem post_zero (x : ι → E n) (θ : ℝ) (z : Hist n 0) : post x p θ z = p := by
  funext i
  rw [post,mass_zero hp,lik_zero,mul_one,div_one]

include hp in
theorem V_zero (x : ι → E n) (θ : ℝ) : V x p θ 0 = var x p := by
  simp [V,post_zero hp,mass_zero hp]

def kl (θ : ℝ) (y m : E n) :=
  ∑ w, step θ y w * log (step θ y w / step θ m w)
def unitInfo (x : ι → E n) (p : ι → ℝ) (θ : ℝ) :=
  ∑ i, p i * kl θ (x i) (avg x p)

include h hp

theorem info_zero : info x p θ 0 = 0 := by
  simp [info,ll,mass_zero hp,lik_zero]

theorem v_nonneg (k : ℕ) : 0 ≤ v x p θ k := by
  refine div_nonneg (Finset.sum_nonneg (fun z _ => mul_nonneg
    (mass_pos h hp z).le (Finset.sum_nonneg fun i _ => ?_))) h.npos.le
  exact mul_nonneg ((post_law h hp z).nonneg i) (sq_nonneg _)

theorem V_rec (k : ℕ) :
    V x p θ (k+1) = ∑ w, pred x p θ w * V x (upd x p θ w) θ k := by
  rw [V,sum_hist]
  simp only [mass_cons h hp,post_cons h hp,V,Finset.mul_sum,mul_assoc]

theorem v_rec (k : ℕ) :
    v x p θ (k+1) = ∑ w, pred x p θ w * v x (upd x p θ w) θ k := by
  simp only [v,V_rec h hp,Finset.sum_div,mul_div_assoc]

theorem ll_mean_cons (k : ℕ) (i : ι) (w : Obs n) :
    (∑ z : Hist n k, lik θ (x i) (Fin.cons w z) * ll x p θ i (Fin.cons w z)) =
      step θ (x i) w * log (step θ (x i) w / pred x p θ w) +
      step θ (x i) w * (∑ z : Hist n k, lik θ (x i) z * ll x (upd x p θ w) θ i z) := by
  simp only [ll_cons h hp,lik_cons,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_lik h.npos,mul_one]
  simp only [mul_assoc,Finset.mul_sum]

theorem info_rec (k : ℕ) :
    info x p θ (k+1) =
      unitInfo x p θ + ∑ w, pred x p θ w * info x (upd x p θ w) θ k := by
  unfold info
  simp_rw [sum_hist (k := k),ll_mean_cons h hp,Finset.sum_add_distrib,mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl; intro z _
  simp only [← mul_assoc,upd_eq h hp]

#print axioms info_rec
#print axioms V_rec
end MM
