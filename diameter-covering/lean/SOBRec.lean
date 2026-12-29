import SOReject
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM.SO
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p q : ι → ℝ} {θ t B : ℝ}
set_option maxHeartbeats 550000

def pay (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (k : ℕ) (G : (ι → ℝ) → ℝ) :=
  av (mass x p θ) (fun z : Hist n k => G (post x p θ z))

def net (x : ι → E n) (p : ι → ℝ) (θ t : ℝ) (k : ℕ) (c : ℕ → ℝ) (z : E n)
    (G : (ι → ℝ) → ℝ) :=
  bound x p θ t k c z - V x p θ k - pay x p θ k G

theorem pay_rec (h : Setup x θ t) (hp : Law p) (k : ℕ) (G : (ι → ℝ) → ℝ) :
    pay x p θ (k+1) G =
      av (pred x p θ) (fun w => pay x (upd x p θ w) θ k G) := by
  unfold pay av
  rw [sum_hist]
  simp only [mass_cons h hp,post_cons h hp,Finset.mul_sum,mul_assoc]

theorem net_rec (h : Setup x θ t) (hp : Law p) (k : ℕ)
    (c : ℕ → ℝ) (z : E n) (G : (ι → ℝ) → ℝ) :
    net x p θ t (k+1) c z G =
      learn x p θ t (fun g w =>
        net x (upd x p θ w) θ t k (fun j => c (j+1)) (z + c 0 • dir g) G) := by
  unfold net
  rw [learn_sub,learn_sub,learn_indep,learn_indep,bound_rec h hp,V_rec h hp,pay_rec h hp]
  rfl

theorem net_pair (h : Setup x θ t) (hp : Law p) (hq : Law q)
    (G : (ι → ℝ) → ℝ)
    (hend : ∀ μ ν : ι → ℝ, Law μ → Law ν → ∀ z : E n,
      2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 ≤ B + G μ + G ν)
    (k : ℕ) (c : ℕ → ℝ) (z : E n) :
    net x p θ t k c z G + net x q θ t k c (-z) G ≤ B := by
  induction k generalizing p q z c with
  | zero =>
    have hh := hend p q hp hq z
    rw [inner_sub_left] at hh
    have hp0 : pay x p θ 0 G = G p := by simp [pay,av,post_zero hp,mass_zero hp]
    have hq0 : pay x q θ 0 G = G q := by simp [pay,av,post_zero hq,mass_zero hq]
    simp only [net,bound,fee,Finset.range_zero,Finset.sum_empty,add_zero,norm_neg,
      inner_neg_right,hp0,hq0]
    linarith
  | succ k ih =>
    rw [net_rec h hp,net_rec h hq]
    apply learn_couple h hp hq
    intro u i j
    rw [dir_flip,smul_neg,← neg_add]
    exact ih (upd_law h hp _) (upd_law h hq _) _ _

#print axioms net_pair
end MM.SO
