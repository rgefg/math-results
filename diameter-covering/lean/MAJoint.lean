import MABase
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)

theorem sign_true : sign true = 1 := rfl
theorem sign_false : sign false = -1 := rfl
theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]
theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

theorem sum_hist (F : Hist n (k+1) → ℝ) :
    ∑ z, F z = ∑ w : Obs n, ∑ z : Hist n k, F (Fin.cons w z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Obs n)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem lik_cons (θ : ℝ) (y : E n) (w : Obs n) (z : Hist n k) :
    lik θ y (Fin.cons w z) = step θ y w * lik θ y z := by
  simp [lik,Fin.prod_univ_succ]

theorem sum_step (hn : (0:ℝ) < n) (θ : ℝ) (y : E n) : ∑ w, step θ y w = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin n, (1/(n:ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      simp only [step,sign_true,sign_false]
      field_simp
      <;> ring_nf <;> simp
    _ = 1 := by simp [hn.ne']

theorem sum_lik (hn : (0:ℝ) < n) (θ : ℝ) (y : E n) (k : ℕ) :
    ∑ z : Hist n k, lik θ y z = 1 := by
  induction k with
  | zero => simp [lik]
  | succ k ih =>
    rw [sum_hist]
    simp only [lik_cons,← Finset.mul_sum,ih,mul_one]
    exact sum_step hn θ y

include hp in
theorem Law.some_pos : ∃ i, 0 < p i := by
  by_contra! hh
  have ha := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hh i)
  linarith [hp.total]

theorem avg_apply (x : ι → E n) (p : ι → ℝ) (j : Fin n) :
    avg x p j = ∑ i, p i * x i j := by
  change (EuclideanSpace.projₗ j : E n →ₗ[ℝ] ℝ) (∑ i, p i • x i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

include h in
theorem step_pos (i : ι) (w : Obs n) : 0 < step θ (x i) w := by
  have hu : |sign w.2 * (θ*x i w.1)| ≤ b := by
    rw [abs_mul,sign_abs,one_mul]
    exact h.small _ _
  exact div_pos (by linarith [(abs_le.mp hu).1,h.blt]) (by have := h.npos; positivity)

include h in
theorem lik_pos (i : ι) (z : Hist n k) : 0 < lik θ (x i) z :=
  Finset.prod_pos fun _ _ => step_pos h _ _

include h hp in
theorem mass_pos (z : Hist n k) : 0 < mass x p θ z := by
  obtain ⟨i,hi⟩ := hp.some_pos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp.nonneg j) (lik_pos h j z).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (lik_pos h i z)⟩

include h hp in
theorem sum_mass (k : ℕ) : ∑ z : Hist n k, mass x p θ z = 1 := by
  unfold mass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_lik h.npos,mul_one,hp.total]

include h hp in
theorem post_law (z : Hist n k) : Law (post x p θ z) := by
  constructor
  · exact fun i => div_nonneg (mul_nonneg (hp.nonneg i) (lik_pos h i z).le) (mass_pos h hp z).le
  · simp only [post,← Finset.sum_div]
    exact div_self (mass_pos h hp z).ne'

include h hp in
theorem avg_small (j : Fin n) : |θ*avg x p j| ≤ b := by
  rw [avg_apply,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * b := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm,abs_mul,abs_of_nonneg (hp.nonneg _)]
      exact mul_le_mul_of_nonneg_left (h.small _ _) (hp.nonneg _)
    _ = _ := by rw [← Finset.sum_mul,hp.total,one_mul]

def pred (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (w : Obs n) := step θ (avg x p) w
def upd (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (w : Obs n) (i : ι) :=
  p i * step θ (x i) w / pred x p θ w

include hp in
theorem pred_eq (x : ι → E n) (θ : ℝ) (w : Obs n) :
    pred x p θ w = ∑ i, p i * step θ (x i) w := by
  simp only [pred,step,avg_apply,← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [mul_add,mul_one,Finset.sum_add_distrib,hp.total,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

include h hp in
theorem pred_pos (w : Obs n) : 0 < pred x p θ w := by
  rw [pred_eq hp]
  obtain ⟨i,hi⟩ := hp.some_pos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp.nonneg j) (step_pos h j w).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (step_pos h i w)⟩

include h hp in
theorem upd_law (w : Obs n) : Law (upd x p θ w) := by
  constructor
  · exact fun i => div_nonneg (mul_nonneg (hp.nonneg i) (step_pos h i w).le) (pred_pos h hp w).le
  · simp only [upd,← Finset.sum_div,← pred_eq hp,div_self (pred_pos h hp w).ne']

include h hp in
theorem upd_eq (w : Obs n) (i : ι) :
    pred x p θ w * upd x p θ w i = p i * step θ (x i) w :=
  mul_div_cancel₀ _ (pred_pos h hp w).ne'

include h hp in
theorem mass_cons (w : Obs n) (z : Hist n k) :
    mass x p θ (Fin.cons w z) = pred x p θ w * mass x (upd x p θ w) θ z := by
  simp only [mass,lik_cons,Finset.mul_sum,← mul_assoc,upd_eq h hp]

include h hp in
theorem post_cons (w : Obs n) (z : Hist n k) :
    post x p θ (Fin.cons w z) = post x (upd x p θ w) θ z := by
  funext i
  rw [post,post,mass_cons h hp,lik_cons]
  rw [← mul_assoc,← upd_eq h hp,mul_assoc,mul_div_mul_left _ _ (pred_pos h hp w).ne']

include h hp in
theorem ll_cons (i : ι) (w : Obs n) (z : Hist n k) :
    ll x p θ i (Fin.cons w z) = log (step θ (x i) w / pred x p θ w) +
      ll x (upd x p θ w) θ i z := by
  rw [ll,ll,lik_cons,mass_cons h hp,mul_div_mul_comm,
    Real.log_mul (div_ne_zero (step_pos h i w).ne' (pred_pos h hp w).ne')
      (div_ne_zero (lik_pos h i z).ne' (mass_pos h (upd_law h hp w) z).ne')]

#print axioms ll_cons
end MM
