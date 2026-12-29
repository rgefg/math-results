import MCStep
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}

lemma lik_law (h : Setup x θ b) (i : ι) (k : ℕ) :
    Law (fun z : Hist n k => lik θ (x i) z) :=
  ⟨fun _ => (lik_pos h _ _).le,sum_lik h.npos _ _ _⟩

lemma step_law (h : Setup x θ b) (i : ι) : Law (step θ (x i)) :=
  ⟨fun _ => (step_pos h _ _).le,sum_step h.npos _ _⟩

lemma mass_law (h : Setup x θ b) (hp : Law p) (k : ℕ) :
    Law (fun z : Hist n k => mass x p θ z) :=
  ⟨fun _ => (mass_pos h hp _).le,sum_mass h hp _⟩

lemma swap_mass (h : Setup x θ b) (hp : Law p) (w : Obs n) (z : Hist n k) :
    mass x p θ (Fin.cons w z) = pred x (post x p θ z) θ w * mass x p θ z := by
  rw [pred_eq (post_law h hp z),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [lik_cons,post]
  have := (mass_pos h hp z).ne'
  field_simp
  <;> ring

lemma swap_ll (h : Setup x θ b) (hp : Law p) (i : ι) (w : Obs n) (z : Hist n k) :
    ll x p θ i (Fin.cons w z) - ll x p θ i z =
      log (step θ (x i) w / pred x (post x p θ z) θ w) := by
  rw [ll,ll,lik_cons,swap_mass h hp,mul_div_mul_comm,
    Real.log_mul (div_ne_zero (step_pos h i _).ne' (pred_pos h (post_law h hp z) _).ne')
      (div_ne_zero (lik_pos h i z).ne' (mass_pos h hp z).ne'), add_sub_cancel_right]

lemma ex_hist (θ : ℝ) (y : E n) (f : Hist n (k+1) → ℝ) :
    ex (lik θ y) f = ex (step θ y)
      (fun w => ex (lik θ y) (fun z : Hist n k => f (Fin.cons w z))) := by
  simp only [ex,sum_hist,lik_cons,Finset.mul_sum,mul_assoc]

lemma ll_var (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (i : ι) (k : ℕ) :
    vv (fun z : Hist n k => lik θ (x i) z) (ll x p θ i) ≤ k * (4*θ^2) := by
  induction k generalizing p with
  | zero =>
    have hz : (fun z : Hist n 0 => ll x p θ i z) = fun _ => 0 := by
      funext z
      simp [ll,mass,lik,hp.total]
    simp [vv,ex,hz,ll,mass,lik,hp.total]
  | succ k ih =>
    rw [vv,ex_hist,ex_hist,Nat.cast_succ,add_mul,one_mul]
    apply tensor (step_law h i) (lik_law h i k)
      (fun w z => ll x p θ i (Fin.cons w z)) (ll x p θ i)
    · intro w
      simp only [ll_cons h hp,var_add (lik_law h i k)]
      exact ih (upd_law h hp w)
    · intro z
      simp only [swap_ll h hp]
      exact step_sq h hb (post_law h hp z) i

def ci (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (k : ℕ) (i : ι) :=
    ex (fun z : Hist n k => lik θ (x i) z) (ll x p θ i)

lemma info_eq : info x p θ k = ex p (ci x p θ k) := rfl

lemma ll_bound (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (i : ι) (z : Hist n k) :
    |ll x p θ i z| ≤ 2*k := by
  induction k generalizing p with
  | zero => simp [ll,mass,lik,hp.total]
  | succ k ih =>
    obtain ⟨⟨w,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => Obs n)).surjective z
    change |ll x p θ i (Fin.cons w v)| ≤ _
    rw [ll_cons h hp,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    have ht := abs_sub (θ*x i w.1) (θ*avg x p w.1)
    rw [← mul_sub] at ht
    have h₁ := step_log h hb hp i w
    have h₂ := h.small i w.1
    have h₃ := avg_small h hp w.1
    linarith [ih (upd_law h hp w) v]

lemma ci_bound (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (k : ℕ) (i : ι) :
    |ci x p θ k i| ≤ 2*k := by
  unfold ci ex
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_of_pos (lik_pos h i _)]
  exact ex_bound (lik_law h i k) (f:=fun z => |ll x p θ i z|) (ll_bound h hb hp i)
#print axioms ll_var
#print axioms ci_bound
end MM.MC
