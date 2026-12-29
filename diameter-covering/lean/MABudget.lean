import MAEmit
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
set_option maxHeartbeats 500000

def bonus (n : ℕ) (θ b c V : ℝ) := 2*c*((1-b)*(θ/n*V)) - c^2/2

def fee (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (k : ℕ) (c : ℕ → ℝ) :=
  ∑ j ∈ Finset.range k, bonus n θ b (c j) (V x p θ j)

def bound (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (k : ℕ) (c : ℕ → ℝ) (z : E n) :=
  V x p θ k + 2 * ⟪avg x p,z⟫ - ‖z‖^2/2 + fee x p θ b k c

theorem av_sum (p : ι → ℝ) (k : ℕ) (f : ℕ → ι → ℝ) :
    av p (fun i => ∑ j ∈ Finset.range k, f j i) = ∑ j ∈ Finset.range k, av p (f j) := by
  simp only [av,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem learn_add (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (f g : Obs n → Obs n → ℝ) :
    learn x p θ b (fun u w => f u w + g u w) = learn x p θ b f + learn x p θ b g := by
  simp only [learn,av_add]

theorem learn_sub (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (f g : Obs n → Obs n → ℝ) :
    learn x p θ b (fun u w => f u w - g u w) = learn x p θ b f - learn x p θ b g := by
  simp only [learn,av_sub]

theorem learn_scale (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (f : Obs n → Obs n → ℝ)
    (a : ℝ) : learn x p θ b (fun u w => a * f u w) = a * learn x p θ b f := by
  simp only [learn,av_scale]

theorem learn_indep (x : ι → E n) (p : ι → ℝ) (θ b : ℝ) (f : Obs n → ℝ) :
    learn x p θ b (fun _ w => f w) = av (pred x p θ) f :=
  av_emit _ _ _ f

include h hp

theorem fee_succ (k : ℕ) (c : ℕ → ℝ) :
    fee x p θ b (k+1) c =
      av (pred x p θ) (fun w => fee x (upd x p θ w) θ b k (fun j => c (j+1))) +
      bonus n θ b (c 0) (var x p) := by
  unfold fee
  rw [Finset.sum_range_succ',V_zero hp,av_sum _ _ (fun j w =>
    bonus n θ b (c (j+1)) (V x (upd x p θ w) θ j))]
  apply congrArg (· + bonus n θ b (c 0) (var x p))
  apply Finset.sum_congr rfl
  intro j _
  simp only [bonus,av_sub,av_scale,av_const (pred_law h hp)]
  rw [V_rec h hp j]
  rfl

theorem bound_rec (k : ℕ) (c : ℕ → ℝ) (z : E n) :
    bound x p θ b (k+1) c z =
      learn x p θ b (fun g w =>
        bound x (upd x p θ w) θ b k (fun j => c (j+1)) (z + c 0 • dir g)) := by
  unfold bound
  rw [learn_add,learn_sub,learn_add,learn_scale,learn_mean h hp,learn_sq h hp,
    learn_indep,learn_indep,fee_succ h hp,V_rec h hp k]
  unfold av bonus
  ring

omit h in
theorem av_dual {κ : Type} [Fintype κ] {q : κ → ℝ} (hq : Law q)
    {f : ι → ℝ} {g : κ → ℝ} {t : ℝ} (hm : ∀ i j, f i + g j ≤ t) :
    av p f + av q g ≤ t := by
  have hs (i : ι) : f i + av q g ≤ t := by
    have hl := av_mono hq (f := fun j => f i + g j) (g := fun _ => t) (hm i)
    rw [av_add,av_const hq,av_const hq] at hl
    exact hl
  have hl := av_mono hp (f := fun i => f i + av q g) (g := fun _ => t) hs
  rw [av_add,av_const hp,av_const hp] at hl
  exact hl

theorem learn_couple {q : ι → ℝ} (hq : Law q)
    (f g : Obs n → Obs n → ℝ) {t : ℝ}
    (hm : ∀ u i j, f u (u.1,i) + g (flip u) (u.1,j) ≤ t) :
    learn x p θ b f + learn x q θ b g ≤ t := by
  rw [learn,learn,← av_flip (fun u => av (emit θ b (avg x q) u) (fun s => g u (u.1,s))),
    ← av_add]
  apply le_trans _ (av_const (fair_law h.npos) t).le
  apply av_mono (fair_law h.npos)
  intro u
  exact av_dual (emit_law h.blt (avg_small h hp) u)
    (emit_law h.blt (avg_small h hq) (flip u)) (hm u)

theorem bound_pair {q : ι → ℝ} (hq : Law q) (k : ℕ) (c : ℕ → ℝ) (z : E n) :
    bound x p θ b k c z + bound x q θ b k c (-z) ≤ n := by
  induction k generalizing p q z c with
  | zero =>
    have hs := pair_diam h hp hq
    have hh := sq_nonneg ‖avg x p - avg x q - z‖
    rw [norm_sub_sq_real,inner_sub_left] at hh
    simp only [bound,fee,Finset.range_zero,Finset.sum_empty,add_zero,norm_neg,
      inner_neg_right,V_zero hp,V_zero hq]
    linarith
  | succ k ih =>
    rw [bound_rec h hp,bound_rec h hq]
    apply learn_couple h hp hq
    intro u i j
    rw [dir_flip,smul_neg,← neg_add]
    exact ih (upd_law h hp _) (upd_law h hq _) _ _

#print axioms bound_pair
end MM
