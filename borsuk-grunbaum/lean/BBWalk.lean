import BUDef
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace BU.Walsh

def step (n : ℕ) (s x : ℝ) := (1-1/((n:ℝ)+1))*x+s/((n:ℝ)+1)

def walk : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, _ => f 0
  | n+1, f, t =>
    ((1+t)*walk n (f ∘ step n 1) t+(1-t)*walk n (f ∘ step n (-1)) t)/2

lemma step_le (n : ℕ) {s x : ℝ} (hs : |s| ≤ 1) (hx : |x| ≤ 1) : |step n s x| ≤ 1 := by
  have h : 0 ≤ 1-1/((n:ℝ)+1) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold step
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg h, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact (add_le_add (mul_le_of_le_one_right h hx)
    (div_le_div_of_nonneg_right hs (by positivity))).trans (by linarith)

lemma walk_lin (n : ℕ) (f g : ℝ → ℝ) (t a b : ℝ) :
    walk n (fun x => a*f x + b*g x) t = a*walk n f t + b*walk n g t := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [walk,Function.comp_def]
    rw [ih (fun x => f (step n 1 x)) (fun x => g (step n 1 x)),
      ih (fun x => f (step n (-1) x)) (fun x => g (step n (-1) x))]
    ring

lemma walk_const (n : ℕ) (t a : ℝ) : walk n (fun _ => a) t = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,Function.comp_def,ih];ring

lemma walk_affine (n : ℕ) (f : ℝ → ℝ) (t a b : ℝ) :
    walk n (fun x => a*f x+b) t = a*walk n f t+b := by
  simpa only [one_mul,walk_const] using walk_lin n f (fun _ => b) t a 1

lemma walk_mono (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) {f g : ℝ → ℝ}
    (hle : ∀ x, |x| ≤ 1 → f x ≤ g x) : walk n f t ≤ walk n g t := by
  induction n generalizing f g with
  | zero => exact hle 0 (by norm_num)
  | succ n ih =>
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    rw [walk,walk]
    refine div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (ih ?_) (by linarith))
      (mul_le_mul_of_nonneg_left (ih ?_) (by linarith))) (by norm_num)
    all_goals intro x hx; exact hle _ (step_le n (by norm_num) hx)

lemma walk_id (n : ℕ) (t : ℝ) :
    walk (n+1) (fun x => x) t = t := by
  induction n with
  | zero => simp [walk, step]; ring
  | succ n ih =>
    rw [walk]
    simp only [Function.comp_def,step]
    rw [walk_affine _ (fun x => x),walk_affine _ (fun x => x),ih]
    field_simp
    ring

lemma walk_quad (n : ℕ) (t a b c : ℝ) :
    walk (n+1) (fun x => a*x^2+b*x+c) t =
      a*walk (n+1) (fun x => x^2) t+b*t+c := by
  have h := walk_lin (n+1) (fun x => x^2) (fun x => b*x+c) t a 1
  rw [walk_affine _ (fun x => x),walk_id,one_mul] at h
  simpa only [one_mul,add_assoc] using h

lemma walk_step_sq (n : ℕ) (t a b : ℝ) :
    walk (n+1) (fun x => (a*x+b)^2) t =
      a^2*walk (n+1) (fun x => x^2) t + 2*a*b*t+b^2 := by
  rw [show (fun x => (a*x+b)^2) = fun x => a^2*x^2+2*a*b*x+b^2 by ext;ring]
  exact walk_quad n _ _ _ _

lemma walk_sq (n : ℕ) (t : ℝ) :
    walk (n+1) (fun x => x^2) t = t^2 + (1-t^2)/((n:ℝ)+1) := by
  induction n with
  | zero => simp [walk,step]
  | succ n ih =>
    rw [walk]
    simp only [Function.comp_def,step,walk_step_sq,ih,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

lemma walk_variance (n : ℕ) (t : ℝ) :
    walk (n+1) (fun x => (x-t)^2) t = (1-t^2)/((n:ℝ)+1) := by
  rw [show (fun x => (x-t)^2) = fun x => (1*x+ -t)^2 by ext;ring]
  rw [walk_step_sq,walk_sq]
  ring

end BU.Walsh
