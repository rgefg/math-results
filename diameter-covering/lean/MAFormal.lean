import GCBase
noncomputable section
namespace GC.A
set_option maxHeartbeats 600000
abbrev Seq := ℕ → ℂ

def delay (f : Seq) : Seq
  | 0 => 0
  | k+1 => f k

def Q (t : ℂ) (f : Seq) : Seq :=
  fun k => f k - 2*t*delay f k + delay (delay f) k

def R (m : ℕ) (t : ℂ) (f : Seq) : Seq :=
  fun k => (k+1:ℂ)*f (k+1) - 2*(m+k:ℂ)*t*f k + (2*m+k-1:ℂ)*delay f k

theorem commute (m : ℕ) (t : ℂ) (f : Seq) :
    R m t (Q t f) = Q t (R (m+1) t f) := by
  funext k
  rcases k with _|_|k
  all_goals simp only [Q,R,delay]; push_cast; ring

theorem Rzero (m : ℕ) (t : ℝ) :
    R m t (fun k => H m t 1 k) = 0 := by
  funext k
  have hv : V m t 1 k = W m k * (match k with | 0 => 0 | l+1 => H m t 1 l) := by
    cases k with
    | zero => simp [Vz]
    | succ k => exact Vs _ _ _ _
  have h := recH m k t 1
  rw [hv] at h
  have he := congrArg Complex.ofReal h
  unfold d W L at he
  rcases k with _|k
  all_goals
    simp only [R,delay,Pi.zero_apply]
    push_cast at he ⊢
    linear_combination he

theorem unique {m : ℕ} {t : ℂ} {f g : Seq} (hf : R m t f = 0) (hg : R m t g = 0)
    (h : f 0 = g 0) : f = g := by
  have both (k : ℕ) : f k = g k ∧ delay f k = delay g k := by
    induction k with
    | zero => exact ⟨h,rfl⟩
    | succ k ih =>
      refine ⟨?_,ih.1⟩
      have he : R m t f k = R m t g k := by rw [hf,hg]
      simp only [R,ih.1,ih.2] at he
      have hn : (k+1:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      simp only [add_left_inj,sub_left_inj] at he
      exact mul_left_cancel₀ hn he
  exact funext fun k => (both k).1

theorem injective (t : ℂ) : Function.Injective (Q t) := by
  intro f g he
  have both (k : ℕ) : f k = g k ∧ delay f k = delay g k := by
    induction k with
    | zero =>
      refine ⟨?_,rfl⟩
      simpa [Q,delay] using congrFun he 0
    | succ k ih =>
      refine ⟨?_,ih.1⟩
      have hh : f (k+1) - 2*t*f k + delay f k = g (k+1) - 2*t*g k + delay g k := congrFun he (k+1)
      simpa only [ih.1,ih.2,add_left_inj,sub_left_inj] using hh
  exact funext fun k => (both k).1

theorem Q_H (m : ℕ) (t : ℝ) :
    Q t (fun k => H (m+1) t 1 k) = fun k => (H m t 1 k : ℂ) := by
  apply unique (m:=m) (t:=t) _ (Rzero _ _)
  · simp [Q,delay,Hz]
  · rw [commute,Rzero]
    funext k
    cases k with
    | zero => simp [Q,delay]
    | succ k => cases k <;> simp [Q,delay]
end GC.A
