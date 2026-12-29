import MCLog
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p q : ι → ℝ} {θ b W u : ℝ}

lemma ex_mono_support (hp : Law p) {f g : ι → ℝ} (h : ∀ i, 0 < p i → f i ≤ g i) :
    ex p f ≤ ex p g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (hp.nonneg i).eq_or_lt with h₁|h₁
  · rw [← h₁, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ h₁) h₁.le

lemma ci_compare (h : Setup x θ b) (hp : Law p) (hq : Law q)
    (hq' : ∀ i, q i ≤ exp u * p i) (i : ι) (k : ℕ) :
    ci x p θ k i ≤ ci x q θ k i + u := by
  have hl := lik_law h i k
  unfold ci
  rw [←ex_const hl u, ← ex_add]
  apply ex_mono hl
  intro z
  dsimp only
  have mp := mass_pos h hp z
  have mq := mass_pos h hq z
  have hm : mass x q θ z ≤ exp u * mass x p θ z := by
    rw [mass,mass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq' j) (lik_pos h j z).le
  have hm' := Real.log_le_log mq hm
  rw [Real.log_mul (exp_pos _).ne' mp.ne',Real.log_exp] at hm'
  rw [ll,ll,Real.log_div (lik_pos h i z).ne' mp.ne',
      Real.log_div (lik_pos h i z).ne' mq.ne']
  linarith

structure Slice (x : ι → E n) (p q : ι → ℝ) (θ W u : ℝ) (k : ℕ) : Prop where
  law : Law q
  rel : ∀ i, q i ≤ exp u * p i
  bin : ∀ i j, 0 < q i → 0 < q j → ci x p θ k i ≤ ci x p θ k j + W

lemma slice_ci (h : Setup x θ b) (hp : Law p) (hs : Slice x p q θ W u k) {i : ι}
    (hi : 0 < q i) : ci x p θ k i ≤ info x q θ k + u + W := by
  have hz := ex_mono_support hs.law (f:=fun _ => ci x p θ k i)
    (g:=fun j => ci x q θ k j + u + W) (fun j hj =>
      (hs.bin i j hi hj).trans
        (add_le_add_right (ci_compare h hp hs.law hs.rel j k) W))
  rw [ex_const hs.law,ex_add,ex_add,ex_const hs.law,ex_const hs.law] at hz
  exact hz

lemma qmul_compare (h : Setup x θ b) (hp : Law p) (hs : Slice x p q θ W u k)
    (T : ℝ) (i : ι) (z : Hist n k)
    (hl : ll x p θ i z - ci x p θ k i ≤ T) :
    q i * lik θ (x i) z ≤ exp (info x q θ k + 2*u + W + T) * (p i * mass x p θ z) := by
  have hlk := lik_pos h i z
  have hm := mass_pos h hp z
  have hz := hp.nonneg i
  rcases (hs.law.nonneg i).eq_or_lt with h₁|h₁
  · rw [← h₁, zero_mul]; positivity
  have hd : ll x p θ i z ≤ info x q θ k + u + W + T := by
    linarith [slice_ci h hp hs h₁]
  have hq : lik θ (x i) z ≤ exp (info x q θ k + u + W + T) * mass x p θ z := by
    apply (div_le_iff₀ hm).mp
    rw [←Real.log_le_log_iff (div_pos hlk hm) (exp_pos _),Real.log_exp]
    exact hd
  refine (mul_le_mul (hs.rel i) hq hlk.le (by positivity)).trans_eq ?_
  rw [show info x q θ k + 2*u + W + T = u + (info x q θ k + u + W + T) by ring,
    exp_add u (info x q θ k + u + W + T)]
  ring

def Light (x : ι → E n) (p : ι → ℝ) (s H : ℝ) : Prop :=
  ∀ a : E n, (∑ i, if ‖x i-a‖^2 ≤ n*s then p i else 0) ≤ H
#print axioms qmul_compare
end MM.MC
