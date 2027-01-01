import GPeak
open Real
noncomputable section
namespace G3

def W (t : ℝ) : ℝ :=
   (1+t+t^2/2+t^3/6+t^4/24+t^5/120+t^6/720+t^7/5040+t^8/40320+
    t^9*10/(362880*9))^8
lemma upper_exp {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 8) : exp x ≤ W (x/8) := by
  have h₁ := Real.exp_bound' (x:=x/8) (by positivity) (by linarith) (n:=9) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₁
  have h₂ := pow_le_pow_left₀ (exp_pos _).le h₁ 8
  rw [←exp_nat_mul, show (↑(8:ℕ):ℝ)*(x/8)=x by push_cast; ring] at h₂
  unfold W
  convert h₂ using 2
  ring
lemma e1 : (0.2743135:ℝ) ≤ exp (-(mid^2)/2) := by
  have h := upper_exp (show 0 ≤ mid^2/2 by positivity) (by norm_num [mid])
  rw [show -(mid^2)/2= -(mid^2/2) by ring,exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.2743135)).trans (by norm_num [W,mid])
lemma e2 : (0.0013098:ℝ) ≤ exp (-(top^2)/2) := by
  have h := upper_exp (show 0 ≤ top^2/2 by positivity) (by norm_num [top])
  rw [show -(top^2)/2= -(top^2/2) by ring,exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.0013098)).trans (by norm_num [W,top])

def gain := (a + b * exp (-(mid^2)/2) + c * exp (-(top^2)/2))/C
lemma strong : 1.160435 < gain := by
  rw [gain,lt_div_iff₀ Cp]
  have h₁ := mul_le_mul_of_nonneg_left e1 bp.le
  have h₂ := mul_le_mul_of_nonneg_left e2 cp.le
  unfold a b c C at *
  linarith only [h₁,h₂]
#print axioms strong

lemma Houtside {x t y : ℝ} (h : (x-t)^2 ≤ (x-y)^2) : ker x y ≤ ker x t := by
  rw [ker,ker,Real.exp_le_exp]
  linarith

lemma upper_all (hi : Interval 0 4) (y : ℝ) : F y ≤ C := by
  have lemma1 (t : ℝ) (ht : F t ≤ C) (h : ∀ x : ℝ, 0 ≤ x → x ≤ 4 → (x-t)^2 ≤ (x-y)^2) :
      F y ≤ C := by
    apply le_trans _ ht
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (Houtside (h 0 le_rfl (by norm_num))) ap.le)
      (mul_le_mul_of_nonneg_left (Houtside (h mid (by norm_num [mid]) (by norm_num [mid]))) bp.le))
      (mul_le_mul_of_nonneg_left (Houtside (h top (by norm_num [top]) (by norm_num [top]))) cp.le)
  rcases le_total y 0 with h|h
  · apply lemma1 0 (hi _ le_rfl (by norm_num))
    intro x h0 _
    nlinarith
  rcases le_total 4 y with k|k
  · apply lemma1 4 (hi _ (by norm_num) le_rfl)
    intro x _ h4
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr k)]
  exact hi y h k
