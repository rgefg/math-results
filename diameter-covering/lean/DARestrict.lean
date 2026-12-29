import DAPair
open Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MM.DA
open MC
variable {n : ℕ} {η : ℝ} {ι : Type} [Fintype ι] {x : ι → E n}
variable {p : ι → ℝ} {a : E n}

theorem middle_rate (he : 0<η) (hu : η≤1/1000) :
    2*η ≤ (R-η)-log ((3/32-5*η)/(1/16))/2-η := by
  let t : ℝ := 1-(160/3)*η
  have ht : 0<t := by unfold t;linarith
  rw [show (3/32-5*η)/(1/16)=(3/2:ℝ)*t by unfold t;ring,Real.log_mul (by norm_num) ht.ne',R]
  have h₁ := Real.log_le_sub_one_of_pos ht
  unfold t at *
  linarith

theorem restrict (hp : Law p) (m : E n) (hn : 1 ≤ (n:ℝ)*η)
    (hi : Light x p (3/32-5*η) (exp (-(n:ℝ)*(2*η))))
    (ho : exp (-(n:ℝ)*η) < ∑ i, if ‖x i-a‖^2 ≤ (n:ℝ)*(3/32+η) then p i else 0) :
    ∃ (q : ι → ℝ) (j : ι → ι), Law q ∧ (∀ i, q i ≤ exp ((n:ℝ)*(2*η))*p i) ∧
      (∀ i, 0<q i → j i=i) ∧ ∀ i, here n η a m (x (j i)) := by
  classical
  let F := fun i => if here n η a m (x i) then p i else 0
  let M := ∑ i, F i
  have h1 : exp (-(n:ℝ)*η) < M+exp (-(n:ℝ)*(2*η)) := by
    refine ho.trans_le (le_trans ?_ (add_le_add_left (hi m) M))
    unfold M
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold F
    have h₀ := hp.nonneg i
    by_cases h : ‖x i-a‖^2 ≤ (n:ℝ)*(3/32+η)
    · rw [if_pos h]
      by_cases h' : ‖x i-m‖^2 ≤ (n:ℝ)*(3/32-5*η)
      · rw [if_pos h']
        split_ifs <;> linarith
      · rw [if_neg h',if_pos (show here n η a m (x i) from ⟨h,lt_of_not_ge h'⟩),add_zero]
    · rw [if_neg h]
      split_ifs <;> linarith
  have h2 : 2*exp (-(n:ℝ)*(2*η)) ≤ exp (-(n:ℝ)*η) := by
    have h : 2 ≤ exp ((n:ℝ)*η) := by linarith [Real.add_one_le_exp ((n:ℝ)*η)]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : exp (-((n:ℝ)*(2*η))) < M := by rw [← neg_mul];linarith
  have hM := (exp_pos _).trans hm
  let q := fun i => F i/M
  have hq : Law q := by
    constructor
    · intro i
      refine div_nonneg ?_ hM.le
      unfold F
      split_ifs
      · exact hp.nonneg _
      · exact le_rfl
    · unfold q
      rw [←Finset.sum_div]
      exact div_self hM.ne'
  have hh (i : ι) (h : 0<q i) : here n η a m (x i) := by
    apply Classical.byContradiction
    intro h'
    simp only [q,F,if_neg h',zero_div,lt_self_iff_false] at h
  obtain ⟨k,hk⟩ := hq.some_pos
  let j := fun i => if 0<q i then i else k
  refine ⟨q,j,hq,?_,fun _ h => if_pos h,fun i => hh _ ?_⟩
  · intro i
    rcases (hq.nonneg i).eq_or_lt with h|h
    · rw [←h]; exact mul_nonneg (exp_pos _).le (hp.nonneg i)
    change F i/M ≤ _
    rw [show F i=p i from if_pos (hh i h),div_le_iff₀ hM]
    have h₁ := mul_le_mul_of_nonneg_left hm.le (exp_pos ((n:ℝ)*(2*η))).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ (hp.nonneg i)]
  · unfold j
    split_ifs <;> assumption
end MM.DA
