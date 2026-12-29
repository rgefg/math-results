import SLCounts
open Real Finset
open scoped BigOperators Classical
noncomputable section
namespace SL
set_option maxHeartbeats 500000
private lemma geometric_bound (n N : ℕ) (hn : 0 < n) :
    ∑ i ∈ range N, exp (-(1/(n:ℝ))) ^ i ≤ 2*(n:ℝ) := by
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have h : (0:ℝ) < 1-exp (-(1/(n:ℝ))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity)))
  have he : 1 ≤ ((n:ℝ)+1) * (1-exp (-(1/(n:ℝ)))) := by
    have hg := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(n:ℝ))) hp.le
    rw [mul_add,mul_one,mul_one_div,div_self hp.ne'] at hg
    rw [exp_neg,mul_sub,mul_one,←div_eq_mul_inv]
    have h₁ : ((n:ℝ)+1)/exp (1/(n:ℝ)) ≤ n :=
      (div_le_iff₀ (exp_pos _)).mpr (by linarith only [hg])
    linarith only [h₁]
  apply le_trans _ (by linarith only [hr] : (n:ℝ)+1 ≤ 2*n)
  apply le_of_mul_le_mul_right _ h
  rw [geom_sum_mul_neg]
  exact (sub_le_self _ (by positivity)).trans he

theorem count : Count := by
  refine ⟨2 * exp 2,by positivity,?_⟩
  intro k n _ hn
  let r := exp (-(1/(n:ℝ)))
  have hr : 0 < r := exp_pos _
  let t := fun _ : Fin k => range (2*k*n+1)
  have hs : lists k n ⊆ Fintype.piFinset t := filter_subset _ _
  have hlow : ∀ x ∈ lists k n, (exp 2)^k * (∏ i, r^(x i)) ≥ 1 := by
    intro x hx
    have hx' : ∑ i, x i ≤ 2*k*n := (mem_filter.mp hx).2
    have hh : ((∑ i, x i : ℕ) : ℝ) ≤ 2*k*n := by exact_mod_cast hx'
    dsimp only [r]
    rw [prod_pow_eq_pow_sum,←exp_nat_mul,←exp_nat_mul,←exp_add]; apply one_le_exp_iff.mpr
    have hp : (0:ℝ) < n := by positivity
    rw [mul_neg,mul_one_div,←sub_eq_add_neg,sub_nonneg]
    exact (div_le_iff₀ hp).mpr (by linarith only [hh])
  calc
    ((lists k n).card:ℝ) = ∑ _x ∈ lists k n, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ lists k n, exp 2 ^ k * (∏ i, r^(x i)) := sum_le_sum hlow
    _ ≤ ∑ x ∈ Fintype.piFinset t, exp 2 ^ k * (∏ i, r^(x i)) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = exp 2 ^ k * (∑ i ∈ range (2*k*n+1), r^i)^k := by
      rw [←mul_sum,←prod_univ_sum t (fun _ i => r^i)]
      simp [t]
    _ ≤ exp 2 ^ k * (2*(n:ℝ))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (geometric_bound n _ hn) k) (by positivity)
    _ = (2*exp 2*n)^k := by rw [←mul_pow];congr 1; ring
#print axioms count
end SL
