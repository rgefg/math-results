import FTest
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α : Type} [Fintype α]
def tensor (w : α → V ι) (r : α × α) := symb (w r.1) (w r.2)
lemma tensor_mass (w : α → V ι) : mass (tensor w) ≤ 2*(wm w)^2 := by
  unfold mass wm tensor;rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum (fun r _ => sum_le_sum (fun t _ => symb_size (w r) (w t)))) ?_
  simp_rw [← mul_sum,← sum_mul,← mul_sum];exact le_of_eq (by ring)
lemma tensor_frame {w : α → V ι} (hw : wbdd w 1) : frame (tensor w) := by
  intro b;rw [Fintype.sum_prod_type]
  let v := fun t i => dot (B b i) (w t)
  have he (r t : α) : dot (tensor w (r,t)) b = dot (w r) (v t) := by
    rw [dot_sym,tensor,symb_dot];rfl
  simp_rw [he]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun t _ => hw (v t))) ?_
  simp only [one_mul,norm2,v]
  rw [sum_comm]
  simp_rw [dot_sym _ (w _)]
  refine le_trans (sum_le_sum (fun i _ => hw (B b i))) ?_
  simp only [one_mul,twice,norm2,sum_Bsq];exact le_rfl

lemma symb_row (u v z : V ι) (i : ι) :
    dot (B (symb u v) i) z = u i*dot v z + v i*dot u z - 2*u i*v i*z i := by
  unfold dot
  have ht (j : ι) : B (symb u v) i j*z j =
      u i*(v j*z j) + v i*(u j*z j) - if j=i then 2*u i*v i*z i else 0 := by
    rw [Bsymb,nondiag];by_cases h : i=j
    · subst j;simp;ring
    rw [if_neg h,if_neg (Ne.symm h)];ring
  simp_rw [ht,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp

lemma two_cross (u v z : V ι) :
    ∑ i, dot (B (symb u v) i) z ^2 ≤
      3*norm2 u*(dot v z)^2 + 3*norm2 v*(dot u z)^2 +
      12*∑ i, u i ^2 * v i ^2 * z i ^2 := by
  have h (i : ι) : dot (B (symb u v) i) z ^2 ≤ 3*u i^2*(dot v z)^2 +
      3*v i^2*(dot u z)^2 + 12*(u i^2 * v i^2 * z i^2) := by
    rw [symb_row];nlinarith only [
      sq_nonneg (u i*dot v z - v i*dot u z),
      sq_nonneg (u i*dot v z + 2*u i*v i*z i),
      sq_nonneg (v i*dot u z + 2*u i*v i*z i)]
  refine le_trans (sum_le_sum (fun i _ => h i)) ?_
  simp only [sum_add_distrib,← sum_mul,← mul_sum,norm2];exact le_rfl

lemma coord_le {w : α → V ι} (hw : wbdd w 1) (i : ι) :
    ∑ j, (w j i)^2 ≤ 1 := by simpa only [dot_basis,norm_basis,one_mul] using hw (basis i)

lemma tensor_wbdd {w : α → V ι} (hw : wbdd w 1) :
    wbdd (rows (tensor w)) (6*wm w+12) := by
  intro z
  unfold rows tensor
  simp only [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun r _ => sum_le_sum fun t _ => two_cross (w r) (w t) z) ?_
  simp only [sum_add_distrib]
  have h1 : (∑ r, ∑ t, 3*norm2 (w r)*(dot (w t) z)^2) ≤ 3*wm w*norm2 z := by
    simp_rw [← mul_sum,← sum_mul,← mul_sum]
    have ht := hw z;rw [one_mul] at ht
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) (wm_nn _))
  rw [sum_comm (f:=fun r t => 3*norm2 (w t)*(dot (w r) z)^2)]
  have h2 : (∑ r, ∑ t, 12*∑ i, w r i^2*w t i^2*z i^2) ≤ 12*norm2 z := by
    simp_rw [← mul_sum];apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have ht (r : α) : (∑ t, ∑ i, w r i^2*w t i^2*z i^2) ≤
        ∑ i, w r i^2*z i^2 := by
      rw [sum_comm];apply sum_le_sum;intro i _
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (coord_le hw i)) (sq_nonneg _)
    refine le_trans (sum_le_sum fun r _ => ht r) ?_
    rw [sum_comm];apply sum_le_sum;intro i _
    rw [← sum_mul];exact mul_le_of_le_one_left (sq_nonneg _) (coord_le hw i)
  linarith only [h1,h2]

