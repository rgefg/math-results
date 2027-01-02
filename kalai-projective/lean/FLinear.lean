import FBlock
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α β : Type} [Fintype α] [Fintype β]

def lin (u : V ι) (x : Finset ι) := dot u (sgn x)
def t (w : α → V ι) := gram (fun r => lin (w r))
def ov (w : α → V ι) (v : β → V ι) := ∑ r, ∑ j, dot (w r) (v j)^2
def cost (w : α → V ι) (v : β → V ι) (x : Finset ι) :=
  ∑ r, ∑ j, dot (w r) (v j) * (lin (w r) x * lin (v j) x)
def linQ (u v : V ι) (x : Finset ι) := lin u x * lin v x
lemma lin_basis (i : ι) (x : Finset ι) : lin (basis i) x = sgn x i := by
  unfold lin; rw [dot_sym,dot_basis]
lemma dot_sign (u : V ι) (x : Finset ι) : dot u (sgn x) = lin u x := rfl
lemma lin_mul (u v : V ι) (x : Finset ι) :
    linQ u v x = dot u v + form (symb u v) x := by
  have he (i j : ι) : B (fun p => ph p x) i j =
      sgn x i * sgn x j - (if i=j then 1 else 0) := by
    by_cases h : i=j
    · subst j; simp
    rw [Bentry h,if_neg h,sub_zero];exact ch_pair h x
  have hh : form (symb u v) x = dot (fun p => ph p x) (symb u v) := by
    rw [dot_sym];rfl
  rw [hh,symb_dot]
  have ht (i : ι) : dot (B (fun p => ph p x) i) v = sgn x i * lin v x - v i := by
    unfold dot
    simp only [he,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    simp [lin,dot,mul_comm]
  simp_rw [ht,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
  unfold linQ lin dot;ring

lemma lin_avg (hn : 16 ≤ N ι) (u v : V ι) : E (linQ u v) = dot u v := by
  simp_rw [show linQ u v = fun x => dot u v + form (symb u v) x from funext (lin_mul u v),
    E_add,E_const (lt_of_lt_of_le (by decide : 0<16) hn),form_E hn,add_zero]
lemma lin_mix (f : Fn ι) (u v : V ι) :
    (E fun x => f x * linQ u v x) = E f * dot u v + dot (b2 f) (symb u v) := by
  simp_rw [lin_mul,mul_add,E_add,E_mul,dot_cf,dot_sym (symb u v)]
lemma lin_one (f : Fn ι) (u : V ι) (j : ι) : dot (b2 f) (symb u (basis j)) =
    dot (B (b2 f) j) u := by
  rw [symb_dot];simp_rw [dot_basis,Bsym _ _ j]
  rw [dot_sym (B (b2 f) j)];rfl

lemma t_gram (w : α → V ι) (v : β → V ι) :
    both (t w) (t v) = gram (fun r : α × β => linQ (w r.1) (v r.2)) := by
  funext x y;unfold both t gram linQ
  rw [sum_mul_sum,Fintype.sum_prod_type];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intros;ring
lemma cost_basis (w : α → V ι) (x : Finset ι) : cost w basis x = t w x x := by
  unfold cost t gram;apply sum_congr rfl;intro r _
  simp_rw [dot_basis,lin_basis,mul_left_comm (w r _) (lin (w r) x),← mul_sum]
  rfl
lemma ov_basis (w : α → V ι) : ov w basis = wm w := by
  unfold ov;simp_rw [dot_basis];rfl
lemma ov_nn (w : α → V ι) (v : β → V ι) : 0 ≤ ov w v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma cost_self {w : α → V ι} (hw : wbdd w 1) (x : Finset ι) :
    cost w w x ≤ t w x x := by
  let v : V ι := fun i => ∑ r, lin (w r) x * w r i
  have he (r : α) : lin (w r) x * dot (w r) v =
      ∑ j, dot (w r) (w j) * (lin (w r) x * lin (w j) x) := by
    unfold dot v;simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro j _;rw [sum_mul];apply sum_congr rfl;intros;ring
  have ht : (∑ r, lin (w r) x * dot (w r) v) = norm2 v := by
    unfold dot;simp_rw [mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro i _
    simp_rw [← mul_assoc,← sum_mul];rw [sq]
  have hx := sum_mul_sq_le_sq_mul_sq univ (fun r => lin (w r) x) (fun r => dot (w r) v)
  rw [ht] at hx
  have hp := mul_le_mul_of_nonneg_left (hw v)
    (sum_nonneg (s:=univ) fun r _ => sq_nonneg (lin (w r) x))
  unfold cost t gram
  simp_rw [← he,ht,← sq]
  by_cases hz : 0 < norm2 v
  · exact le_of_mul_le_mul_right (by nlinarith only [hx,hp]) hz
  · exact le_trans (le_of_not_gt hz) (sum_nonneg fun _ _ => sq_nonneg _)

