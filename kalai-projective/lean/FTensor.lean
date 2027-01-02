import FFar
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α : Type} [Fintype α]

def symb (u v : V ι) (p : Pair ι) :=
  ∑ i ∈ p.val, ∑ j ∈ p.val, if i=j then (0:ℝ) else u i*v j
def nondiag (i j : ι) (z : ℝ) : ℝ := if i=j then 0 else z

lemma Bsymb (u v : V ι) (i j : ι) :
    B (symb u v) i j = nondiag i j (u i*v j + u j*v i) := by
  by_cases h : i=j
  · subst j;simp [nondiag]
  rw [Bentry h];simp [symb,nondiag,h,Ne.symm h]

lemma symb_dot (a : Pv ι) (u v : V ι) :
    dot a (symb u v) = ∑ i, u i * dot (B a i) v := by
  have he := sum_B (fun p => a p * symb u v p)
  have ht (i j : ι) : B (fun p => a p*symb u v p) i j =
      u i*(B a i j*v j)+u j*(B a j i*v i) := by
    rw [Bprod,Bsymb]
    by_cases h : i=j
    · subst j;simp
    rw [Bsym a j,nondiag, if_neg h];ring
  simp only [ht,sum_add_distrib] at he
  rw [sum_comm (f:=fun i j => u j*(B a j i*v i))] at he
  unfold dot;simp only [mul_sum];linarith

lemma dot_sq_le (u v : V ι) : dot u v ^ 2 ≤ norm2 u * norm2 v :=
  sum_mul_sq_le_sq_mul_sq univ u v
lemma norm2_nn (u : V ι) : 0 ≤ norm2 u := sum_nonneg fun _ _ => sq_nonneg _
lemma twice (a : Pv ι) : ∑ i, norm2 (B a i) = 2 * norm2 a := sum_Bsq a
lemma symb_size (u v : V ι) : norm2 (symb u v) ≤ 2*norm2 u*norm2 v := by
  have h (i j : ι) : B (symb u v) i j ^ 2 ≤ 2 * (u i)^2*(v j)^2 + 2*(u j)^2*(v i)^2 := by
    rw [Bsymb,nondiag];split
    · rw [zero_pow (by decide : 2≠0)];positivity
    · nlinarith [sq_nonneg (u i*v j-u j*v i)]
  have H := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib,sum_Bsq] at H
  rw [sum_comm (f:=fun i j => 2*(u j)^2*(v i)^2)] at H
  simp_rw [← mul_sum,← sum_mul,← mul_sum] at H
  unfold norm2;linarith

def basis (i j : ι) : ℝ := if i=j then 1 else 0
lemma dot_basis (u : V ι) (i : ι) : dot u (basis i) = u i := by simp [dot,basis]
lemma norm_basis (i : ι) : norm2 (basis i) = 1 := by simp [norm2,basis]

def rows (a : α → Pv ι) (r : α × ι) := B (a r.1) r.2
def wbdd (w : α → V ι) (c : ℝ) := ∀ v : V ι, ∑ r, (dot (w r) v)^2 ≤ c * norm2 v
def wm (w : α → V ι) := ∑ r, norm2 (w r)
lemma wm_nn (w : α → V ι) : 0 ≤ wm w := sum_nonneg fun _ _ => norm2_nn _
lemma rows_wm (a : α → Pv ι) : wm (rows a) = 2*mass a := by
  unfold wm rows mass;rw [Fintype.sum_prod_type];simp_rw [twice,← mul_sum]

lemma rows_bound {a : α → Pv ι} (ha : frame a) :
    wbdd (rows a) (4*(N ι:ℝ)) := by
  intro v
  unfold rows;rw [Fintype.sum_prod_type,sum_comm]
  have he (i : ι) (j : α) : dot (a j) (symb (basis i) v) = dot (B (a j) i) v := by
    rw [symb_dot];simp [basis]
  have ht (i : ι) : ∑ j, (dot (B (a j) i) v)^2 ≤ 4 * norm2 v := by
    simp_rw [← he i]
    have hw := symb_size (basis i) v;rw [norm_basis] at hw
    linarith [ha (symb (basis i) v)]
  refine le_trans (sum_le_sum (fun i _ => ht i)) ?_
  simp [nsmul_eq_mul,N];apply le_of_eq;ring

lemma load_control {a : α → Pv ι} {c : ℝ} (h : wbdd (rows a) c) (b : Pv ι) :
    loadB a b ≤ 2*c*norm2 b := by
  have ht := sum_le_sum (s:=univ) fun i _ => h (B b i)
  rw [← mul_sum,twice,sum_comm] at ht
  simp only [Fintype.sum_prod_type,rows,dot] at ht
  unfold loadB overlap near
  linarith

lemma b2_le (f : Fn ι) : norm2 (b2 f) ≤ 2 * E fun x => f x^2 := by
  unfold norm2 b2
  rw [← sum_pair (fun a => cf f a ^ 2)]
  simp_rw [sq,← parseval]
  apply sum_le_sum;intro a _
  split
  · exact le_rfl
  · exact mul_self_nonneg _

