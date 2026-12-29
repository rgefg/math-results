import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sgn (x : Finset ι) (i : ι) : ℝ := if i ∈ x then -1 else 1
def ch (a x : Finset ι) : ℝ := ∏ i ∈ a, sgn x i
@[simp] lemma sgn_sq (x : Finset ι) (i : ι) : sgn x i * sgn x i = 1 := by
  unfold sgn
  split <;> simp

@[simp] lemma ch_sq (a x : Finset ι) : ch a x * ch a x = 1 := by
  unfold ch
  rw [← prod_mul_distrib]
  simp

@[simp] lemma ch_empty (x : Finset ι) : ch ∅ x = 1 := by simp [ch]
@[simp] lemma ch_one (x : Finset ι) (i : ι) : ch {i} x = sgn x i := by simp [ch]

lemma ch_pair {i j : ι} (h : i ≠ j) (x : Finset ι) :
    ch {i,j} x = sgn x i * sgn x j := by simp [ch, h]

lemma ch_mul (a b x : Finset ι) : ch a x * ch b x = ch (a ∆ b) x := by
  have hs : a ∩ b ⊆ a ∪ b := by intro i hi; exact mem_union_left b (mem_inter.mp hi).1
  have hu : (a ∪ b) \ (a ∩ b) = a ∆ b := by ext; simp [mem_symmDiff]; tauto
  have h : ch (a ∆ b) x * ch (a ∩ b) x = ch (a ∪ b) x := by
    rw [← hu]; exact prod_sdiff hs
  have he : ch (a ∪ b) x * ch (a ∩ b) x = ch a x * ch b x := prod_union_inter
  rw [← he, ← h, mul_assoc, ch_sq, mul_one]

lemma ch_comm (x y : Finset ι) : ch x y = ch y x := by
  have h (a b : Finset ι) : ch a b = (-1:ℝ)^(a ∩ b).card := by
    unfold ch sgn
    rw [← prod_filter, show a.filter (· ∈ b) = a ∩ b by ext; simp, prod_const]
  rw [h, h, inter_comm]

def flip (a : Finset ι) : Equiv.Perm (Finset ι) :=
  Function.Involutive.toPerm (a ∆ ·) (symmDiff_symmDiff_cancel_left a)

lemma sum_ch (a : Finset ι) : (∑ x, ch a x) =
    if a = ∅ then (Fintype.card (Finset ι) : ℝ) else 0 := by
  split
  · subst a; simp
  · rename_i h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    have e : (∑ x, -ch a x) = ∑ x, ch a x := calc
      _ = ∑ x, ch a (flip {i} x) := by
        refine sum_congr rfl fun x _ => ?_
        change -ch a x = ch a ({i} ∆ x)
        rw [ch_comm a ({i} ∆ x), ← ch_mul, ch_one, ch_comm x, sgn, if_pos hi, neg_one_mul]
      _ = _ := Equiv.sum_comp _ _
    rw [sum_neg_distrib] at e; linarith

lemma sum_ch_mul (a b : Finset ι) : (∑ x, ch a x * ch b x) =
    if a = b then (Fintype.card (Finset ι) : ℝ) else 0 := by
  simp_rw [ch_mul]
  have he : a ∆ b = ∅ ↔ a = b := symmDiff_eq_bot
  simp only [sum_ch, he]
  

def wt (x : Finset ι) : ℝ := (1 + ch univ x) / Fintype.card (Finset ι)
lemma wt_nn (x : Finset ι) : 0 ≤ wt x := by
  unfold wt; apply div_nonneg _ (by positivity)
  nlinarith [ch_sq univ x]

def E (f : Finset ι → ℝ) := ∑ x, wt x * f x
def cf (f : Finset ι → ℝ) (a : Finset ι) := E fun x => f x * ch a x
lemma E_orth (a b : Finset ι) :
    (E fun x => ch a x * ch b x) =
    (if a = b then 1 else 0) + (if a = bᶜ then 1 else 0) := by
  have hc : univ ∆ b = bᶜ := by ext; simp [mem_symmDiff]
  have hw (x : Finset ι) : wt x * (ch a x * ch b x) =
      (ch a x * ch b x + ch a x * ch bᶜ x) / Fintype.card (Finset ι) := by
    unfold wt; rw [← hc, ← ch_mul]; ring
  unfold E
  simp_rw [hw]
  rw [← sum_div, sum_add_distrib, sum_ch_mul, sum_ch_mul, add_div]
  have hp : (Fintype.card (Finset ι) : ℝ) ≠ 0 := by positivity
  split_ifs <;> simp [hp]


lemma E_congr {f g : Finset ι → ℝ} (h : ∀ x, f x = g x) : E f = E g := congrArg E (funext h)
lemma E_add (f g : Finset ι → ℝ) : (E fun x => f x + g x) = E f + E g := by
  simp [E, mul_add, sum_add_distrib]
lemma E_sub (f g : Finset ι → ℝ) : (E fun x => f x - g x) = E f - E g := by
  simp [E, mul_sub, sum_sub_distrib]
lemma E_mul (f : Finset ι → ℝ) (c : ℝ) : (E fun x => f x * c) = E f * c := by
  simp [E, sum_mul, mul_assoc]
lemma mul_E (c : ℝ) (f : Finset ι → ℝ) : (E fun x => c * f x) = c * E f := by
  simp [E, mul_sum, mul_left_comm c]
lemma E_sum {α : Type} (s : Finset α) (f : Finset ι → α → ℝ) :
    (E fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, E fun x => f x i := by
  simp only [E, mul_sum]; rw [sum_comm]
lemma E_swap (f : Finset ι → Finset ι → ℝ) :
    (E fun x => E fun y => f x y) = E fun y => E fun x => f x y := by
  simp only [E, mul_sum]; rw [sum_comm]; simp [mul_left_comm]
lemma E_mono {f g : Finset ι → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nn x)
lemma E_nn {f : Finset ι → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  sum_nonneg fun x _ => mul_nonneg (wt_nn x) (h x)
@[simp] lemma E_zero : (E fun _ : Finset ι => 0) = 0 := by simp [E]
lemma E_const (hn : 0 < Fintype.card ι) (c : ℝ) : (E fun _ : Finset ι => c) = c := by
  have h0 : (∅ : Finset ι) ≠ (∅ : Finset ι)ᶜ := by
    intro h; have hh := congrArg card h; simp at hh; omega
  have ho := E_orth (∅ : Finset ι) ∅
  simp [h0, show (∅ : Finset ι) ≠ univ by simpa using h0] at ho
  simpa using (E_mul (fun _ : Finset ι => 1) c).trans (by rw [ho, one_mul] : _ = c)

lemma cf_compl (f : Finset ι → ℝ) (a : Finset ι) : cf f aᶜ = cf f a := by
  unfold cf E
  apply sum_congr rfl; intro x _
  have hc : univ ∆ a = aᶜ := by ext; simp [mem_symmDiff]
  dsimp only
  rw [← hc, ← ch_mul, wt]
  have he : (1+ch univ x) * ch univ x = 1 + ch univ x := by rw [add_mul,ch_sq];ring
  linear_combination (f x * ch a x / (Fintype.card (Finset ι) : ℝ)) * he

lemma parseval (f g : Finset ι → ℝ) :
    ∑ a, cf f a * cf g a = 2 * E fun x => f x * g x := by
  have h (x : Finset ι) : (wt x)^2 * Fintype.card (Finset ι) = 2 * wt x := by
    unfold wt; have hp : (Fintype.card (Finset ι) : ℝ) ≠ 0 := by positivity
    field_simp; nlinarith [ch_sq univ x]
  unfold cf E
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have he (y : Finset ι) : (∑ a, wt x * (f x * ch a x) * (wt y * (g y * ch a y))) =
      (wt x * f x * wt y * g y) * (if x = y then (Fintype.card (Finset ι) : ℝ) else 0) := by
    rw [← sum_ch_mul, mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [ch_comm x, ch_comm y];ring
  simp_rw [he]
  rw [sum_eq_single x]
  · rw [if_pos rfl]
    linear_combination (f x * g x) * h x
  · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
  · simp

end FinDiam
