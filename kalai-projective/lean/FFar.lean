import FExpand
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def capture (f : Fn ι) (p : Pair ι) (r : Finset ι) :=
  if r.card=4 ∧ p.val ⊆ r then (cf f r)^2 else 0
lemma cap_nn (f : Fn ι) (p : Pair ι) (r : Finset ι) : 0 ≤ capture f p r := by
  unfold capture;split <;> positivity
lemma far_cap (f : Fn ι) (p : Pair ι) :
    ∑ q, (far f p q)^2 ≤ ∑ r, capture f p r := by
  rw [← Equiv.sum_comp (flip p.val) (capture f p)]
  let g := fun q : Finset ι => capture f p (p.val ∆ q)
  refine le_trans (b:=∑ q : Pair ι, g q.val) ?_ ?_
  · apply sum_le_sum;intro q _;unfold far
    split
    · rename_i h
      have he : p.val ∆ q.val = p.val ∪ q.val := by
        ext i; simp only [mem_symmDiff,mem_union];have hx : i∈p.val → i∉q.val := fun hi => disjoint_left.mp h hi;tauto
      have hq : (p.val ∆ q.val).card=4 ∧ p.val⊆p.val ∆ q.val := by
        rw [he,card_union_of_disjoint h,p.property,q.property]
        exact ⟨rfl,subset_union_left⟩
      unfold g capture;rw [if_pos hq]
    · rw [zero_pow (by decide : 2≠0)];exact cap_nn _ _ _
  · rw [← sum_pair g]
    apply sum_le_sum;intro q _
    change (if q.card=2 then g q else 0) ≤ g q
    split
    · exact le_rfl
    · exact cap_nn _ _ _

lemma cap_few (f : Fn ι) (r : Finset ι) :
    ∑ p, capture f p r ≤ 16*(cf f r)^2 := by
  by_cases h : r.card=4
  · let g := fun q : Finset ι => if q ⊆ r then (cf f r)^2 else 0
    have he : ∀ p : Pair ι, capture f p r = g p.val := by intro p;simp [capture,g,h]
    simp_rw [he]
    rw [← sum_pair g]
    refine le_trans (b:=∑ q, g q) (sum_le_sum (fun q _ => ?_)) ?_
    · split
      · exact le_rfl
      · unfold g;split <;> positivity
    · unfold g
      rw [← sum_filter,show univ.filter (· ⊆ r) = r.powerset by ext; simp]
      simp [card_powerset,h]
  · simp [capture,h];positivity

lemma far_sum (f : Fn ι) :
    ∑ p, ∑ q, (far f p q)^2 ≤ 32*E (fun x => (f x)^2) := by
  refine le_trans (sum_le_sum (fun p _ => far_cap f p)) ?_
  rw [sum_comm];refine le_trans (sum_le_sum (fun r _ => cap_few f r)) ?_
  simp_rw [← mul_sum,sq,parseval];linarith

variable {α : Type} [Fintype α]
def frame (a : α → Pv ι) := ∀ b : Pv ι, (∑ j, dot (a j) b ^ 2) ≤ 2*norm2 b
def mass (a : α → Pv ι) := ∑ j, norm2 (a j)
def loadB (a : α → Pv ι) (b : Pv ι) := ∑ j, overlap (a j) b
lemma mass_nn (a : α → Pv ι) : 0 ≤ mass a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma loadB_nn (a : α → Pv ι) (b : Pv ι) : 0 ≤ loadB a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma joint_sum {a : α → Pv ι} (ha : frame a) (f : Fn ι) (hf : E f = 0) :
    ∑ j, norm2 (joint f (a j)) ≤ 3*loadB a (b2 f) + 192*E (fun x => f x^2) := by
  refine le_trans (sum_le_sum (fun j _ => joint_one (a j) f hf)) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f:=fun j p => (dot (a j) (far f p))^2)]
  have ht := sum_le_sum (s:=univ) fun p _ => ha (far f p)
  rw [← mul_sum] at ht
  unfold norm2 at ht;unfold loadB;linarith [far_sum f]

