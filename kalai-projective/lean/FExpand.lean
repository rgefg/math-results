import FPair
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def near (a b : Pv ι) (i j : ι) := ∑ k, B a i k * B b j k
def far (f : Fn ι) (p q : Pair ι) :=
  if Disjoint p.val q.val then cf f (p.val ∆ q.val) else 0
def joint (f : Fn ι) (a : Pv ι) := b2 (fun x => f x * form a x)
def overlap (a b : Pv ι) := ∑ i, ∑ j, (near a b i j)^2
lemma pair_has {i : ι} (p : Pair ι) (hi : i∈p.val) : ∃ k, k≠i ∧ p.val={i,k} := by
  obtain ⟨u,v,h,hp⟩ := card_eq_two.mp p.property
  rw [hp] at hi
  rcases mem_insert.mp hi with e|e
  · exact ⟨v,by rw [e];exact Ne.symm h,by rw [hp,e]⟩
  · have he := mem_singleton.mp e;exact ⟨u,by rw [he];exact h,by rw [hp,he,pair_comm]⟩

lemma near_eq (a : Pv ι) (f : Fn ι) {i j : ι} (h : i≠j) :
    near a (b2 f) i j = ∑ p : Pair ι, if i ∈ p.val ∧ j ∉ p.val then
          a p * cf f ({i,j} ∆ p.val) else 0 := by
  unfold near
  simp_rw [Bsum a,sum_mul]
  rw [sum_comm];refine sum_congr rfl fun p _ => ?_
  by_cases hi : i∈p.val
  · obtain ⟨k,hk,hp⟩ := pair_has p hi
    rw [sum_eq_single k,if_pos hp]
    · by_cases hj : j=k
      · subst j;rw [Bdiag, mul_zero,if_neg (by simp [hp])]
      rw [if_pos (by simp [hp,Ne.symm h,hj]), Bentry hj]
      have he : ({i,j} : Finset ι) ∆ p.val = {j,k} := by
        rw [hp];ext l
        by_cases hl : l=i
        · subst l;simp [mem_symmDiff,h,Ne.symm hk]
        by_cases hl' : l=j
        · subst l; simp [mem_symmDiff,Ne.symm h,hj]
        simp [mem_symmDiff,hl,hl']
      rw [he]; rfl
    · intro l _ hl
      rw [if_neg (by
        intro e; have hm := (pair_select p i l).mp e
        rw [hp] at hm;simp [hl] at hm;tauto),zero_mul]
    · simp
  · rw [if_neg (fun h => hi h.1)]
    apply sum_eq_zero;intro k _
    rw [if_neg (fun e => hi ((pair_select p i k).mp e).1),zero_mul]

lemma joint_eq (a : Pv ι) (f : Fn ι) (hf : E f = 0) {i j : ι} (h : i≠j) :
    B (joint f a) i j = near a (b2 f) i j + near a (b2 f) j i +
        B (fun p => dot a (far f p)) i j := by
  rw [Bentry h,Bentry h,near_eq a f h,near_eq a f (Ne.symm h),pair_comm j i]
  unfold joint b2 cf form dot
  simp only [mul_sum,sum_mul,E_sum,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  have he : (E fun x => f x * (a p * ph p x) * ch {i,j} x) =
      a p * cf f ({i,j} ∆ p.val) := by
    unfold cf ph;rw [← mul_E];apply E_congr;intro x;rw [← ch_mul];ring
  change (E fun x => f x * (a p * ph p x) * ch {i,j} x) = _
  rw [he]
  have hd : Disjoint ({i,j} : Finset ι) p.val ↔ i∉p.val ∧ j∉p.val := by
    simp [disjoint_insert_left]
  unfold far;dsimp only
  by_cases hi : i∈p.val <;> by_cases hj : j∈p.val
  · have hp := (pair_select p i j).mpr ⟨hi,hj,h⟩
    have he' : ({i,j} : Finset ι) ∆ p.val = ∅ := by rw [hp];exact symmDiff_self _
    simp [hd,hi,hj,he',cf,hf]
  all_goals simp [hd,hi,hj,cf]

lemma joint_one (a : Pv ι) (f : Fn ι) (hf : E f = 0) :
    norm2 (joint f a) ≤ 3*overlap a (b2 f) + 3*∑ p, (dot a (far f p))^2 := by
  let D := fun p => dot a (far f p)
  have h (i j : ι) : (B (joint f a) i j)^2 ≤
      3*(near a (b2 f) i j)^2 + 3*(near a (b2 f) j i)^2 + 3*(B D i j)^2 := by
    by_cases he : i=j
    · subst j; simp only [Bdiag];nlinarith [sq_nonneg (near a (b2 f) i i)]
    rw [joint_eq a f hf he]
    change (near a (b2 f) i j + near a (b2 f) j i + B D i j)^2 ≤ _
    nlinarith [sq_nonneg (near a (b2 f) i j - near a (b2 f) j i),
      sq_nonneg (near a (b2 f) i j-B D i j),sq_nonneg (near a (b2 f) j i-B D i j)]
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib,← mul_sum,sum_Bsq] at ht
  rw [sum_comm (f:=fun i j => (near a (b2 f) j i)^2)] at ht
  unfold norm2 overlap;unfold D at ht;linarith

