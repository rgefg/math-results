import FRow
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Pv (ι : Type) := Pair ι → ℝ
abbrev V (ι : Type) := ι → ℝ
def B (a : Pv ι) (i j : ι) := if h : i=j then 0 else a ⟨{i,j},card_pair h⟩
lemma Bsym (a : Pv ι) (i j : ι) : B a i j = B a j i := by
  by_cases h : i=j
  · subst j;rfl
  unfold B
  rw [dif_neg h,dif_neg (Ne.symm h)]
  congr 1;exact Subtype.ext (pair_comm i j)
@[simp] lemma Bdiag (a : Pv ι) (i : ι) : B a i i = 0 := by simp [B]
lemma Bentry {i j : ι} (h : i≠j) (a : Pv ι) :
    B a i j = a ⟨{i,j},card_pair h⟩ := dif_neg h

lemma Bsum (a : Pv ι) (i j : ι) :
    B a i j = ∑ p : Pair ι, if p.val={i,j} then a p else 0 := by
  by_cases h : i=j
  · subst j;rw [Bdiag];symm;apply sum_eq_zero;intro p _
    rw [if_neg (by intro e;have := p.property;simp [e] at this)]
  · rw [Bentry h,sum_eq_single (⟨{i,j},card_pair h⟩ : Pair ι)]
    · simp
    · intro p _ hp;exact if_neg (fun he => hp (Subtype.ext he))
    · simp

lemma pair_select (p : Pair ι) (i j : ι) : p.val = {i,j} ↔ i∈p.val ∧ j∈p.val ∧ i≠j := by
  constructor
  · intro h
    have hij : i≠j := by intro e; have := p.property;simp [h,e] at this
    rw [h];simp [hij]
  · rintro ⟨h1,h2,h3⟩
    exact (eq_of_subset_of_card_le (insert_subset h1 (singleton_subset_iff.mpr h2))
      (by rw [card_pair h3,p.property])).symm

lemma sum_B (a : Pv ι) : ∑ i, ∑ j, B a i j = 2 * ∑ p, a p := by
  simp_rw [Bsum]
  have he (i : ι) (p : Pair ι) :
      (∑ j, if p.val={i,j} then a p else 0) = if i ∈ p.val then a p else 0 := by
    by_cases hi : i∈p.val
    · have hx : ∃ j, j≠i ∧ p.val={i,j} := by
        obtain ⟨u,v,h,hp⟩ := card_eq_two.mp p.property
        rw [hp] at hi
        rcases mem_insert.mp hi with e|e
        · exact ⟨v,by rw [e];exact Ne.symm h,by rw [hp,e]⟩
        · have he := mem_singleton.mp e;exact ⟨u,by rw [he];exact h,by rw [hp,he,pair_comm]⟩
      obtain ⟨j,hj,hp⟩ := hx
      rw [sum_eq_single j,if_pos hp,if_pos hi]
      · intro k _ hk
        apply if_neg;intro e
        obtain ⟨_,hki,hne⟩ := (pair_select p i k).mp e
        rw [hp] at hki;simp [Ne.symm hne,hk] at hki
      · simp
    · rw [if_neg hi];apply sum_eq_zero;intro j _
      exact if_neg (fun e => hi ((pair_select p i j).mp e).1)
  calc
    _ = ∑ i, ∑ p : Pair ι, if i ∈ p.val then a p else 0 := by
      apply sum_congr rfl;intro i _;rw [sum_comm];exact sum_congr rfl fun p _ => he i p
    _ = _ := by
      rw [sum_comm,mul_sum];apply sum_congr rfl;intro p _
      rw [← sum_filter,show univ.filter (· ∈ p.val) = p.val by ext;simp]
      simp [p.property,two_mul]

lemma Bprod (a b : Pv ι) (i j : ι) : B (fun p => a p*b p) i j = B a i j * B b i j := by
  unfold B;split <;> simp
lemma Bsq (a : Pv ι) (i j : ι) : B (fun p => a p^2) i j = (B a i j)^2 := by
  unfold B;split <;> simp
lemma sum_Bsq (a : Pv ι) : ∑ i, ∑ j, (B a i j)^2 = 2 * ∑ p, a p^2 := by
  simp_rw [← Bsq];exact sum_B _

def b2 (f : Fn ι) (p : Pair ι) := cf f p.val
def form (a : Pv ι) (x : Finset ι) := ∑ p, a p * ph p x
def norm2 {α : Type} [Fintype α] (v : V α) := ∑ i, v i ^ 2
def dot {α : Type} [Fintype α] (a b : V α) := ∑ i, a i * b i
lemma dot_sym {α : Type} [Fintype α] (a b : V α) : dot a b = dot b a := by
  unfold dot;exact sum_congr rfl fun i _ => mul_comm _ _
lemma form_E (hn : 16 ≤ N ι) (a : Pv ι) : E (form a) = 0 := by
  unfold form;rw [E_sum];simp_rw [mul_E,ph_avg hn,mul_zero,sum_const_zero]
lemma dot_cf (f : Fn ι) (a : Pv ι) : (E fun x => f x * form a x) = dot a (b2 f) := by
  unfold form dot b2 cf ph
  simp_rw [mul_sum,E_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_E];apply E_congr;intro;ring
lemma b2_form (hn : 16 ≤ N ι) (a : Pv ι) : b2 (form a) = a := by
  funext p;unfold form b2 cf
  change (E fun x => (∑ q, a q * ph q x) * ph p x) = a p
  simp_rw [sum_mul,E_sum,mul_assoc,mul_E,ph_orth hn]
  simp
lemma form_2 (hn : 16 ≤ N ι) (a : Pv ι) : (E fun x => (form a x)^2) = norm2 a := by
  simp_rw [sq,dot_cf,b2_form hn];simp [dot,norm2,sq]

