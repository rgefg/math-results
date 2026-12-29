import FMap
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ]

lemma sgn_flip (x y : Finset ι) (i : ι) : sgn (x ∆ y) i = sgn x i * sgn y i := by
  by_cases h : i∈x <;> by_cases e : i∈y <;> simp [sgn,mem_symmDiff,h,e]
lemma edge_card (x y : Finset ι) : edge x y = dn ι - 2*(x ∆ y).card := by
  unfold edge;simp_rw [← sgn_flip]
  have he (i : ι) : sgn (x ∆ y) i = 1-2*(if i∈x ∆ y then 1 else 0 : ℝ) := by
    unfold sgn;split <;> norm_num
  simp_rw [he,sum_sub_distrib,← mul_sum,← sum_filter]
  simp [dn,N]

lemma parity (x : Finset ι) : ch univ x = (-1:ℝ)^x.card := by
  unfold ch sgn;rw [← prod_filter];simp

lemma parity_adj (hn : 4 ∣ N ι) {x y : Finset ι} (h : edge x y = 0) :
    ch univ x = ch univ y := by
  obtain ⟨k,hk⟩ := hn
  have he : (x ∆ y).card=2*k := by
    rw [edge_card, dn,hk] at h
    push_cast at h
    have hh : ((x ∆ y).card : ℝ) = 2*k := by linarith
    exact_mod_cast hh
  have hu : ch univ x * ch univ y = 1 := by
    rw [ch_comm univ x,ch_comm univ y,ch_mul,ch_comm,parity,he,pow_mul];simp
  calc
    _ = ch univ x * (ch univ y * ch univ y) := by simp
    _ = _ := by rw [← mul_assoc,hu,one_mul]

def fold (i : ι) (x : Finset ι) := if ch univ x=1 then x else ({i} ∆ x)
lemma fold_ok (i : ι) (x : Finset ι) : ch univ (fold i x) = 1 := by
  unfold fold;split
  · assumption
  · rename_i hx
    rw [ch_comm,← ch_mul,ch_one,sgn,if_pos (mem_univ _),ch_comm x]
    have hh : ch univ x = -1 := by
      rcases mul_eq_zero.mp (show (ch univ x - 1)*(ch univ x+1) = 0 by
          nlinarith [ch_sq univ x]) with e|e
      · exact False.elim (hx (by linarith))
      · linarith
    rw [hh];norm_num
lemma fold_adj (i : ι) (hn : 4 ∣ N ι) {x y : Finset ι} (h : edge x y = 0) :
    edge (fold i x) (fold i y) = 0 := by
  unfold fold;rw [parity_adj hn h];split
  · exact h
  · rw [← h];unfold edge;apply sum_congr rfl;intro j _
    rw [sgn_flip,sgn_flip,mul_mul_mul_comm,sgn_sq,one_mul]

theorem even_bound {d : ℝ} (hd : 0 < d) (h4 : 4 ∣ N ι) (g : Finset ι → Eu κ)
    (hg : ∀ x y, ch univ x = 1 → ch univ y = 1 → dist (g x) (g y) ≤ d)
    (ho : ∀ x y, ch univ x = 1 → ch univ y = 1 → edge x y=0 → dist (g x) (g y) = d) :
    dn ι ^ 2 < 10^24*(dn κ+1) := by
  by_cases h : 0<N ι
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
    apply sign_bound hd h4 (fun x => g (fold i x))
    · exact fun x y => hg _ _ (fold_ok _ _) (fold_ok _ _)
    · exact fun x y e => ho _ _ (fold_ok _ _) (fold_ok _ _) (fold_adj i h4 e)
  · have hh : dn ι = 0 := by unfold dn;rw [show N ι=0 by omega];simp
    have hu : 0≤dn κ := by unfold dn;positivity
    rw [hh];linarith
#print axioms even_bound

