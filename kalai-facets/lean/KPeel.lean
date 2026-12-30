import KFW
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

theorem local_aux {a b c : ℝ} (hc : 0 ≤ c) (h : a+b+c ≤ 2)
    (hb : b ≤ a) (hbc : c ≤ b) : b^2+c^2 ≤ 1 := by
  have hn : 0 ≤ b := hc.trans hbc
  by_cases ht : 3*b ≤ 2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (add_nonneg hn hc)]
  · have hh : 0 ≤ (2-2*b)-c := by linarith
    have hr : c^2 ≤ (2-2*b)^2 := by nlinarith [mul_nonneg hh hc,sq_nonneg ((2-2*b)-c)]
    nlinarith [mul_nonneg (show 0 ≤ 5*b-3 by linarith) (show 0 ≤ 1-b by linarith)]

theorem local_bound {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c ≤ 2)
    (h₁ : b ≤ a) (h₂ : c ≤ a) : b^2+c^2 ≤ 1 := by
  rcases le_total c b with ht|ht
  · exact local_aux hc h h₁ ht
  · rw [add_comm]
    exact local_aux hb (by linarith : a+c+b ≤ 2) h₂ ht

variable {I : Type} [DecidableEq I]
def mass (w : I → I → ℝ) (s : Finset I) := ∑ i ∈ s, ∑ j ∈ s, (w i j)^2

theorem mass_add (w : I → I → ℝ) (hd : ∀ i, w i i = 0)
    (hs : ∀ i j, w i j = w j i) (i : I) (s : Finset I) (hi : i ∉ s) :
    mass w (insert i s) = mass w s + 2 * ∑ j ∈ s, w i j ^ 2 := by
  unfold mass
  rw [sum_insert hi,sum_insert hi,hd]
  simp_rw [sum_insert hi,sum_add_distrib]
  have hh : (∑ j ∈ s, w j i ^ 2) = ∑ j ∈ s, w i j ^ 2 := by
    exact sum_congr rfl (fun j _ => by rw [hs j i])
  rw [hh]
  ring

theorem peel (w : I → I → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i)
    (ht : ∀ i j k, w i j + w i k + w j k ≤ 2) (s : Finset I) :
    2 * mass w s ≤ (s.card : ℝ)^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp he,mass]
    obtain ⟨⟨i,j⟩,hij,hmax⟩ := exists_max_image (s ×ˢ s)
      (fun e => w e.1 e.2) (he.product he)
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hm (a : I) (ha : a ∈ s) (b : I) (hb : b ∈ s) : w a b ≤ w i j :=
      hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)
    by_cases h : i = j
    · subst j
      have hz : mass w s = 0 := by
        apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
        rw [le_antisymm ((hm a ha b hb).trans_eq (hd i)) (hn a b),zero_pow (by decide : 2 ≠ 0)]
      rw [hz, mul_zero]; exact sq_nonneg _
    let t := (s.erase i).erase j
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm h,hj⟩
    have ht' : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
    have his : i ∉ t := fun hi' => not_mem_erase i s (mem_of_mem_erase hi')
    have hjs : j ∉ t := not_mem_erase _ _
    have ht0 := ih t (ssubset_iff_of_subset ht' |>.2 ⟨i,hi,his⟩)
    have ha : (∑ k ∈ t, w i k ^ 2) + (∑ k ∈ t, w j k ^ 2) ≤ (t.card : ℝ) := by
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ _k ∈ t, (1:ℝ) := sum_le_sum fun k hk =>
          local_bound (hn i k) (hn j k) (ht i j k) (hm i hi k (ht' hk)) (hm j hj k (ht' hk))
        _ = _ := by simp
    have hw : w i j ≤ 1 := by have hq := ht i j j;rw [hd] at hq;linarith
    have hw' : w i j ^ 2 ≤ 1 := by nlinarith [hn i j]
    have heq : s = insert i (insert j t) := by
      unfold t; rw [insert_erase hj',insert_erase hi]
    have hi' : i ∉ insert j t := by simp [h,his]
    rw [heq,mass_add w hd hs _ _ hi',mass_add w hd hs _ _ hjs,sum_insert hjs,
      card_insert_of_not_mem hi',card_insert_of_not_mem hjs]
    push_cast
    nlinarith
