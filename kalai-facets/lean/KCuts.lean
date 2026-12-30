import KMetric
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

def cut (s : Finset I) : E I :=
  (WithLp.equiv 2 (I × I → ℝ)).symm fun ij => if (ij.1 ∈ s ↔ ij.2 ∈ s) then 0 else 1

theorem cut_mem (s : Finset I) : cut s ∈ met I := by
  refine ⟨fun i => ?_,fun i j k => ?_,fun i j k => ?_⟩
  · simp [cut]
  all_goals
    by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> by_cases c : k ∈ s <;>
      norm_num [cut,a,b,c]

def bit (s : Finset I) (i : I) : ℝ := if i ∈ s then 1 else 0
def dif (s t : Finset I) (i : I) : ℝ := bit s i + bit t i - 2 * bit (s ∩ t) i

theorem dif_sum (s t : Finset I) :
    ∑ i, dif s t i = (s.card : ℝ) + t.card - 2*(s ∩ t).card := by
  simp only [dif,sum_sub_distrib,sum_add_distrib,←mul_sum,bit,sum_boole,filter_mem_eq_inter,
    univ_inter]

theorem dif_dist (s t : Finset I) (i j : I) :
    |cut s (i,j) - cut t (i,j)| ^ 2 =
    dif s t i + dif s t j - 2 * dif s t i * dif s t j := by
  rw [sq_abs]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hk : i ∈ t <;> by_cases hl : j ∈ t <;>
    norm_num [dif,bit,cut,hi,hj,hk,hl]

theorem cut_eq {p : ℕ} (hp : 0 < p) (hI : Fintype.card I = 4*p)
    {s t : Finset I} (hs : s.card = 2*p-1) (ht : t.card = 2*p-1) (he : (s ∩ t).card = p-1) :
    dist (cut s) (cut t) = Real.sqrt ((Fintype.card I : ℝ)^2/2) := by
  have hh : (dist (cut s) (cut t))^2 = (Fintype.card I : ℝ)^2/2 := by
    rw [energy]
    unfold mass
    simp only [dif_dist,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,
      nsmul_eq_mul,←sum_mul]
    rw [dif_sum,hs,ht,he,hI]
    push_cast [Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_sub (show 1 ≤ 2*p by omega)]
    ring
  rw [←hh,Real.sqrt_sq dist_nonneg]

theorem hits {p : ℕ} (hp : 0 < p) (hI : Fintype.card I = 4*p)
    {s t : Finset I} (hs : s.card = 2*p-1) (ht : t.card = 2*p-1) (he : (s ∩ t).card = p-1) :
    Metric.diam (met I) ≤ dist (cut s) (cut t) := by
  rw [cut_eq hp hI hs ht he]; exact diamBound
