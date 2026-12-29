import BBWDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

noncomputable section
open MeasureTheory Real
namespace BU.AuxP

def corr (i j : Fin 5) : ℝ := xx i * xx j + yy i * yy j
def valPow (k : ℕ) := ∑ i, ∑ j, cc i * cc j * (corr i j)^k

set_option maxHeartbeats 5000000 in
lemma corr_le (i j : Fin 5) : |corr i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [corr,xx,yy,abs_le]

set_option maxHeartbeats 5000000 in
lemma clip_tail :
    (∑ i, ∑ j, max (cc i * cc j) 0 * |corr i j|^12) ≤ 0.14807 := by
  simp_rw [(show Even 12 by exact ⟨6,rfl⟩).pow_abs]
  norm_num [corr,xx,yy,cc,Fin.sum_univ_succ,max_def]

lemma valPow_large {k : ℕ} (he : Even k) (hk : 12 ≤ k) : valPow k ≤ 0.14807 := by
  apply le_trans _ clip_tail
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  rw [← he.pow_abs (corr i j)]
  exact mul_le_mul (le_max_left _ _)
    (pow_le_pow_of_le_one (abs_nonneg _) (corr_le i j) hk)
    (by positivity) (le_max_right _ _)

set_option maxHeartbeats 17000000 in
lemma valPow_even (k : ℕ) (he : Even k) : valPow k ≤ 0.14807 := by
  by_cases hk : 12 ≤ k
  · exact valPow_large he hk
  obtain ⟨i,rfl⟩ := he
  have : i ≤ 5 := by omega
  interval_cases i <;> norm_num [valPow,corr,xx,yy,cc,Fin.sum_univ_succ]

end BU.AuxP
