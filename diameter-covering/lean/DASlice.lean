import DAVol
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DA
variable {n : ℕ} {ι : Type} [Fintype ι] {x : ι → E n} {p : ι → ℝ}
variable {s r U b K d : ℝ}

theorem ball_avg (hp : Law p) (hn : 0<n) (hr : 0<r) (hd : 0<d) (hd' : d^2 ≤ 1/2)
    (hw : (1-d^2)*r ≤ s) (hb : MC.Light x p s U)
    (hK : 0 ≤ K) (hk : ∀ v : E n, ‖v‖ = 1 → exp b^n * C.vol n ≤ K * volume.real (C.slice v d))
    (g : E n) :
    exp (n*b) * (∑ i, if ‖x i-g‖^2 ≤ (n:ℝ)*r then p i else 0) ≤ K*U := by
  let q := fun i => if ‖x i-g‖^2 ≤ (n:ℝ)*r then p i else 0
  let v : E n := EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v,EuclideanSpace.norm_single]
  choose u hu he using fun i => C.direction (x i - g) v hv
  have hw' : (1-d^2)*((n:ℝ)*r) ≤ n*s := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
  have hh : (∑ i, volume.real (C.slice (u i) d)*q i) ≤ C.vol n*U := by
    apply C.int_slice_le
    intro z
    by_cases hz : z ∈ closedBall (0:E n) 1
    · rw [Set.indicator_of_mem hz]
      refine le_trans ?_ (hb (g+(d*√((n:ℝ)*r)) • z))
      apply Finset.sum_le_sum
      intro i _
      have h₀ := hp.nonneg i
      by_cases h : z ∈ C.slice (u i) d
      · rw [Set.indicator_of_mem h]
        dsimp only [q]
        by_cases h' : ‖x i-g‖^2 ≤ (n:ℝ)*r
        · have ht := DP.VA.catch_point (by positivity) hd hd' h' (he i) h
          rw [if_pos h',←sub_sub,if_pos (ht.trans hw')]
        · rw [if_neg h']
          split_ifs <;> first | exact h₀ | exact le_rfl
      · rw [Set.indicator_of_not_mem h]
        split_ifs <;> first | exact h₀ | exact le_rfl
    · rw [Set.indicator_of_not_mem hz]
      exact le_of_eq (Finset.sum_eq_zero fun i _ => Set.indicator_of_not_mem (fun h => hz h.1) _)
  apply le_of_mul_le_mul_right _ (C.vol_pos n)
  calc
    _ = ∑ i, (exp b^n * C.vol n) * q i := by
      rw [←Finset.mul_sum,exp_nat_mul,mul_right_comm]
    _ ≤ K * ∑ i, volume.real (C.slice (u i) d) * q i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hk _ (hu i)) (ite_nonneg (hp.nonneg _) le_rfl)
    _ ≤ K*(C.vol n*U) := mul_le_mul_of_nonneg_left hh hK
    _ = _ := by ring
end MM.DA
