import VAGeometry
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP.VA
variable {n : ℕ} {ι : Type} [Fintype ι] {x : ι → E n} {p : ι → ℝ} {g : E n}
variable {t U b K d w δ : ℝ}

theorem slice_avg (hp : Law p) (hx : ∀ i, ‖x i‖ = 1) (ht : 0<t) (hv : 0<1-t^2)
    (hg : ‖g‖ ≤ 1) (hd : 0<d) (hd' : d^2 ≤ 1/2) (hw : (1-d^2)*(1-t^2) ≤ w-δ)
    (hb : ∀ z : E n, (∑ i, if ‖x i-z‖^2 ≤ w-δ then p i else 0) ≤ U)
    (hK : 0 ≤ K) (hk : ∀ v : E n, ‖v‖ = 1 → exp b^n * C.vol n ≤ K * volume.real (C.slice v d)) :
    exp (n*b) * mass x p t g ≤ K*U := by
  let q := fun i => if t < ⟪x i,g⟫ then p i else 0
  choose u hu he using fun i => C.direction (x i - t • g) (x i) (hx i)
  have hh : (∑ i, volume.real (C.slice (u i) d)*q i) ≤ C.vol n*U := by
    apply C.int_slice_le
    intro z
    by_cases hz : z ∈ closedBall (0:E n) 1
    · rw [Set.indicator_of_mem hz]
      refine le_trans ?_ (hb (t • g+(d*√(1-t^2)) • z))
      apply Finset.sum_le_sum
      intro i _
      have hn := hp.nonneg i
      by_cases h : z ∈ C.slice (u i) d
      · rw [Set.indicator_of_mem h]
        dsimp only [q]
        by_cases h' : t < ⟪x i,g⟫
        · rw [if_pos h',←sub_sub,if_pos ((catch_point hv hd hd' (gap ht (hx i) hg h') (he i) h).trans hw)]
        · rw [if_neg h']
          split_ifs <;> first | exact hn | exact le_rfl
      · rw [Set.indicator_of_not_mem h]
        split_ifs <;> first | exact hn | exact le_rfl
    · rw [Set.indicator_of_not_mem hz]
      exact le_of_eq (Finset.sum_eq_zero fun i _ => Set.indicator_of_not_mem (fun h => hz h.1) _)
  apply le_of_mul_le_mul_right _ (C.vol_pos n)
  calc
    _ = ∑ i, (exp b^n * C.vol n) * q i := by
      rw [←Finset.mul_sum,exp_nat_mul,mul_right_comm]
      rfl
    _ ≤ K * ∑ i, volume.real (C.slice (u i) d) * q i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hk _ (hu i)) (ite_nonneg (hp.nonneg _) le_rfl)
    _ ≤ K*(C.vol n*U) := mul_le_mul_of_nonneg_left hh hK
    _ = _ := by ring
end MM.DP.VA
