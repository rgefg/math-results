import MASlab
noncomputable section
open Real Filter Metric MeasureTheory
namespace MM.MC.Nets
variable {n : ℕ} {S : Set (E n)} {η : ℝ} {T : Finset (E n)}
def packing (T : Finset (E n)) (S : Set (E n)) (η : ℝ) : Prop :=
  (∀ x ∈ T, x ∈ S) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → η < dist x y)

theorem count {o : E n} (hb : ∀ x ∈ S, dist x o ≤ 1)
    (he : 0 < η) (ht : packing T S η) :
    (T.card:ℝ) ≤ ((η/2+1)/(η/2))^n := by
  let F := fun x : E n => closedBall x (η/2)
  have hpair : (↑T : Set (E n)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    exact closedBall_disjoint_closedBall (by linarith [ht.2 x hx y hy hxy])
  have hsub : (⋃ x ∈ T, F x) ⊆ closedBall o (η/2+1) := by
    refine Set.iUnion₂_subset ?_
    intro x hx
    exact closedBall_subset_closedBall' (add_le_add_left (hb _ (ht.1 x hx)) _)
  have hs := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hpair (fun x _ => measurableSet_closedBall)
    (fun x _ => measure_closedBall_lt_top.ne)] at hs
  have h1 : 0 ≤ η/2 := by positivity
  have h2 : 0 ≤ η/2+1 := by positivity
  simp only [F,Measure.addHaar_real_closedBall _ _ h1,Measure.addHaar_real_closedBall _ _ h2,
    finrank_euclideanSpace_fin,Finset.sum_const,nsmul_eq_mul] at hs
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (C.vol_pos n)
  rw [mul_assoc]
  exact hs

theorem net {o : E n} (hb : ∀ x ∈ S, dist x o ≤ 1) (he : 0 < η) :
    ∃ T : Finset (E n), (∀ x ∈ T, x ∈ S) ∧ (T.card:ℝ) ≤ ((η/2+1)/(η/2))^n ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ η := by
  classical
  let P := fun k : ℕ => ∃ T : Finset (E n), packing T S η ∧ T.card = k
  have h0 : P 0 := ⟨∅,by simp [packing]⟩
  let N := ⌊((η/2+1)/(η/2))^n⌋₊
  obtain ⟨T,hT,heq⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨T,hT.1,count hb he hT,?_⟩
  intro x hx
  by_contra! hn
  have hnx : x ∉ T := by
    intro hx'
    have := hn x hx'
    rw [dist_self] at this
    linarith
  have hin : packing (insert x T) S η := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact hx
      · exact hT.1 _ h
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl|h <;> rcases Finset.mem_insert.mp hz with rfl|h'
      · contradiction
      · exact hn z h'
      · rw [dist_comm]
        exact hn y h
      · exact hT.2 y h z h' hyz
  have h1 := Nat.le_findGreatest (n := N) (P := P) (Nat.le_floor (count hb he hin))
    ⟨insert x T,hin,rfl⟩
  rw [Finset.card_insert_of_not_mem hnx,← heq] at h1
  exact Nat.not_succ_le_self _ h1
end MM.MC.Nets
