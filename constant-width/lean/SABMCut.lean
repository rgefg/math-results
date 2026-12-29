import SABMBase
noncomputable section
open Set MeasureTheory Real Filter
namespace SL.Grid
variable {n : ℕ} {X : Set (F n)} {T : Finset (Fin n × ℝ)}
set_option maxHeartbeats 750000

theorem cut_cont (h : Fig X T) (i : Fin n) :
    Continuous (fun t => vol (X ∩ cut i t)) := by
  let f := fun t => (X ∩ cut i t).indicator (1 : F n → ℝ)
  have he : (fun t => vol (X ∩ cut i t)) = fun t => ∫ x, f t x := by
    funext t
    exact (integral_indicator_one (h.1.inter (mcut _ _))).symm
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hi : Integrable (X.indicator (1 : F n → ℝ)) :=
    (integrable_indicator_iff h.1).mpr (integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr h.fin)))
  apply continuousAt_of_dominated _ _ hi
  · have hne : ∀ᵐ x : F n, x i ≠ t := by
      rw [ae_iff]
      simp only [not_not,volume_pi]
      exact Measure.pi_hyperplane (α := fun _ : Fin n => ℝ) _ i t
    filter_upwards [hne] with x hx
    apply (continuousAt_const (y:=f t x)).congr
    · rcases lt_or_gt_of_ne hx with hl|hg
      · filter_upwards [lt_mem_nhds hl] with s hs
        have h₁ : x ∈ cut i t := hl.le
        have h₂ : x ∈ cut i s := le_of_lt hs
        unfold f Set.indicator
        split_ifs with h₂x h₃x <;> simp_all only [Set.mem_inter_iff,and_true,and_false,h₁,h₂,not_true_eq_false]
      · filter_upwards [gt_mem_nhds hg] with s hs
        have h₁ : x ∉ cut i t := not_le.mpr hg
        have h₂ : x ∉ cut i s := not_le.mpr hs
        unfold f Set.indicator
        split_ifs with h₂x h₃x <;> simp_all only [Set.mem_inter_iff,and_true,and_false,h₁,h₂,not_true_eq_false]
  · exact Eventually.of_forall fun s =>
      (stronglyMeasurable_const.indicator (h.1.inter (mcut i s))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    filter_upwards with x
    by_cases hx : x ∈ X
    · by_cases hs : x ∈ cut i s <;> simp [f,hx,hs]
    · simp [f,hx]

theorem cut_exact (h : Fig X T) (hp : 0 < vol X) (i : Fin n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : ∃ s, vol (X ∩ cut i s) = r * vol X := by
  obtain ⟨a,b,hs,_⟩ := h.2
  have ne : X.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc] at hp
    simp [vol] at hp
  obtain ⟨x,hx⟩ := ne
  have hl : X ∩ cut i (a i) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro y hy
    exact (not_le_of_gt ((inbox.mp (hs hy.1)) i).1) hy.2
  have hu : X ∩ cut i (b i) = X :=
    inter_eq_self_of_subset_left (fun y hy => ((inbox.mp (hs hy)) i).2)
  have hab := (((inbox.mp (hs hx)) i).1.trans_le ((inbox.mp (hs hx)) i).2).le
  obtain ⟨s,_,he⟩ := intermediate_value_Icc hab (cut_cont h i).continuousOn
    (show r * vol X ∈ Icc (vol (X ∩ cut i (a i))) (vol (X ∩ cut i (b i))) from by
      rw [hl,hu]
      exact ⟨by simpa [vol] using mul_nonneg hr hp.le,mul_le_of_le_one_left hp.le hr'⟩)
  exact ⟨s,he⟩
end SL.Grid
