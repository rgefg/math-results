import DPInterfaces
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP
namespace VA
variable {n : ℕ} {ι : Type} [Fintype ι] {x : ι → E n} {p : ι → ℝ} {t U L : ℝ}

def hot (x : ι → E n) (p : ι → ℝ) (t L : ℝ) :=
  closedBall (0:E n) 1 ∩ {g | L < mass x p t g}

theorem hot_meas : MeasurableSet (hot x p t L) := by
  have hm : Measurable (mass x p t) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (isOpen_lt continuous_const
      (continuous_const.inner continuous_id)).measurableSet measurable_const measurable_const
  exact measurableSet_closedBall.inter (measurableSet_lt measurable_const hm)

theorem upper (hl : 0 ≤ L)
    (h : ∀ g : E n, ‖g‖ ≤ 1 → mass x p t g ≤ U) :
    (∑ i, volume.real (C.slice (x i) t) * p i) ≤
      C.vol n * L + volume.real (hot x p t L) * U := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ((C.slice (x i) t).indicator (fun _ => p i)) volume := by
    intro i _
    rw [integrable_indicator_iff (C.measurable_slice _ _),integrableOn_const]
    exact Or.inr (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top)
  have htop : Integrable ((closedBall (0:E n) 1).indicator (fun _ => L)) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall,integrableOn_const]
    exact Or.inr measure_closedBall_lt_top
  have hmid : Integrable ((hot x p t L).indicator (fun _ => U)) volume := by
    rw [integrable_indicator_iff hot_meas,integrableOn_const]
    exact Or.inr (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top)
  have hle : (fun g => ∑ i, (C.slice (x i) t).indicator (fun _ => p i) g) ≤
      (closedBall (0:E n) 1).indicator (fun _ => L) + (hot x p t L).indicator (fun _ => U) := by
    intro g
    dsimp only [Pi.add_apply]
    by_cases hg : g ∈ closedBall (0:E n) 1
    · rw [Set.indicator_of_mem hg]
      have he : (∑ i, (C.slice (x i) t).indicator (fun _ => p i) g) = mass x p t g := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Set.indicator,C.slice,Set.mem_inter_iff,hg,true_and,Set.mem_setOf_eq]
      rw [he]
      by_cases ht : L < mass x p t g
      · rw [Set.indicator_of_mem (show g ∈ hot x p t L from ⟨hg,ht⟩)]
        exact (h _ (by simpa [mem_closedBall] using hg)).trans (le_add_of_nonneg_left hl)
      · rw [Set.indicator_of_not_mem (show g ∉ hot x p t L from fun hh => ht hh.2),add_zero]
        exact not_lt.mp ht
    · rw [Set.indicator_of_not_mem hg,
        Set.indicator_of_not_mem (show g ∉ hot x p t L from fun hh => hg hh.1),add_zero]
      exact (Finset.sum_eq_zero (fun i _ => Set.indicator_of_not_mem (fun hh => hg hh.1) _)).le
  have ht := integral_mono (integrable_finset_sum _ hi) (htop.add hmid) hle
  simp only [Pi.add_apply] at ht
  rw [integral_finset_sum _ hi,integral_add htop hmid,integral_indicator_const _ measurableSet_closedBall,
    C.unit_vol,integral_indicator_const _ hot_meas] at ht
  simpa only [integral_indicator_const _ (C.measurable_slice _ _),smul_eq_mul] using ht
end VA
end MM.DP
