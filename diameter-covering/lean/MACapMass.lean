import MAAxis
noncomputable section
open Real Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace Classical
namespace MM.C
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem int_slice_le {v : ι → E n} {d : ℝ} {q : ι → ℝ} {C : ℝ}
    (h : ∀ g : E n, (∑ i, (slice (v i) d).indicator (fun _ => q i) g) ≤
      (closedBall (0:E n) 1).indicator (fun _ => C) g) :
    (∑ i, volume.real (slice (v i) d) * q i) ≤ vol n * C := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ((slice (v i) d).indicator (fun _ => q i)) volume := by
    intro i _
    rw [integrable_indicator_iff (measurable_slice _ _),integrableOn_const]
    exact Or.inr (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top)
  have htop : Integrable ((closedBall (0:E n) 1).indicator (fun _ => C)) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall,integrableOn_const]
    exact Or.inr measure_closedBall_lt_top
  have ht := integral_mono (integrable_finset_sum _ hint) htop h
  rw [integral_finset_sum _ hint,integral_indicator_const _ measurableSet_closedBall,unit_vol] at ht
  simpa only [integral_indicator_const _ (measurable_slice _ _),smul_eq_mul] using ht

def keep (P : Patch) (δ ε : ℝ) (x y : E n) (p : ℝ) :=
  if good P δ ε ⟪x,y⟫ then p else 0

theorem mass {x : ι → E n} {p : ι → ℝ} {δ : ℝ} (P : Patch) (ε : ℝ)
    (hp : Law p) (hx : ∀ i, ‖x i‖ = 1) (hc : Caps x p δ)
    {y : E n} (hy : ‖y‖ = 1) {v : ι → E n}
    (hv : ∀ i, x i - P.b • y = ‖x i - P.b • y‖ • v i) :
    (∑ i, volume.real (slice (v i) P.d) * keep P δ ε (x i) y (p i)) ≤
      vol n * exp (n*(base+δ)) := by
  apply int_slice_le
  intro g
  by_cases hg : g ∈ closedBall (0:E n) 1
  · rw [Set.indicator_of_mem hg]
    let z := axis P y g
    by_cases hz : z = 0
    · apply le_trans (b := ∑ _ : ι, (0:ℝ)) _ (by simp [exp_pos,exp_nonneg])
      apply Finset.sum_le_sum
      intro i _
      by_cases h : g ∈ slice (v i) P.d
      · rw [Set.indicator_of_mem h,keep]
        split_ifs with ht
        · have h0 := hit_slice (hx i) hy (hv i) h ht
          change (root+δ)*‖z‖ < ⟪x i,z⟫ at h0
          simp [hz] at h0
        · exact le_rfl
      · rw [Set.indicator_of_not_mem h]
    · have hpos := norm_pos_iff.2 hz
      let u := ‖z‖⁻¹ • z
      have hu : ‖u‖ = 1 := by
        rw [show u = ‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
            inv_mul_cancel₀ hpos.ne']
      refine le_trans ?_ (hc u hu)
      apply Finset.sum_le_sum
      intro i _
      have hn := hp.nonneg i
      by_cases h : g ∈ slice (v i) P.d
      · rw [Set.indicator_of_mem h,keep]
        by_cases ht : good P δ ε ⟪x i,y⟫
        · have h0 := hit_slice (hx i) hy (hv i) h ht
          have h1 : √(1/3:ℝ)+δ ≤ ⟪x i,u⟫ := by
            rw [show u = ‖z‖⁻¹ • z from rfl,real_inner_smul_right,le_inv_mul_iff₀ hpos,mul_comm]
            exact h0.le
          rw [if_pos ht,if_pos h1]
        · rw [if_neg ht]
          split_ifs <;> first | exact hn | exact le_rfl
      · rw [Set.indicator_of_not_mem h]
        split_ifs <;> first | exact hn | exact le_rfl
  · rw [Set.indicator_of_not_mem hg]
    apply le_of_eq
    exact Finset.sum_eq_zero fun i _ => Set.indicator_of_not_mem (fun h => hg h.1) _
end MM.C
