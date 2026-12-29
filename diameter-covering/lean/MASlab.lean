import MACaps
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.C
variable {n : ℕ}
def vol (n : ℕ) : ℝ := volume.real (ball (0:E n) 1)

theorem vol_pos (n : ℕ) : 0 < vol n :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:E n) one_pos).ne' measure_ball_lt_top.ne

theorem vol_eq {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0:E n) r) = r^n * vol n := by
  rw [Measure.addHaar_real_closedBall _ _ hr,finrank_euclideanSpace_fin]
  rfl

theorem unit_vol : volume.real (closedBall (0:E n) 1) = vol n := by
  rw [vol_eq zero_le_one,one_pow,one_mul]

def slice (v : E n) (d : ℝ) := closedBall (0:E n) 1 ∩ {g | d < ⟪v,g⟫}

theorem measurable_slice (v : E n) (d : ℝ) : MeasurableSet (slice v d) :=
  measurableSet_closedBall.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem lower {d ρ : ℝ} (hd : 0 ≤ d) (hr : 0 < ρ) (hs : d^2+ρ^2 < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (v : E n), ‖v‖ = 1 →
      ρ^n * vol n ≤ K * volume.real (slice v d) := by
  let b := √(1-ρ^2)
  have hb : d < b := (Real.lt_sqrt hd).2 (by linarith)
  let U := fun c : ℝ => {q : ℝ | d < q+c ∧ q+c < b}
  have hopen : ∀ c, IsOpen (U c) := fun c =>
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have hall : Set.Icc (-ρ) ρ ⊆ ⋃ c, U c := by
    intro q _
    exact Set.mem_iUnion.2 ⟨(d+b)/2-q,show d < q+((d+b)/2-q) ∧ q+((d+b)/2-q) < b from
      ⟨by linarith,by linarith⟩⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover _ hopen hall
  refine ⟨S.card,by positivity,?_⟩
  intro n v hv
  let F := fun c : ℝ => (fun g : E n => g + c • v) ⁻¹' slice v d
  have trans : ∀ c, volume (F c) = volume (slice v d) :=
    fun _ => measure_preimage_add_right volume _ _
  have cover : closedBall (0:E n) ρ ⊆ ⋃ c ∈ S, F c := by
    intro g hg
    rw [mem_closedBall,dist_zero_right] at hg
    have hg' := abs_real_inner_le_norm v g
    rw [hv,one_mul] at hg'
    obtain ⟨c,hc,hc'⟩ := Set.mem_iUnion₂.1 (hS (show ⟪v,g⟫ ∈ Set.Icc (-ρ) ρ from
      abs_le.1 (hg'.trans hg)))
    change d < ⟪v,g⟫+c ∧ ⟪v,g⟫+c < b at hc'
    refine Set.mem_iUnion₂.2 ⟨c,hc,?_⟩
    change g+c • v ∈ slice v d
    constructor
    · rw [mem_closedBall,dist_zero_right]
      apply le_of_sq_le_sq _ zero_le_one
      have hz : (⟪v,g⟫+c)^2 ≤ b^2 := by gcongr; exact hd.trans hc'.1.le; exact hc'.2.le
      rw [Real.sq_sqrt (show 0 ≤ 1-ρ^2 by nlinarith [sq_nonneg d])] at hz
      rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v g,norm_smul,hv,
        Real.norm_eq_abs,mul_one,sq_abs]
      nlinarith [pow_le_pow_left₀ (norm_nonneg g) hg 2,sq_nonneg ⟪v,g⟫]
    · change d < ⟪v,g+c • v⟫
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
      exact hc'.1
  have hfin : volume (⋃ c ∈ S,F c) ≠ ⊤ := by
    apply ne_of_lt
    apply measure_biUnion_lt_top S.finite_toSet
    intro c _
    rw [trans]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top
  rw [← vol_eq hr.le]
  refine (measureReal_mono cover hfin).trans ((measureReal_biUnion_finset_le S F).trans ?_)
  simp only [Measure.real,trans,Finset.sum_const,nsmul_eq_mul,le_refl]
end MM.C
