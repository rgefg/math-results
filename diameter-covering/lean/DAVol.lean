import SOBase
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DA
open C

theorem uniform_lower {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d ρ : ℝ}, 0 ≤ d → 0 < ρ → d^2+ρ^2+η ≤ 1 →
       ∀ {n : ℕ} (v : E n), ‖v‖ = 1 →
         ρ^n * vol n ≤ K * volume.real (slice v d) := by
  let U := fun c : ℝ => {q : ℝ | 0 < q+c ∧ q+c < η/4}
  have hopen : ∀ c, IsOpen (U c) := fun c =>
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have hall : Set.Icc (-1) 1 ⊆ ⋃ c, U c := by
    intro q _
    exact Set.mem_iUnion.2 ⟨η/8-q,show 0 < q+(η/8-q) ∧ q+(η/8-q) < η/4 from
      ⟨by linarith,by linarith⟩⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover _ hopen hall
  refine ⟨S.card,by positivity,?_⟩
  intro d ρ hd hr hs n v hv
  have hρ : ρ ≤ 1 := by nlinarith [sq_nonneg d]
  have hd' : d ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hη' : η ≤ 1 := by linarith [sq_nonneg d,sq_nonneg ρ]
  let F := fun c : ℝ => (fun g : E n => g + (c+d) • v) ⁻¹' slice v d
  have trans : ∀ c, volume (F c) = volume (slice v d) :=
    fun _ => measure_preimage_add_right volume _ _
  have cover : closedBall (0:E n) ρ ⊆ ⋃ c ∈ S, F c := by
    intro g hg
    rw [mem_closedBall,dist_zero_right] at hg
    have hg' := abs_real_inner_le_norm v g
    rw [hv,one_mul] at hg'
    obtain ⟨c,hc,hc'⟩ := Set.mem_iUnion₂.1 (hS (show ⟪v,g⟫ ∈ Set.Icc (-1) 1 from
      abs_le.1 (hg'.trans (hg.trans hρ))))
    change 0 < ⟪v,g⟫+c ∧ ⟪v,g⟫+c < η/4 at hc'
    refine Set.mem_iUnion₂.2 ⟨c,hc,?_⟩
    change g+(c+d) • v ∈ slice v d
    constructor
    · rw [mem_closedBall,dist_zero_right]
      apply le_of_sq_le_sq _ zero_le_one
      have hz : (⟪v,g⟫+(c+d))^2 ≤ (d+η/4)^2 :=
        pow_le_pow_left₀ (by linarith [hc'.1]) (by linarith [hc'.2]) _
      have hb : (d+η/4)^2 ≤ d^2+η := by nlinarith
      rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v g,norm_smul,hv,
        Real.norm_eq_abs,mul_one,sq_abs]
      linarith [pow_le_pow_left₀ (norm_nonneg g) hg 2,sq_nonneg ⟪v,g⟫]
    · change d < ⟪v,g+(c+d) • v⟫
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
      linarith [hc'.1]
  have hfin : volume (⋃ c ∈ S,F c) ≠ ⊤ := by
    apply ne_of_lt
    apply measure_biUnion_lt_top S.finite_toSet
    intro c _
    rw [trans]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top
  rw [← vol_eq hr.le]
  refine (measureReal_mono cover hfin).trans ((measureReal_biUnion_finset_le S F).trans ?_)
  simp only [Measure.real,trans,Finset.sum_const,nsmul_eq_mul,le_refl]
end MM.DA
