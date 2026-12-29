import MAPatch
noncomputable section
open Real Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace
namespace MM.C
variable {n : ℕ}

theorem patch_cover {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : Finset Patch,
      ∀ t ∈ Set.Icc (-1:ℝ) 1, ∃ P ∈ S, good P δ ε t := by
  classical
  choose P δ hδ hg using patch_pos he
  let U := fun u => {t | good (P u) (δ u) ε t}
  obtain ⟨A,-,hA⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).elim_nhds_subcover U
    (fun u _ => (good_open _ _ _).mem_nhds (hg u))
  obtain ⟨x,hx,-⟩ := Set.mem_iUnion₂.1 (hA (show (0:ℝ) ∈ Set.Icc (-1) 1 by simp))
  obtain ⟨w,hw,hmin⟩ := A.exists_min_image δ ⟨x,hx⟩
  refine ⟨δ w,hδ w,A.image P,?_⟩
  intro t ht
  obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.1 (hA ht)
  change good (P u) (δ u) ε t at h
  refine ⟨P u,Finset.mem_image_of_mem _ hu,lt_of_le_of_lt ?_ h.1,?_⟩
  · have hr := root_pos
    have hd := hδ w
    exact pow_le_pow_left₀ (add_pos hr hd).le (add_le_add_left (hmin u hu) root) 2
  · linarith [h.2,hmin u hu]

theorem direction (u x : E n) (hx : ‖x‖ = 1) :
    ∃ v : E n, ‖v‖ = 1 ∧ u = ‖u‖ • v := by
  by_cases hu : u = 0
  · exact ⟨x,hx,by simp [hu]⟩
  have hp := norm_pos_iff.2 hu
  exact ⟨‖u‖⁻¹ • u, by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne'],
    by rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]⟩

def axis (P : Patch) (y g : E n) := P.b • y + P.a • g

theorem hit_slice {P : Patch} {δ ε : ℝ} {x y v g : E n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : x-P.b • y = ‖x-P.b • y‖ • v)
    (hg : g ∈ slice v P.d) (ht : good P δ ε ⟪x,y⟫) :
    (root+δ)*‖axis P y g‖ < ⟪x,axis P y g⟫ := by
  have hn : ‖g‖ ≤ 1 := by simpa [mem_closedBall] using hg.1
  have hq : P.d < ⟪v,g⟫ := hg.2
  have h1 : ‖x-P.b • y‖ * P.d ≤ ⟪x,g⟫ - P.b * ⟪y,g⟫ := by
    conv_rhs => rw [← real_inner_smul_left,← inner_sub_left,hv,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hq.le (norm_nonneg (x-P.b • y))
  have h2 : ‖x-P.b • y‖ = √(1+P.b^2-2*P.b*⟪x,y⟫) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x-P.b • y)),norm_sub_sq_real,
      hx,real_inner_smul_right,norm_smul,hy,Real.norm_eq_abs,mul_one,sq_abs]
    congr 1
    ring
  rw [h2] at h1
  have h3 : ‖axis P y g‖^2 ≤ P.b^2 + 2*P.b*P.a*⟪y,g⟫ + P.a^2 := by
    rw [axis,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
      norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hy,mul_one,sq_abs,mul_pow,sq_abs]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hn 2) (sq_nonneg P.a)]
  have h4 := ht.1
  unfold hit at h4
  have h5 : ⟪x,axis P y g⟫ = P.b*⟪x,y⟫+P.a*⟪x,g⟫ := by
    rw [axis,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left h1 P.ha,sq_nonneg ((root+δ)-‖axis P y g‖)]
end MM.C
