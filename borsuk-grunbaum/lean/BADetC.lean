import BCBase
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace
namespace BU.AuxT
variable {n : ℕ}

theorem smaller : 0 < 1-sC^2 := by norm_num [sC]
theorem bp : 0 < bC := by norm_num [bC]
theorem mp : 0 < MC := mul_pos smaller (pow_pos bp _)
def r : ℝ := (Real.sqrt MC)⁻¹
theorem rp : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr mp)
theorem r2 : r ^ 2 = MC⁻¹ := by rw [r, inv_pow, Real.sq_sqrt mp.le]

/-- On a positive-measure piece, the linear formula is globally contractive.
Steinhaus supplies a neighborhood of zero on which this holds directly. -/
theorem contract_piece {R : E n → E n} (hr : Reflect R) {D : Set (E n)}
    (hm : MeasurableSet D) (hd : 0 < volume D)
    (L : E n →ₗ[ℝ] E n) (hL : ∀ x ∈ D, R x = L x) (z : E n) : ‖L z‖ ≤ ‖z‖ := by
  have hc : Continuous (fun t : ℝ => t • z) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) :=
    hc.tendsto' _ _ (zero_smul _ _)
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, t • z ∈ D - D := h0
    (volume.sub_mem_nhds_zero_of_addHaar_pos D hm hd)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_sub.mp ht'
  have h := hr.lip.dist_le_mul x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, hL _ hx, hL _ hy, ← map_sub, hxy,
    map_smul, norm_smul, Real.norm_of_nonneg ht.le] at h
  exact le_of_mul_le_mul_left h ht

/-- Volume comparison on the unit ball, including dimension zero. -/
private theorem expand_det {c : ℝ} (hc : 0 < c) (F : E n →ₗ[ℝ] E n)
    (hf : ∀ x, c * ‖x‖ ≤ ‖F x‖) : c^n ≤ |LinearMap.det F| := by
  have hsur : Function.Surjective F := by
    apply LinearMap.surjective_of_injective
    intro x y hxy
    have h := hf (x-y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _)))
  let D := ball (0 : E n) 1
  have hsub : ball (0 : E n) c ⊆ F '' D := by
    intro y hy
    obtain ⟨x,rfl⟩ := hsur y
    rw [mem_ball,dist_zero_right] at hy
    exact ⟨x, mem_ball.mpr (by rw [dist_zero_right]; nlinarith [hf x]),rfl⟩
  have h := (measure_mono (μ := volume) hsub)
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_ball_of_pos _ _ hc,
    finrank_euclideanSpace_fin] at h
  apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
  exact (ENNReal.mul_le_mul_right (measure_ball_pos volume (0 : E n) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp h

def Jp (L : E n →ₗ[ℝ] E n) := r • (LinearMap.id - sC • L)
def Jm (L : E n →ₗ[ℝ] E n) := (-r) • (LinearMap.id + sC • L)

theorem det_pair (L : E n →ₗ[ℝ] E n) (h : ∀ z, ‖L z‖ ≤ ‖z‖) :
    1 ≤ (bC ^ n)^2 * (|LinearMap.det (Jp L)| * |LinearMap.det (Jm L)|) := by
  have h1 := expand_det smaller
    ((LinearMap.id - sC • L).comp (LinearMap.id + sC • L)) (by
    intro x
    have he : ((LinearMap.id - sC • L).comp (LinearMap.id + sC • L)) x =
        x - (sC^2) • L (L x) := by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul, smul_add, pow_two,
        mul_smul]
      module
    rw [he]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left ((h (L x)).trans (h x)) (sq_nonneg sC)])
  rw [LinearMap.det_comp, abs_mul] at h1
  rw [Jp,Jm,LinearMap.det_smul, LinearMap.det_smul,finrank_euclideanSpace_fin,
    abs_mul, abs_mul,abs_pow,abs_pow,abs_neg,abs_of_pos rp]
  have h2 : bC^2 * r^2 * (1 - sC^2) = 1 := by
    rw [r2, show bC^2 * MC⁻¹ * (1-sC^2) = MC*MC⁻¹ by unfold MC; ring]
    exact mul_inv_cancel₀ mp.ne'
  calc
    _ = (bC^2 * r^2 * (1 - sC^2))^n := by rw [h2,one_pow]
    _ = (bC^n)^2 * (r^n)^2 * (1 - sC^2)^n := by rw [mul_pow,mul_pow,← pow_mul,
      ← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm 2 n]
    _ ≤ _ := by
      have h3 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (sq_nonneg (bC^n)) (sq_nonneg (r^n)))
      exact h3.trans_eq (by ring)
#print axioms contract_piece
#print axioms det_pair
end BU.AuxT
