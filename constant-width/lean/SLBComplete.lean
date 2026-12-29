import SLBMax
noncomputable section
open Metric Real
open scoped RealInnerProductSpace
namespace SL
variable {n : ℕ} {K : Set (E n)}
set_option maxHeartbeats 500000

lemma full_opposite (hd : diamTwo K) (hf : fullTwo K)
    {v z : E n} (hv : ‖v‖ = 1) (hz : z ∈ K)
    (hm : ∀ y ∈ K, ⟪v,y⟫ ≤ ⟪v,z⟫) : z - (2:ℝ) • v ∈ K := by
  apply hf
  intro y hy
  rw [show z - (2:ℝ) • v - y = z-y - (2:ℝ) • v by abel]
  by_contra! h
  have ht : ⟪v,z-y⟫ < ‖z-y‖ ^ 2 / 4 := by
    have hs := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℕ) ≠ 0)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v (z-y),norm_smul,
      hv,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
    linarith only [hs]
  obtain ⟨s,hs,hg⟩ := exists_between ht
  have hp : 0 < s := by
    rw [inner_sub_right] at hs
    linarith only [hs,hm y hy]
  let d := s • v - (z-y)
  have hdir : 0 < ⟪v,d⟫ := by
    unfold d
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    linarith only [hs]
  have hgap : 0 < ‖z-y‖^2 - 4*s := by linarith only [hg]
  let t := min 1 ((‖z-y‖^2 - 4*s) / (‖d‖^2 + 1))
  have ht : 0 < t := lt_min one_pos (div_pos hgap (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hsm : t * ‖d‖^2 ≤ ‖z-y‖^2 - 4*s := by
    have h₁ : t * (‖d‖^2 + 1) ≤ ‖z-y‖^2 - 4*s :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [ht,h₁]
  have hx : z + t • d ∈ K := by
    apply hf
    intro u hu
    have hzu := hd z hz u hu
    have hzu2 : ‖z-u‖^2 ≤ 4 := by nlinarith only [hzu,norm_nonneg (z-u)]
    have hyu2 : ‖(z-u)-(z-y)‖^2 ≤ 4 := by
      rw [show (z-u)-(z-y) = y-u by abel]
      nlinarith only [hd y hy u hu,norm_nonneg (y-u)]
    rw [norm_sub_sq_real] at hyu2
    have hvu : ⟪z-u,v⟫ ≤ 2 := by
      apply (real_inner_le_norm _ _).trans
      rwa [hv,mul_one]
    have hmix : 2 * ⟪z-u,d⟫ ≤ 4*s+4-‖z-y‖^2-‖z-u‖^2 := by
      unfold d
      rw [inner_sub_right,real_inner_smul_right]
      linarith only [hyu2,mul_le_mul_of_nonneg_left hvu hp.le]
    rw [show z + t • d - u = (z-u) + t • d by abel]
    suffices h₁ : ‖(z-u) + t • d‖ ^ 2 ≤ 4 by
      nlinarith only [h₁,sq_nonneg (‖(z-u) + t • d‖ - 2)]
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    linarith only [mul_le_mul_of_nonneg_left hmix ht.le,
      mul_le_mul_of_nonneg_left hsm ht.le,
      mul_le_mul_of_nonneg_left hzu2 (sub_nonneg.mpr ht1)]
  have he := hm _ hx
  rw [inner_add_right,real_inner_smul_right] at he
  linarith only [he,mul_pos ht hdir]

theorem complete : Complete := by
  intro n _ K hne hk
  obtain ⟨L,hKL,hd,hf⟩ := maximal_two (K:=K) hk
  have hL := hne.mono hKL
  have hc := full_compact hL hd hf
  refine ⟨L,⟨hc,full_convex hd hf,?_⟩,hKL⟩
  intro v hv
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hL (f:=fun z => ⟪v,z⟫) (by fun_prop)
  refine ⟨z,hz,z-(2:ℝ) • v,full_opposite hd hf hv hz (fun _ h => hmax h),?_,?_⟩
  · rw [sub_sub_cancel,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    norm_num
  · intro x hx y hy
    apply (real_inner_le_norm _ _).trans
    rw [hv,one_mul]
    exact hd x hx y hy

#print axioms complete
end SL
