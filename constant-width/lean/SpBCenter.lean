import SpBase
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Caratheodory Real Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace SL
set_option maxHeartbeats 500000
variable {n : ℕ} {A : Set (E n)} {d : ℝ}

lemma spNorm (hA : Acute d A) (hd : d<1) {x : E n} (hx : x ∈ convexHull ℝ A) :
    d + (1-d)/(n+1) ≤ ‖x‖^2 := by
  let s := minCardFinsetOfMemConvexHull hx
  have hs : (s : Set (E n)) ⊆ A := minCardFinsetOfMemConvexHull_subseteq hx
  have hc : s.card ≤ n+1 := by
    have ha := (affineIndependent_minCardFinsetOfMemConvexHull hx).card_le_finrank_succ
    have hb := ha.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe,finrank_euclideanSpace_fin] using hb
  have hh : x ∈ convexHull ℝ (s : Set (E n)) := mem_minCardFinsetOfMemConvexHull hx
  rw [Finset.convexHull_eq] at hh
  obtain ⟨w,hw,hw1,hxw⟩ := hh
  rw [Finset.centerMass_eq_of_sum_1 s id hw1] at hxw
  simp only [id_eq] at hxw
  have hsum : 1/((n:ℝ)+1) ≤ ∑ z ∈ s, w z ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
    simp only [one_mul,one_pow,hw1,sum_const,nsmul_eq_mul,mul_one] at h
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  have hproj : ∀ y ∈ s, d + (1-d)*w y ≤ ⟪y,x⟫ := by
    intro y hy
    have h : w y * (⟪y,y⟫-d) ≤ ∑ z ∈ s, w z * (⟪y,z⟫-d) :=
      single_le_sum (fun z hz => mul_nonneg (hw z hz)
        (sub_nonneg.mpr (hA.2.2.2.1 y (hs hy) z (hs hz)))) hy
    rw [real_inner_self_eq_norm_sq,hA.2.2.1 y (hs hy),one_pow] at h
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hw1,one_mul] at h
    rw [← hxw,inner_sum]
    simp only [real_inner_smul_right]
    linarith only [h]
  have hineq := sum_le_sum (s:=s) fun y hy =>
    mul_le_mul_of_nonneg_left (hproj y hy) (hw y hy)
  have hr : (∑ y ∈ s, w y * ⟪y,x⟫) = ‖x‖^2 := by
    calc
      _ = ⟪∑ y ∈ s, w y • y,x⟫ := by simp only [sum_inner,real_inner_smul_left]
      _ = _ := by rw [hxw,real_inner_self_eq_norm_sq]
  have hl : (∑ y ∈ s, w y * (d+(1-d)*w y)) = d + (1-d)*∑ y ∈ s, w y^2 := by
    simp only [mul_add,sum_add_distrib,←sum_mul,hw1,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hl,hr] at hineq
  have H := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hd.le)
  rw [mul_one_div] at H
  exact (add_le_add_left H d).trans hineq

theorem spCenter : SpCenter := by
  intro n _ d hd hd' A hA
  let S := closure (convexHull ℝ A)
  have ha : A ⊆ S := (subset_convexHull ℝ A).trans subset_closure
  have hn : S.Nonempty := hA.2.1.mono ha
  have hc : Convex ℝ S := (convex_convexHull ℝ A).closure
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn isClosed_closure.isComplete hc 0
  have hs : S ⊆ {x : E n | d + (1-d)/(n+1) ≤ ‖x‖^2} :=
    closure_minimal (fun _ h => spNorm hA hd' h) (isClosed_le continuous_const (by fun_prop))
  have he : d + (1-d)/(n+1) ≤ ‖x‖^2 := hs hx
  have hp : 0 < d + (1-d)/(n+1:ℝ) := by
    exact add_pos_of_nonneg_of_pos hd (div_pos (sub_pos.mpr hd') (by positivity))
  have hxp : 0 < ‖x‖ := (Real.sqrt_pos.mpr hp).trans_le
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,he⟩)
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hxp.ne']
  intro z hz
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hc hx).mp hm z (ha hz)
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  rw [real_inner_smul_left]
  apply (Real.sqrt_le_iff.mpr ⟨norm_nonneg x,he⟩).trans
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hxp).mpr (by linarith only [hi])
#print axioms spCenter
end SL
