import BBMoment
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace BU

theorem ga_vec_sq_int {n : ℕ} (v : E n) :
    Integrable (fun x : E n => ⟪v,x⟫ ^ 2) (ga n) := by
  apply ((ga_int n).const_mul (‖v‖^2)).mono'
  · apply Continuous.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) _

theorem ga_vec_sq {n : ℕ} (v : E n) :
    (∫ x : E n, ⟪v,x⟫ ^ 2 ∂ga n) = ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (n : ℝ) ≠ 0 := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hv (Subsingleton.elim _ _)
    exact_mod_cast hn
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have eq (i : Fin n) : (∫ x : E n, ⟪v,x⟫ ^ 2 ∂ga n) =
      ‖v‖^2 * (∫ x : E n, ⟪e i,x⟫ ^ 2 ∂ga n) := by
    let w := ‖v‖ • e i
    have h : ‖w‖ = ‖v‖ := by simp [w, norm_smul, e.norm_eq_one]
    let R := (Submodule.span ℝ {w - v})ᗮ.reflection
    have he : R w = v := Submodule.reflection_sub h
    rw [← (ga_linear_iso n R).integral_comp R.toMeasurableEquiv.measurableEmbedding
      (fun x => ⟪v,x⟫^2), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    conv_lhs => rw [← he, R.inner_map_map]
    change ⟪‖v‖ • e i, x⟫^2 = _
    rw [real_inner_smul_left, mul_pow]
  have hs : (∑ i, ∫ x : E n, ⟪e i,x⟫ ^ 2 ∂ga n) = n := by
    rw [← integral_finset_sum _ (fun i _ => ga_vec_sq_int (e i)), ← ga_moment n]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner x
  apply mul_left_cancel₀ hn
  have he : (∑ _ : Fin n, ∫ x : E n, ⟪v,x⟫ ^ 2 ∂ga n) =
      ∑ i, ‖v‖^2 * (∫ x : E n, ⟪e i,x⟫ ^ 2 ∂ga n) :=
    Finset.sum_congr rfl (fun i _ => eq i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, hs, mul_comm (‖v‖ ^ 2)] using he

theorem ga_linear_sq {n : ℕ} (T : E n →L[ℝ] ℝ) :
    (∫ x, (T x)^2 ∂ga n) = ‖T‖^2 := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective T
  rw [LinearIsometryEquiv.norm_map]
  exact ga_vec_sq v

end BU
