import BBLinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BU

theorem ga_sq_lip {n : ℕ} {f : E n → ℝ} (hl : LipschitzWith 10 f) :
    Integrable (fun x => (f x)^2) (ga n) := by
  apply (((ga_int n).const_mul 200).add (integrable_const (2 * (f 0)^2))).mono'
  · exact (hl.continuous.pow 2).aestronglyMeasurable
  filter_upwards with x
  have h := hl.dist_le_mul x 0
  norm_num [Real.dist_eq] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f x)^2 ≤ 200*‖x‖^2 + 2*(f 0)^2
  nlinarith [sq_nonneg (f x - 2*f 0)]

theorem ga_int_lip {n : ℕ} {f : E n → ℝ} (hl : LipschitzWith 10 f) :
    Integrable f (ga n) := by
  apply ((ga_sq_lip hl).add (integrable_const 1)).mono' hl.continuous.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |f x| ≤ (f x)^2 + 1
  rw [← sq_abs]
  nlinarith [sq_nonneg (|f x| - 1/2)]

namespace Arc
abbrev Z (n : ℕ) := E n × E n
abbrev μ (n : ℕ) := (ga n).prod (ga n)
variable {n : ℕ}

def X (t : ℝ) (z : Z n) := Real.cos t • z.1 + Real.sin t • z.2
def Y (t : ℝ) (z : Z n) := Real.sin t • z.1 - Real.cos t • z.2

theorem rot (n : ℕ) (t : ℝ) :
    MeasurePreserving (fun z : Z n => (X t z, Y t z)) (μ n) (μ n) := by
  exact ga_rot n _ _ (by linarith [Real.sin_sq_add_cos_sq t])

theorem fst (n : ℕ) : MeasurePreserving Prod.fst (μ n) (ga n) :=
  ⟨measurable_fst, by simp [μ]⟩

theorem snd (n : ℕ) : MeasurePreserving Prod.snd (μ n) (ga n) :=
  ⟨measurable_snd, by simp [μ]⟩

theorem rotate (n : ℕ) (t : ℝ) : MeasurePreserving (X t) (μ n) (ga n) :=
  (fst n).comp (rot n t)

theorem lift_int {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    {m' : Measure β} {g : α → β} (hg : MeasurePreserving g m m') {f : β → ℝ}
    (hf : Integrable f m') : Integrable (fun x => f (g x)) m :=
  (hg.integrable_comp hf.aestronglyMeasurable).mpr hf

theorem lift_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    {m' : Measure β} {g : α → β} (hg : MeasurePreserving g m m') {f : β → ℝ}
    (hf : Integrable f m') : (∫ x, f (g x) ∂m) = ∫ x, f x ∂m' := by
  rw [← integral_map hg.measurable.aemeasurable (f := f) (by
    rw [hg.map_eq]; exact hf.aestronglyMeasurable), hg.map_eq]

theorem der (t : ℝ) (z : Z n) : HasDerivAt (fun u => X u z) (-Y t z) t := by
  unfold X Y
  rw [neg_sub, sub_eq_neg_add]
  exact ((Real.hasDerivAt_cos t).smul_const z.1).add
      ((Real.hasDerivAt_sin t).smul_const z.2) |>.congr_deriv (by rw [neg_smul])

theorem ds (x y : ℝ) : |Real.sin x - Real.sin y| ≤ dist x y := by
  have h : LipschitzWith 1 Real.sin := by
    apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_sin
    intro t
    rw [Real.deriv_sin]
    exact_mod_cast (show ‖Real.cos t‖ ≤ 1 by simpa using Real.abs_cos_le_one t)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

theorem dc (x y : ℝ) : |Real.cos x - Real.cos y| ≤ dist x y := by
  have h : LipschitzWith 1 Real.cos := by
    apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_cos
    intro t
    rw [Real.deriv_cos, nnnorm_neg]
    exact_mod_cast (show ‖Real.sin t‖ ≤ 1 by simpa using Real.abs_sin_le_one t)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

theorem dX (z : Z n) (x y : ℝ) :
    dist (X x z) (X y z) ≤ (‖z.1‖ + ‖z.2‖) * dist x y := by
  unfold X
  rw [dist_eq_norm, add_sub_add_comm, ← sub_smul, ← sub_smul]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (_+_), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (dc x y) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (ds x y) (norm_nonneg _))

end Arc
end BU
