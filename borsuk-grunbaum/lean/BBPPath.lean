import BBPEnergy
import Mathlib.Analysis.Calculus.Rademacher
noncomputable section
open MeasureTheory Filter
namespace BU.Arc
variable {n : ℕ} {f : E n → ℝ}

def F (f : E n → ℝ) (t : ℝ) (z : Z n) := f (X t z) * f z.1
def B (f : E n → ℝ) (z : Z n) := 100*(‖z.1‖^2+‖z.2‖^2) + (f z.1)^2
def A (f : E n → ℝ) (t : ℝ) := ∫ z, F f t z ∂μ n

theorem F_meas (hl : LipschitzWith 10 f) (t : ℝ) : Measurable (F f t) :=
  (hl.continuous.measurable.comp (rotate n t).measurable).mul
      (hl.continuous.measurable.comp measurable_fst)

theorem F_int (hl : LipschitzWith 10 f) (t : ℝ) : Integrable (F f t) (μ n) := by
  apply ((lift_int (rotate n t) (ga_sq_lip hl)).add
       (lift_int (fst n) (ga_sq_lip hl))).mono' (F_meas hl t).aestronglyMeasurable
  filter_upwards with z
  change ‖f (X t z)*f z.1‖ ≤ (f (X t z))^2+(f z.1)^2
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f (X t z)), ← sq_abs (f z.1)]
  nlinarith [sq_nonneg (|f (X t z)| - |f z.1|)]

theorem B_int (hl : LipschitzWith 10 f) : Integrable (B f) (μ n) :=
  (((lift_int (fst n) (ga_int n)).add (lift_int (snd n) (ga_int n))).const_mul _).add
       (lift_int (fst n) (ga_sq_lip hl))

theorem F_lip (hl : LipschitzWith 10 f) (z : Z n) :
    LipschitzWith (Real.nnabs (B f z)) (fun t => F f t z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold F
  rw [Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs]
  have h := hl.dist_le_mul (X x z) (X y z)
  norm_num only [Real.dist_eq, NNReal.coe_ofNat] at h
  calc
    _ ≤ 10 * ((‖z.1‖+‖z.2‖)*dist x y)*|f z.1| :=
      mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_left (dX z x y) (by norm_num))) (abs_nonneg _)
    _ = (10 * (‖z.1‖+‖z.2‖)*|f z.1|) * dist x y := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      apply le_trans _ (le_abs_self _)
      unfold B
      rw [← sq_abs (f z.1)]
      nlinarith [sq_nonneg (10*‖z.1‖-|f z.1|), sq_nonneg (10*‖z.2‖-|f z.1|),
        sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem F_der (hl : LipschitzWith 10 f) (t : ℝ) :
    ∀ᵐ z ∂μ n, HasDerivAt (fun u => F f u z) (G f t z) t := by
  have hac : ga n ≪ volume := withDensity_absolutelyContinuous _ _
  have hd : ∀ᵐ x ∂ga n, DifferentiableAt ℝ f x :=
    hac.ae_le (hl.ae_differentiableAt (μ := volume))
  filter_upwards [(rotate n t).quasiMeasurePreserving.ae hd] with z hz
  have h := hz.hasFDerivAt.comp_hasDerivAt t (der t z)
  rw [map_neg] at h
  exact h.mul_const _

theorem A_der (hl : LipschitzWith 10 f) (t : ℝ) :
    Integrable (G f t) (μ n) ∧ HasDerivAt (A f) (∫ z, G f t z ∂μ n) t :=
  hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F f) (F' := G f t) (bound := B f) (x₀ := t) (μ := μ n) one_pos
    (Eventually.of_forall (fun u => (F_meas hl u).aestronglyMeasurable))
    (F_int hl t) (G_meas hl t).aestronglyMeasurable
    (ae_of_all _ (fun z => (F_lip hl z).lipschitzOnWith)) (B_int hl) (F_der hl t)
end BU.Arc
