import BADetC
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Add
noncomputable section
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace BU.AuxT
variable {n : ℕ}

private theorem pair_exp (a b c d p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (hd : 1 ≤ p^2 * (a * b)) : 2 + (c+d) ≤ p * (a * Real.exp c + b * Real.exp d) := by
  let q := (c+d)/2
  have h0 : 2 + (c+d) ≤ 2 * Real.exp q := by dsimp [q]; linarith [Real.add_one_le_exp ((c+d)/2)]
  apply h0.trans
  apply le_of_sq_le_sq _ (by positivity)
  have h1 : (Real.exp q)^2 = Real.exp c * Real.exp d := by
    rw [sq,← Real.exp_add,← Real.exp_add,show q+q=c+d by dsimp [q];ring]
  rw [mul_pow,h1]
  have h2 := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (Real.exp_pos c).le (Real.exp_pos d).le)
  linarith [sq_nonneg (p * (a * Real.exp c - b * Real.exp d))]

def weight (f g : E n → E n) (x : E n) :=
  2 + ‖x‖^2 - (‖f x‖^2 + ‖g x‖^2) / 2

private theorem density_pos (x : E n) : 0 < density x := by unfold density; positivity

private theorem density_ratio (x y : E n) :
    density x * Real.exp ((‖x‖^2 - ‖y‖^2)/2) = density y := by
  unfold density
  rw [div_mul_eq_mul_div, ← Real.exp_add,show -(‖x‖^2 / 2) + (‖x‖^2 - ‖y‖^2)/2 =
      -(‖y‖^2 / 2) by ring]

private theorem pair_dens (x : E n) (f g : E n → E n) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 1 ≤ (bC^n)^2 * (a * b)) :
    density x * weight f g x ≤ bC^n * (a * density (f x) + b * density (g x)) := by
  have h := mul_le_mul_of_nonneg_left
    (pair_exp a b ((‖x‖^2 - ‖f x‖^2)/2) ((‖x‖^2 - ‖g x‖^2)/2) _
      ha hb (pow_pos bp _) hd) (density_pos x).le
  rw [← density_ratio x (f x),← density_ratio x (g x)]
  unfold weight
  linarith

private theorem dens_meas : Measurable (fun x : E n => ENNReal.ofReal (density x)) := by
  unfold density
  fun_prop

private theorem ga_integral {D : Set (E n)} (hm : MeasurableSet D) (q : E n → ℝ) :
    (∫ x in D, q x ∂ga n) = ∫ x in D, density x * q x := by
  unfold ga
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul dens_meas
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) q hm]
  simp_rw [ENNReal.toReal_ofReal (density_pos _).le,smul_eq_mul]

private theorem ga_integrable {q : E n → ℝ} (hq : Integrable q (ga n)) :
    Integrable (fun x => density x * q x) := by
  unfold ga at hq
  have h := (integrable_withDensity_iff_integrable_smul' dens_meas
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hq
  simpa only [ENNReal.toReal_ofReal (density_pos _).le, smul_eq_mul] using h

variable [IsProbabilityMeasure (ga n)]
private theorem jacobian {D : Set (E n)} (hm : MeasurableSet D)
    (f : E n → E n) (J : E n →ₗ[ℝ] E n) (w : E n)
    (he : ∀ x ∈ D, f x = J x + w) (hi : MeasurableEmbedding f) :
    IntegrableOn (fun x => |LinearMap.det J| * density (f x)) D ∧
    (ga n).real (f '' D) = ∫ x in D, |LinearMap.det J| * density (f x) := by
  have hf : ∀ x ∈ D, HasFDerivWithinAt f (J.toContinuousLinearMap) D x := by
    intro x hx
    have h : HasFDerivAt (fun y => J.toContinuousLinearMap y + w)
        J.toContinuousLinearMap x := J.toContinuousLinearMap.hasFDerivAt.add_const w
    exact h.hasFDerivWithinAt.congr (fun y hy => he y hy) (he x hx)
  have hd : Integrable (density (n := n)) := by
    simpa only [mul_one] using ga_integrable (n := n) (integrable_const (1:ℝ))
  constructor
  · exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (f' := fun _ => J.toContinuousLinearMap) hf hi.injective.injOn density).mp hd.integrableOn
  · have hd' := ga_integral (hi.measurableSet_image' hm) (fun _ => (1:ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hd'
    exact hd'.trans (integral_image_eq_integral_abs_det_fderiv_smul volume hm
      (f' := fun _ => J.toContinuousLinearMap) hf hi.injective.injOn density)

theorem on_piece {D : Set (E n)} (hm : MeasurableSet D)
    (f g : E n → E n) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (hw : Integrable (weight f g) (ga n))
    (J K : E n →ₗ[ℝ] E n) (w : E n)
    (he : ∀ x ∈ D, f x = J x + w) (he' : ∀ x ∈ D, g x = K x + w)
    (hd : 1 ≤ (bC^n)^2 * (|LinearMap.det J| * |LinearMap.det K|)) :
    (∫ x in D, weight f g x ∂ga n) ≤ bC^n * ((ga n).real (f '' D) + (ga n).real (g '' D)) := by
  obtain ⟨hi,h1⟩ := jacobian hm f J w he hf
  obtain ⟨hi',h2⟩ := jacobian hm g K w he' hg
  rw [ga_integral hm,h1,h2,← integral_add hi hi',← integral_const_mul]
  exact setIntegral_mono_on (ga_integrable hw).integrableOn
    ((hi.integrable.add hi'.integrable).const_mul _) hm
    (fun x _ => pair_dens x f g _ _ (abs_nonneg _) (abs_nonneg _) hd)
#print axioms on_piece
end BU.AuxT
