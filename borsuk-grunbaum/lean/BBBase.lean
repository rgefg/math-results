import BUDef
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal
namespace BU

theorem rawGauss (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ x : E n, Real.exp (-(a ^ 2 / 2) * ‖x‖ ^ 2)) =
      (Real.sqrt (2 * Real.pi) / a)^n := by
  have h := (PiLp.volume_preserving_equiv_symm (Fin n)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin n)).symm.measurableEmbedding
    (fun x : E n => Real.exp (-(a ^ 2 / 2) * ‖x‖ ^ 2))
  rw [← h]
  trans (∫ x : Fin n → ℝ, ∏ i, Real.exp (-(a ^ 2 / 2) * x i ^ 2))
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Real.exp_sum, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    simp [Real.norm_eq_abs]
  · rw [integral_fintype_prod_eq_pow (Fin n) (fun x : ℝ => Real.exp (-(a ^ 2 / 2) * x ^ 2)),
      integral_gaussian, Fintype.card_fin]
    rw [show Real.pi / (a ^ 2 / 2) = 2 * Real.pi / (a ^ 2) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]

theorem rawInt (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E n => Real.exp (-(a ^ 2 / 2) * ‖x‖ ^ 2)) volume :=
  Integrable.of_integral_ne_zero (by rw [rawGauss n a ha]; positivity)

theorem density_meas (n : ℕ) : Measurable (fun x : E n => density x) := by
  unfold density
  fun_prop

theorem density_pos {n : ℕ} (x : E n) : 0 < density x := by
  unfold density
  positivity

theorem ga_integral (n : ℕ) (f : E n → ℝ) :
    (∫ x, f x ∂ga n) = ∫ x, density x * f x := by
  unfold ga
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_meas n).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le, smul_eq_mul]

instance ga_prob (n : ℕ) : IsProbabilityMeasure (ga n) := by
  have h : Integrable (fun x : E n => density x) volume := by
    have : (fun x : E n => density x) = fun x =>
        Real.exp (-((1:ℝ)^2 / 2) * ‖x‖ ^ 2) / (Real.sqrt (2 * Real.pi))^n := by
      ext x
      unfold density
      congr 2
      ring
    rw [this]
    exact (rawInt n 1 one_pos).div_const _
  have d : (∫ x : E n, density x) = 1 := by
    unfold density
    rw [integral_div]
    have ht : (fun x : E n => Real.exp (-(‖x‖^2 / 2))) =
        fun x => Real.exp (-((1:ℝ)^2 / 2) * ‖x‖ ^ 2) := by
      ext x
      congr 1
      ring
    rw [ht, rawGauss n 1 one_pos, div_one, div_self (by positivity)]
  constructor
  rw [ga, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => (density_pos x).le), d,
    ENNReal.ofReal_one]

theorem ga_preserving_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    (d : X → ℝ≥0∞) (hd : Measurable d) (hi : ∀ x, d (T x) = d x) :
    MeasurePreserving T (μ.withDensity d) (μ.withDensity d) := by
  refine ⟨hT.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hT.measurable hS, withDensity_apply _ (hT.measurable hS),
    withDensity_apply _ hS]
  have h := setLIntegral_map (μ := μ) hS hd hT.measurable
  simp only [hT.map_eq, hi] at h
  exact h.symm

theorem ga_linear_iso (n : ℕ) (T : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving T (ga n) (ga n) := by
  apply ga_preserving_density T.measurePreserving _ (density_meas n).ennreal_ofReal
  intro x
  simp [density]

theorem ga_iso (n : ℕ) : MeasurePreserving (fun x : E n => -x) (ga n) (ga n) :=
  ga_linear_iso n (LinearIsometryEquiv.neg ℝ)

theorem ga_rot (n : ℕ) (a b : ℝ) (h : a^2 + b^2 = 1) :
    MeasurePreserving (fun z : E n × E n => (a • z.1 + b • z.2, b • z.1 - a • z.2))
      ((ga n).prod (ga n)) ((ga n).prod (ga n)) := by
  let T : (E n × E n) →ₗ[ℝ] (E n × E n) :=
    { toFun := fun z => (a • z.1 + b • z.2, b • z.1 - a • z.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  have hT (z) : T z = (a • z.1 + b • z.2, b • z.1 - a • z.2) := rfl
  have hcomp : T.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hT]
    apply Prod.ext
    · change a • (a • z.1 + b • z.2) + b • (b • z.1 - a • z.2) = z.1
      calc
        _ = (a^2+b^2) • z.1 := by module
        _ = _ := by rw [h, one_smul]
    · change b • (a • z.1 + b • z.2) - a • (b • z.1 - a • z.2) = z.2
      calc
        _ = (a^2+b^2) • z.2 := by module
        _ = _ := by rw [h, one_smul]
  have det : (LinearMap.det T)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hv : MeasurePreserving T (volume.prod volume) (volume.prod volume) := by
    refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
    have ht : |LinearMap.det T| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, det, Real.sqrt_one]
    haveI : Measure.IsAddHaarMeasure ((volume : Measure (E n)).prod (volume : Measure (E n))) :=
      Measure.prod.instIsAddHaarMeasure _ _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ((volume : Measure (E n)).prod (volume : Measure (E n))) (abs_pos.mp (ht.symm ▸ one_pos)),
        abs_inv, ht, inv_one, ENNReal.ofReal_one, one_smul]
  have hd := (density_meas n).ennreal_ofReal
  unfold ga
  rw [prod_withDensity hd hd]
  refine ga_preserving_density hv _ ((hd.comp measurable_fst).mul (hd.comp measurable_snd)) ?_
  intro z
  rw [← ENNReal.ofReal_mul (density_pos _).le, ← ENNReal.ofReal_mul (density_pos _).le]
  have hn : ‖(T z).1‖^2 + ‖(T z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
    simp only [hT, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination (‖z.1‖^2+‖z.2‖^2) * h
  unfold density
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
  congr 3
  linarith only [hn]

end BU
