import BUCoeff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Module
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ}

/-- Rotation identity and second moment needed by the model. -/
structure Law (n : ℕ) : Prop where
  integ : Integrable (fun x : E n => ‖x‖^2) (ga n)
  moment : (∫ x : E n, ‖x‖^2 ∂ga n) = n
  neg : MeasurePreserving (fun x : E n => -x) (ga n) (ga n)
  rot : ∀ a b : ℝ, a^2 + b^2 = 1 →
      MeasurePreserving (fun z : E n × E n => (a • z.1 + b • z.2, b • z.1 - a • z.2))
        ((ga n).prod (ga n)) ((ga n).prod (ga n))

section Pair
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → E n}
def pair (μ : Measure Ω) (f g : Ω → E n) := ∫ x, ⟪f x,g x⟫ ∂μ

theorem inner_int (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x,g x⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem pair_comm (μ : Measure Ω) (f g : Ω → E n) : pair μ f g = pair μ g f := by
  unfold pair
  simp_rw [real_inner_comm (g _) (f _)]

theorem pair_sq (μ : Measure Ω) (f : Ω → E n) : pair μ f f = ∫ x, ‖f x‖^2 ∂μ := by
  simp only [pair,real_inner_self_eq_norm_sq]

theorem pair_nonneg (μ : Measure Ω) (f : Ω → E n) : 0 ≤ pair μ f f := by
  rw [pair_sq]
  exact integral_nonneg (fun x => sq_nonneg _)

theorem pair_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    pair μ f (g + h) = pair μ f g + pair μ f h := by
  simp only [pair,Pi.add_apply,inner_add_right]
  exact integral_add (inner_int hf hg) (inner_int hf hh)

theorem add_pair (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    pair μ (f + g) h = pair μ f h + pair μ g h := by
  simp only [pair,Pi.add_apply,inner_add_left]
  exact integral_add (inner_int hf hh) (inner_int hg hh)

theorem pair_lin (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    pair μ (a • f - b • g) (a • f - b • g) =
      a^2 * pair μ f f + b^2 * pair μ g g - 2*a*b * pair μ f g := by
  have h : ∀ x, ⟪(a • f - b • g) x,(a • f - b • g) x⟫ =
      a^2 * ⟪f x,f x⟫ + b^2 * ⟪g x,g x⟫ - 2*a*b * ⟪f x,g x⟫ := by
    intro x
    simp only [Pi.sub_apply,Pi.smul_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (f x) (g x)]
    ring
  unfold pair
  simp_rw [h]
  have hh : Integrable (fun x => a^2*⟪f x,f x⟫+b^2*⟪g x,g x⟫) μ :=
    ((inner_int hf hf).const_mul _).add ((inner_int hg hg).const_mul _)
  rw [integral_sub hh
      ((inner_int hf hg).const_mul _),
    integral_add ((inner_int hf hf).const_mul _) ((inner_int hg hg).const_mul _)]
  simp only [integral_const_mul]

theorem pair_add_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    pair μ (f+g) (f+g) = pair μ f f + pair μ g g + 2 * pair μ f g := by
  rw [add_pair hf hg (hf.add hg),pair_add hf hf hg,pair_add hg hf hg,pair_comm _ g f]
  ring

theorem pair_cauchy (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    2*a*b * pair μ f g ≤ a^2 * pair μ f f + b^2 * pair μ g g := by
  apply sub_nonneg.mp
  rw [← pair_lin hf hg]
  exact pair_nonneg _ _

theorem map_mean {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {T : Ω → Z}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ht : MeasurePreserving T μ ν)
    (q : Z → V) (hq : AEStronglyMeasurable q ν) :
    (∫ x, q (T x) ∂μ) = ∫ z, q z ∂ν := by
  rw [← ht.map_eq] at hq ⊢
  exact (integral_map ht.measurable.aemeasurable hq).symm

theorem map_pair {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {T : Ω → Z}
    (ht : MeasurePreserving T μ ν) {f g : Z → E n} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    pair μ (f ∘ T) (g ∘ T) = pair ν f g :=
  map_mean ht _ (inner_int hf hg).aestronglyMeasurable
end Pair

variable [IsProbabilityMeasure (ga n)]

abbrev ga₂ (n : ℕ) := (ga n).prod (ga n)
abbrev vec (n : ℕ) := id (α := E n)

theorem fst_m (n : ℕ) [IsProbabilityMeasure (ga n)] :
    MeasurePreserving Prod.fst (ga₂ n) (ga n) := ⟨measurable_fst,by simp [ga₂]⟩

theorem snd_m (n : ℕ) [IsProbabilityMeasure (ga n)] :
    MeasurePreserving Prod.snd (ga₂ n) (ga n) := ⟨measurable_snd,by simp [ga₂]⟩

omit [IsProbabilityMeasure (ga n)] in
theorem law_mem (h : Law n) : MemLp (vec n) 2 (ga n) :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr h.integ

theorem lip_mem (h : Law n) {f : E n → E n} (hf : LipschitzWith 1 f) : MemLp f 2 (ga n) := by
  refine ((law_mem h).norm.add (memLp_const ‖f 0‖)).mono' hf.continuous.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  have hl := hf.dist_le_mul x 0
  simp only [NNReal.coe_one,one_mul,dist_zero_right,dist_eq_norm,sub_zero] at hl
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hl)

theorem law_zero (h : Law n) : (∫ x : E n, x ∂ga n) = 0 := by
  have hh := map_mean h.neg id (law_mem h).aestronglyMeasurable
  simp only [id_eq] at hh
  rw [integral_neg (fun z => z)] at hh
  have h2 : (2:ℝ) • (∫ x : E n, x ∂ga n) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

#print axioms pair_lin
#print axioms law_zero
end BU.AuxP
