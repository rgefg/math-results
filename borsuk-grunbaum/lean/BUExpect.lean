import BUSquare
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
set_option maxHeartbeats 1900000
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Field (μ : Measure Ω) (U : Ω → E n) : Prop where
  meas : Measurable U
  int : Integrable U μ
  sq : Integrable (fun x => ‖U x‖^2) μ
  ctr : ∀ v, (∫ x, ⟪v,U x⟫ ∂μ) = 0
  var : (∫ x, ‖U x‖^2 ∂μ) ≤ 1

lemma mi {f g : Ω → E n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ⟪f x,g x⟫) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hf.prodMk hg)

lemma ii {f g : Ω → E n} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, ‖f x‖ ≤ 1) (hi : Integrable g μ) :
    Integrable (fun x => ⟪f x,g x⟫) μ := by
  apply hi.norm.mono' (mi hf hg).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (h x))

lemma ii_const {g : Ω → E n} (v : E n) (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun x => ⟪v,g x⟫) μ := by
  apply (hi.norm.const_mul ‖v‖).mono' (mi measurable_const hg).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

lemma expect_zero {U : Ω → E n} (hU : Field μ U)
    {A : Ω → E n} (hm : Measurable A) (hi : Integrable A μ)
    [IsProbabilityMeasure μ] :
    Integrable (fun z : Ω × Ω => ⟪A z.1,U z.2⟫) (μ.prod μ) ∧
     (∫ z : Ω × Ω, ⟪A z.1,U z.2⟫ ∂μ.prod μ) = 0 := by
  have H : Integrable (fun z : Ω × Ω => ⟪A z.1,U z.2⟫) (μ.prod μ) := by
    apply (hi.norm.mul_prod hU.int.norm).mono'
      (mi (hm.comp measurable_fst) (hU.meas.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  refine ⟨H,?_⟩
  rw [integral_prod _ H]
  simp only [hU.ctr,integral_zero]

lemma fi {f : Ω → ℝ} (hf : Integrable f μ) [IsProbabilityMeasure μ] :
    Integrable (fun z : Ω × Ω => f z.1) (μ.prod μ) := by
  simpa using hf.mul_prod (integrable_const (μ:=μ) (1:ℝ))

lemma fe {f : Ω → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ z : Ω × Ω, f z.1 ∂μ.prod μ) = ∫ z, f z ∂μ := by
  rw [integral_fun_fst f]
  simp

lemma second {U : Ω → E n} (hU : Field μ U) [IsProbabilityMeasure μ] {l : ℝ} (hl : 0 ≤ l)
    (A : Ω → E n) (B : Ω × Ω → E n) (ma : Measurable A) (mb : Measurable B)
    (ha : ∀ z, ‖A z‖ ≤ 1) (hb : ∀ z, ‖B z‖ ≤ 1)
    (he : ∀ z, ⟪B z,A z.1⟫ ≤ -l + κ)
    (hp : ∀ z, -l-κ ≤ ⟪B z,B z.swap⟫)
    (h₁ : line l ≤ ∫ z, ⟪A z,U z⟫ ∂μ)
    (h₂ : ∀ x, line l ≤ ∫ y, ⟪B (x,y),U y⟫ ∂μ) : False := by
  have ia : Integrable A μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' ma.aestronglyMeasurable (Filter.Eventually.of_forall ha)
  have iu : Integrable (fun z : Ω × Ω => U z.2) (μ.prod μ) := by
    apply ((integrable_const (μ:=μ) (1:ℝ)).mul_prod hU.int.norm).mono'
      (hU.meas.comp measurable_snd).aestronglyMeasurable
    filter_upwards with z
    simp
  have i₁ : Integrable (fun z : Ω × Ω => ⟪B z,U z.2⟫) (μ.prod μ) := ii mb (hU.meas.comp measurable_snd) hb iu
  have i₂ := fi (ii ma hU.meas ha hU.int)
  have i₃ := fi hU.sq
  obtain ⟨i₄,e₄⟩ := expect_zero hU hU.meas hU.int
  obtain ⟨i₅,e₅⟩ := expect_zero hU ma ia
  let F (z : Ω × Ω) := c₁*⟪B z,U z.2⟫ + c₂*⟪A z.1,U z.1⟫ -
    c₃*‖U z.1‖^2 - (c₅/2)*⟪U z.1,U z.2⟫+c₆*⟪A z.1,U z.2⟫
  have iF : Integrable F (μ.prod μ) :=
    ((((i₁.const_mul _).add (i₂.const_mul _)).sub (i₃.const_mul _)).sub
      (i₄.const_mul _)).add (i₅.const_mul _)
  have hf : ∀ z, F z + F z.swap ≤ c₄ l := by
    intro z
    have hv := two_dir _ _ _ _ (U z.1) (U z.2) (hb z) (hb z.swap) (ha z.1) (ha z.2)
      (he z) (he z.swap) (hp z)
    unfold F
    simp only [Prod.fst_swap,Prod.snd_swap,real_inner_comm (U z.1) (U z.2)]
    linear_combination hv
  have up : 2 * (∫ z, F z ∂μ.prod μ) ≤ c₄ l := by
    have j := integral_mono (iF.add iF.swap) (integrable_const (c₄ l)) hf
    change (∫ z, F z + F z.swap ∂μ.prod μ) ≤ (∫ _ : Ω × Ω, c₄ l ∂μ.prod μ) at j
    have isw : Integrable (fun z : Ω × Ω => F z.swap) (μ.prod μ) := iF.swap
    rw [integral_add iF isw,
      integral_prod_swap F,integral_const] at j
    simpa [two_mul] using j
  have low : line l ≤ ∫ z : Ω × Ω, ⟪B z,U z.2⟫ ∂μ.prod μ := by
    rw [integral_prod _ i₁]
    have k := integral_mono (integrable_const (μ:=μ) (line l)) i₁.integral_prod_left h₂
    simpa using k
  have hgap := score_gap hl
  obtain ⟨h1,h2,h3⟩ := co_pos
  have eA : (∫ z : Ω × Ω, ⟪A z.1,U z.1⟫ ∂μ.prod μ) = ∫ z, ⟪A z,U z⟫ ∂μ :=
    fe (f:=fun z => ⟪A z,U z⟫) μ
  have eU : (∫ z : Ω × Ω, ‖U z.1‖^2 ∂μ.prod μ) = ∫ z, ‖U z‖^2 ∂μ :=
    fe (f:=fun z => ‖U z‖^2) μ
  unfold F at up
  erw [integral_add ((((i₁.const_mul _).add (i₂.const_mul _)).sub
       (i₃.const_mul _)).sub (i₄.const_mul _)) (i₅.const_mul _),
    integral_sub (((i₁.const_mul _).add (i₂.const_mul _)).sub (i₃.const_mul _)) (i₄.const_mul _),
    integral_sub ((i₁.const_mul _).add (i₂.const_mul _)) (i₃.const_mul _),
    integral_add (i₁.const_mul _) (i₂.const_mul _)] at up
  simp only [integral_const_mul,eA,eU,e₄,e₅,mul_zero,add_zero,sub_zero] at up
  linarith only [up,hgap,mul_le_mul_of_nonneg_left low h1.le,
    mul_le_mul_of_nonneg_left h₁ h2.le,mul_le_mul_of_nonneg_left hU.var h3.le]
#print axioms second
end BU
