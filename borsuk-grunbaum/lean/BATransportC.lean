import BAGlueC
noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace
namespace BU
open AuxT
namespace AuxT
variable {n : ℕ} [IsProbabilityMeasure (ga n)] {R : E n → E n}

private theorem F_integrable (hr : Reflect R) (v : E n)
    (hi : Integrable (fun x : E n => ‖x‖^2) (ga n)) :
    Integrable (fun x => ‖F R v x‖^2) (ga n) := by
  have hc : Continuous (fun x => ‖F R v x‖^2) := (Fcont hr v).norm.pow 2
  refine (((hi.const_mul 8).add
    (integrable_const (2 * ‖v‖^2))).const_mul (r^2)).mono' hc.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  have hl := hr.lip.dist_le_mul x 0
  simp only [hr.zero,NNReal.coe_one,one_mul,dist_zero_right] at hl
  have h : ‖x - sC • R x + v‖ ≤ 2*‖x‖ + ‖v‖ := by
    apply (norm_add_le _ _).trans
    apply add_le_add_right
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ sC by norm_num [sC])]
    unfold sC
    linarith [norm_nonneg x]
  change ‖‖F R v x‖ ^ 2‖ ≤ r ^ 2 * (8 * ‖x‖^2 + 2 * ‖v‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _),F,norm_smul,Real.norm_of_nonneg rp.le,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (2*‖x‖-‖v‖)])

omit [IsProbabilityMeasure (ga n)] in
private theorem F_integral (v : E n) (B : Set (E n))
    (hcost : (∫ x in B, ‖x - sC • R x + v‖^2 ∂ga n) ≤
      MC * (∫ x in B, ‖x‖^2 ∂ga n)) :
    (∫ x in B, ‖F R v x‖^2 ∂ga n) ≤ (∫ x in B, ‖x‖^2 ∂ga n) := by
  simp only [F, norm_smul,Real.norm_of_nonneg rp.le,mul_pow,r2]
  rw [integral_const_mul,inv_mul_le_iff₀ mp]
  exact hcost

theorem after_transport
    (hi : Integrable (fun x : E n => ‖x‖^2) (ga n))
    (hn : MeasurePreserving (fun x : E n => -x) (ga n) (ga n))
    (hr : Reflect R) (v : E n) (B : Set (E n))
    (hm : MeasurableSet B) (hb : (1:ℝ)/2 ≤ (ga n).real B)
    (hs : ∀ x ∈ B, -x ∈ B)
    (hcost : (∫ x in B, ‖x - sC • R x + v‖^2 ∂ga n) ≤
      MC * (∫ x in B, ‖x‖^2 ∂ga n)) :
    1 ≤ bC^n * ((ga n).real (F R v '' B) + (ga n).real (G R v '' B)) := by
  have hf := F_integrable hr v hi
  have hg : Integrable (fun x => ‖G R v x‖^2) (ga n) :=
    (hn.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hw : Integrable (weight (F R v) (G R v)) (ga n) :=
    ((integrable_const 2).add hi).sub ((hf.add hg).div_const 2)
  have hN := hn.restrict_preimage hm
  have hp : (fun x : E n => -x) ⁻¹' B = B := by
    ext x
    exact ⟨fun hx => by simpa using hs (-x) hx,hs x⟩
  rw [hp] at hN
  have hG : (∫ x in B, ‖G R v x‖^2 ∂ga n) = (∫ x in B, ‖F R v x‖^2 ∂ga n) :=
    hN.integral_comp (continuous_neg.measurableEmbedding neg_injective) (fun x => ‖F R v x‖^2)
  apply le_trans _ (piecewise v hr hw B hm)
  have h1 : IntegrableOn (fun x => 2+‖x‖^2) B (ga n) := (integrable_const _).add hi.integrableOn
  have h2 : IntegrableOn (fun x => (‖F R v x‖^2 + ‖G R v x‖^2) / 2) B (ga n) :=
    ((hf.add hg).div_const 2).integrableOn
  unfold weight
  rw [integral_sub h1 h2,
    integral_add (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul,
    integral_div,integral_add hf.integrableOn hg.integrableOn,hG]
  linarith [F_integral v B hcost]
end AuxT

theorem transport {n : ℕ} [IsProbabilityMeasure (ga n)]
    (hi : Integrable (fun x : E n => ‖x‖^2) (ga n))
    (hn : MeasurePreserving (fun x : E n => -x) (ga n) (ga n))
    {R : E n → E n} (hr : Reflect R) (v : E n) (B A : Set (E n))
    (hm : MeasurableSet B) (ha : MeasurableSet A) (hb : (1:ℝ)/2 ≤ (ga n).real B)
    (hs : ∀ x ∈ B, -x ∈ B)
    (hgood : ∀ x ∈ B, ∀ r : ℝ, 0 < r → r • (x - sC • R x + v) ∈ A)
    (hcost : (∫ x in B, ‖x - sC • R x + v‖^2 ∂ga n) ≤
      MC * (∫ x in B, ‖x‖^2 ∂ga n)) :
    (1:ℝ) / (2 * bC^n) ≤ (ga n).real A := by
  clear ha
  have hf : F R v '' B ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact hgood x hx _ rp
  have hg : G R v '' B ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact hgood (-x) (hs x hx) _ rp
  have hb0 : 0 < bC^n := pow_pos bp _
  rw [div_le_iff₀ (by positivity)]
  exact (after_transport hi hn hr v B hm hb hs hcost).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (measureReal_mono hf) (measureReal_mono hg))
      hb0.le).trans_eq (by ring))

#print axioms transport
end BU
