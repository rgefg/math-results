import BAFlow
import BBWDef
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f : E n → E n} {a b c d : ℝ}

/-- Conditional Gaussian lift to a pair of independent Gaussians. -/
def lift₂ (f : E n → E n) (a b : ℝ) (z : E n × E n) :=
  ∫ y, f (a • z.1 + b • z.2 + √(1 - (a^2+b^2)) • y) ∂ga n

theorem lift₂_heat (f : E n → E n) (hab : a^2+b^2 ≤ 1) :
    ∃ r x y : ℝ, r^2 ≤ 1 ∧ x^2+y^2=1 ∧ r*x=a ∧ r*y=b ∧
      lift₂ f a b = heat r f ∘ lin₂ x y := by
  have hr : (√(a^2+b^2))^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  obtain ⟨x,y,hx,ha,hb⟩ := norm_pair _ _ hr.symm
  exact ⟨_,_,_,hr.le.trans hab,hx,ha,hb,by
    funext z
    simp only [lift₂,heat,Function.comp_apply,mix,lin₂,smul_add,smul_smul,ha,hb,sine,hr]⟩

theorem coeff_sq {x y u v : ℝ} (hx : x^2+y^2=1) (hu : u^2+v^2=1) :
    (x*u+y*v)^2 ≤ 1 := by
  have hh : (x*u+y*v)^2+(y*u-x*v)^2=1 := by
    linear_combination (u^2+v^2)*hx + hu
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh.le

variable [IsProbabilityMeasure (ga n)]

theorem lift₂_mem (h : Law n) (hf : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1) :
    MemLp (lift₂ f a b) 2 (ga₂ n) := by
  obtain ⟨r,x,y,hr,hx,_,_,he⟩ := lift₂_heat f hab
  rw [he]
  exact (lip_mem h (heat_lip h hr hf)).comp_measurePreserving (lin₂_m h hx)

theorem lift₂_cont (h : Law n) (hf : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1) :
    Continuous (lift₂ f a b) := by
  obtain ⟨r,x,y,hr,_,_,_,he⟩ := lift₂_heat f hab
  rw [he]
  exact (heat_lip h hr hf).continuous.comp (by unfold lin₂; fun_prop)

theorem lift₂_mean (h : Law n) (hf : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1) :
    (∫ z, lift₂ f a b z ∂ga₂ n) = ∫ x, f x ∂ga n := by
  obtain ⟨r,x,y,hr,hx,_,_,he⟩ := lift₂_heat f hab
  rw [he]
  exact (map_mean (lin₂_m h hx) (heat r f)
    (heat_lip h hr hf).continuous.aestronglyMeasurable).trans (heat_mean h hr (lip_mem h hf))

theorem lift₂_even (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (hab : a^2+b^2 ≤ 1) (z : E n × E n) : lift₂ f a b (-z) = lift₂ f a b z := by
  obtain ⟨r,x,y,_,_,_,_,hh⟩ := lift₂_heat f hab
  rw [hh]
  simp only [Function.comp_apply,lin₂,Prod.fst_neg,Prod.snd_neg,smul_neg,← neg_add,heat_even h r hf he]

theorem lift₂_marginal (h : Law n) (hf : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1)
    (v : E n) : (∫ u, lift₂ f a b (u,v) ∂ga n) = heat b f v := by
  obtain ⟨r,x,y,hr,hx,_,hb,he⟩ := lift₂_heat f hab
  rw [he]
  have hh : y^2+x^2=1 := by linarith
  have hs := lin₂_heat h hh (heat_lip h hr hf) v
  rw [flow h (by nlinarith) hr hf,mul_comm,hb] at hs
  simpa only [Function.comp_apply,lin₂,add_comm] using hs

theorem lift₂_pair (h : Law n) (hf : LipschitzWith 1 f)
    (hab : a^2+b^2 ≤ 1) (hcd : c^2+d^2 ≤ 1) :
    pair (ga₂ n) (lift₂ f a b) (lift₂ f c d) = covary f (a*c+b*d) := by
  obtain ⟨r,x,y,hr,hx,ha,hb,he⟩ := lift₂_heat f hab
  obtain ⟨s,u,v,hs,hu,hc,hd,hq⟩ := lift₂_heat f hcd
  have ht := coeff_sq hx hu
  rw [he,hq,lin₂_cov h hx hu (heat_lip h hr hf) (heat_lip h hs hf),
    flow h ht hs hf,← heat_symmetric h hr hf (heat_lip h (sq_mul_le ht hs) hf),
    flow h hr (sq_mul_le ht hs) hf]
  have hi : r*((x*u+y*v)*s)=a*c+b*d := by rw [←ha,←hb,←hc,←hd]; ring
  rw [hi]
  rfl

theorem lift₂_boundary (f : E n → E n) (hab : a^2+b^2=1) :
    lift₂ f a b = f ∘ lin₂ a b := by
  ext z
  simp [lift₂,hab,lin₂]

omit [IsProbabilityMeasure (ga n)] in
theorem lift₂_fst (f : E n → E n) (a : ℝ) :
    lift₂ f a 0 = heat a f ∘ Prod.fst := by
  funext z
  simp [lift₂,heat,mix,sine]

#print axioms lift₂_pair
#print axioms lift₂_marginal
end BU.AuxP
