import BASemi
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f g : E n → E n} {s t : ℝ}

/-- Degenerate rotations are allowed. -/
theorem norm_pair (a b : ℝ) {r : ℝ} (h : a^2 + b^2 = r^2) :
    ∃ c d : ℝ, c^2+d^2=1 ∧ r*c=a ∧ r*d=b := by
  by_cases hz : r = 0
  · subst r
    exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
  refine ⟨a/r,b/r,?_,mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hz⟩
  rw [div_pow,div_pow,← add_div,h,div_self (pow_ne_zero _ hz)]

theorem sq_mul_le {x y : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) : (x*y)^2 ≤ 1 := by
  rw [mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) hy).trans hx

variable [IsProbabilityMeasure (ga n)]

theorem flow (h : Law n) (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) (hf : LipschitzWith 1 f) :
    heat s (heat t f) = heat (s*t) f := by
  funext x
  have ho : (t*sine s)^2 + (sine t)^2 = sine (s*t)^2 := by
    linear_combination t^2 * (sine_unit hs) + (sine_unit ht) - (sine_unit (sq_mul_le hs ht))
  obtain ⟨a,b,h1,h2,h3⟩ := norm_pair _ _ ho
  let A : E n × E n → E n := fun z => a • z.1 + b • z.2
  have ha : MeasurePreserving A (ga₂ n) (ga n) := (fst_m n).comp (h.rot a b h1)
  let q := fun y => f (mix (s*t) (x,y))
  have he : ∀ z : E n × E n, q (A z) = f (mix t (mix s (x,z.1),z.2)) := by
    intro z
    unfold q A
    apply congrArg f
    simp only [mix,smul_add,smul_smul,h2,h3]
    rw [mul_comm s t,add_assoc]
  have hq : Integrable q (ga n) := mix_int h hf _ _
  have hi := (ha.integrable_comp hq.aestronglyMeasurable).mpr hq
  have hj : (∫ y, q y ∂ga n) = ∫ z, (q ∘ A) z ∂ga₂ n :=
    (map_mean ha q hq.aestronglyMeasurable).symm
  rw [integral_prod _ hi] at hj
  simp only [Function.comp_apply,he] at hj
  exact hj.symm

def lin₂ (a b : ℝ) (z : E n × E n) := a • z.1 + b • z.2
theorem lin₂_m (h : Law n) {a b : ℝ} (hab : a^2+b^2=1) :
    MeasurePreserving (lin₂ a b) (ga₂ n) (ga n) := (fst_m n).comp (h.rot a b hab)

theorem lin₂_heat (h : Law n) {a b : ℝ} (hab : a^2+b^2=1) (hf : LipschitzWith 1 f)
    (x : E n) : (∫ y, f (lin₂ a b (x,y)) ∂ga n) = heat a f x := by
  have ht : a^2 ≤ 1 := by nlinarith
  have he : b^2 = sine a^2 := by linarith [sine_unit ht]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|hb
  · rfl
  · unfold heat
    rw [← map_mean h.neg _ (mix_int h hf a x).aestronglyMeasurable]
    simp [lin₂,mix,hb]

theorem lin₂_cov (h : Law n) {a b c d : ℝ} (hab : a^2+b^2=1) (hcd : c^2+d^2=1)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    pair (ga₂ n) (f ∘ lin₂ a b) (g ∘ lin₂ c d) = pair (ga n) f (heat (a*c+b*d) g) := by
  let A := fun z : E n × E n => (a • z.1 + b • z.2, b • z.1 - a • z.2)
  have ha : MeasurePreserving A (ga₂ n) (ga₂ n) := h.rot a b hab
  have he : lin₂ a b ∘ A = (Prod.fst : E n × E n → E n) := by
    funext z
    simp only [lin₂,A,Function.comp_apply]
    calc
      _ = (a^2+b^2) • z.1 := by module
      _ = _ := by rw [hab,one_smul]
  have he' : lin₂ c d ∘ A = (lin₂ (n := n) (a*c+b*d) (b*c-a*d)) := by
    funext z
    simp only [lin₂,A,Function.comp_apply]
    module
  have hu : (a*c+b*d)^2+(b*c-a*d)^2=1 := by
    linear_combination (c^2+d^2)*hab + hcd
  rw [← map_pair ha ((lip_mem h hf).comp_measurePreserving (lin₂_m h hab))
    ((lip_mem h hg).comp_measurePreserving (lin₂_m h hcd)),Function.comp_assoc,
    Function.comp_assoc,he,he']
  have hi := inner_int ((lip_mem h hf).comp_measurePreserving (fst_m n))
    ((lip_mem h hg).comp_measurePreserving (lin₂_m h hu))
  unfold pair
  rw [integral_prod _ hi]
  simp only [Function.comp_apply]
  congr 1
  funext x
  have hn : Integrable (fun y => g (lin₂ (a*c+b*d) (b*c-a*d) (x,y))) (ga n) := by
    have hc : Continuous (fun y => g (lin₂ (a*c+b*d) (b*c-a*d) (x,y))) :=
      hg.continuous.comp (by unfold lin₂; fun_prop)
    refine ((((law_mem h).integrable (by norm_num)).norm.const_mul ‖b*c-a*d‖).add
      (integrable_const ‖g ((a*c+b*d) • x)‖)).mono' hc.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro y
    have hl := hg.dist_le_mul (lin₂ (a*c+b*d) (b*c-a*d) (x,y)) ((a*c+b*d) • x)
    simp only [NNReal.coe_one,one_mul,dist_eq_norm,lin₂,add_sub_cancel_left,norm_smul] at hl
    exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hl)
  rw [integral_inner hn,lin₂_heat h hu hg]
#print axioms flow
#print axioms lin₂_cov
end BU.AuxP
