import BAMetrics
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f g : E n → E n} {t : ℝ}

def sine (t : ℝ) := √(1 - t^2)
def mix (t : ℝ) (z : E n × E n) := t • z.1 + sine t • z.2
def heat (t : ℝ) (f : E n → E n) (x : E n) := ∫ y, f (mix t (x,y)) ∂ga n
def rotate (t : ℝ) (z : E n × E n) := (mix t z,sine t • z.1 - t • z.2)

theorem sine_unit (ht : t^2 ≤ 1) : t^2 + (sine t)^2 = 1 := by
  rw [sine,Real.sq_sqrt (sub_nonneg.mpr ht)]
  ring

theorem rot_m (h : Law n) (ht : t^2 ≤ 1) : MeasurePreserving (rotate (n := n) t) (ga₂ n) (ga₂ n) :=
  h.rot _ _ (sine_unit ht)

theorem mix_rot (ht : t^2 ≤ 1) : mix (n := n) t ∘ rotate t = Prod.fst := by
  funext z
  simp only [Function.comp_apply,rotate,mix]
  calc
    _ = (t^2 + sine t^2) • z.1 := by module
    _ = _ := by rw [sine_unit ht,one_smul]

variable [IsProbabilityMeasure (ga n)]

theorem mix_m (h : Law n) (ht : t^2 ≤ 1) : MeasurePreserving (mix t) (ga₂ n) (ga n) :=
  (fst_m n).comp (rot_m h ht)

theorem mix_int (h : Law n) (hf : LipschitzWith 1 f) (t : ℝ) (x : E n) :
    Integrable (fun y => f (mix t (x,y))) (ga n) := by
  have h1 : Continuous (fun y => f (mix t (x,y))) := by
    unfold mix
    exact hf.continuous.comp (by fun_prop)
  have h2 : Integrable (fun y : E n => ‖sine t‖ * ‖y‖ + ‖f (t • x)‖) (ga n) :=
    (((law_mem h).integrable (by norm_num)).norm.const_mul _).add (integrable_const _)
  refine h2.mono' h1.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hl := hf.dist_le_mul (mix t (x,y)) (t • x)
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,mix,add_sub_cancel_left,norm_smul] at hl
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hl)

theorem heat_lip (h : Law n) (ht : t^2 ≤ 1) (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (heat t f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [NNReal.coe_one,one_mul,dist_eq_norm,heat,heat,← integral_sub (mix_int h hf t x) (mix_int h hf t z)]
  have h1 : ∀ᵐ y ∂ga n, ‖f (mix t (x,y)) - f (mix t (z,y))‖ ≤ dist x z := by
    apply Eventually.of_forall
    intro y
    have hl := hf.dist_le_mul (mix t (x,y)) (mix t (z,y))
    simp only [NNReal.coe_one,one_mul,dist_eq_norm,mix,add_sub_add_right_eq_sub,
      ← smul_sub,norm_smul,Real.norm_eq_abs] at hl
    rw [dist_eq_norm]
    have habs : |t| ≤ 1 := le_of_sq_le_sq (by simpa using ht) zero_le_one
    exact hl.trans (mul_le_of_le_one_left (norm_nonneg _) habs)
  simpa using norm_integral_le_of_norm_le_const h1

theorem heat_even (h : Law n) (t : ℝ) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x) (x : E n) :
    heat t f (-x) = heat t f x := by
  unfold heat
  rw [← map_mean h.neg _ (mix_int h hf t (-x)).aestronglyMeasurable]
  simp only [mix,smul_neg,← neg_add,he]

theorem heat_mean (h : Law n) (ht : t^2 ≤ 1) (hf : MemLp f 2 (ga n)) :
    (∫ x, heat t f x ∂ga n) = ∫ x, f x ∂ga n := by
  have hi : Integrable (f ∘ mix t) (ga₂ n) :=
    (hf.comp_measurePreserving (mix_m h ht)).integrable (by norm_num)
  exact (integral_prod _ hi).symm.trans (map_mean (mix_m h ht) f hf.aestronglyMeasurable)

theorem heat_pair (h : Law n) (ht : t^2 ≤ 1) (hf : MemLp f 2 (ga n))
    (hg : LipschitzWith 1 g) :
    pair (ga n) f (heat t g) = pair (ga₂ n) (f ∘ Prod.fst) (g ∘ mix t) := by
  have hi := inner_int (hf.comp_measurePreserving (fst_m n))
    ((lip_mem h hg).comp_measurePreserving (mix_m h ht))
  unfold pair
  rw [integral_prod _ hi]
  simp only [Function.comp_apply]
  congr 1
  funext x
  exact (integral_inner (mix_int h hg t x) (f x)).symm

theorem heat_symmetric (h : Law n) (ht : t^2 ≤ 1) (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) :
    pair (ga n) f (heat t g) = pair (ga n) (heat t f) g := by
  rw [heat_pair h ht (lip_mem h hf) hg,pair_comm (ga n),heat_pair h ht (lip_mem h hg) hf]
  rw [← map_pair (rot_m h ht) ((lip_mem h hf).comp_measurePreserving (fst_m n))
    ((lip_mem h hg).comp_measurePreserving (mix_m h ht))]
  rw [Function.comp_assoc,Function.comp_assoc,mix_rot ht,pair_comm]
  rfl
#print axioms heat_symmetric
end BU.AuxP
