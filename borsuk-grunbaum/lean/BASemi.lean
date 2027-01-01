import BAKernel
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f g : E n → E n} {t : ℝ}

private theorem tilt (ht : t^2 ≤ 1) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ sine (t^2)*a=t*sine t ∧ sine (t^2)*b=sine t := by
  let c := √(1+t^2)
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hd : sine (t^2) = sine t * c := by
    unfold sine c
    rw [← Real.sqrt_mul (sub_nonneg.mpr ht)]
    congr 1
    ring
  refine ⟨t/c,1/c,?_,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,he]
    field_simp
    <;> ring
  · rw [hd]; field_simp; ring
  · rw [hd]; field_simp

variable [IsProbabilityMeasure (ga n)]
theorem heat_sq (h : Law n) (ht : t^2 ≤ 1) (hf : LipschitzWith 1 f) :
    heat t (heat t f) = heat (t^2) f := by
  funext x
  obtain ⟨a,b,h1,h2,h3⟩ := tilt ht
  let A : E n × E n → E n := fun z => a • z.1 + b • z.2
  have ha : MeasurePreserving A (ga₂ n) (ga n) := (fst_m n).comp (h.rot a b h1)
  let q := fun y => f (mix (t^2) (x,y))
  have he : ∀ z : E n × E n, q (A z) = f (mix t (mix t (x,z.1),z.2)) := by
    intro z
    unfold q A
    apply congrArg f
    simp only [mix,smul_add,smul_smul,h2,h3]
    rw [sq]
    abel
  have hq : Integrable q (ga n) := mix_int h hf _ _
  have hi := (ha.integrable_comp hq.aestronglyMeasurable).mpr hq
  have hj : (∫ y, q y ∂ga n) = ∫ z, (q ∘ A) z ∂ga₂ n :=
    (map_mean ha q hq.aestronglyMeasurable).symm
  rw [integral_prod _ hi] at hj
  simp only [Function.comp_apply,he] at hj
  exact hj.symm

theorem heat_norm (h : Law n) (ht : t^2 ≤ 1) (hf : LipschitzWith 1 f) :
    pair (ga n) (heat t f) (heat t f) = pair (ga n) f (heat (t^2) f) := by
  rw [← heat_symmetric h ht hf (heat_lip h ht hf),heat_sq h ht hf]

#print axioms heat_norm
end BU.AuxP
