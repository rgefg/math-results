import ACharToCircle
import Mathlib.MeasureTheory.Measure.Restrict
namespace AIndependent.Fug.Analysis
noncomputable section
open Set MeasureTheory
variable {G D : Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup D]
def times (c d:Char G) : Char G := ⟨c.val*d.val,(fun i j => by
 simp only [ContinuousMap.mul_apply,c.prop.1,d.prop.1];ring),fun i => by simp [norm_mul,c.prop.2,d.prop.2]⟩
def res (c:Char G) (H:AddSubgroup G) : Char H :=
 ⟨⟨fun x => c.val x,c.val.continuous.comp continuous_subtype_val⟩,fun x y => c.prop.1 x y,fun x => c.prop.2 x⟩
private theorem char_ne_zero (c:Char G) (x:G) : c.val x≠0 := by
  intro h; simpa [h] using c.prop.2 x
theorem constant_ratio (r:G →+ D) (c d:Char G) (same:res c r.ker=res d r.ker)
    {x y:G} (e:r x=r y) : c.val x / d.val x = c.val y / d.val y := by
  have hmem : x-y ∈ r.ker := by simpa [AddMonoidHom.mem_ker,map_sub,e]
  have ez : c.val (x-y)=d.val (x-y) :=
    congrArg (fun v:Char r.ker => v.val ⟨x-y,hmem⟩) same
  have id : x = (x-y)+y := (sub_add_cancel x y).symm
  conv_lhs => rw [id,c.prop.1,d.prop.1,ez]
  field_simp [char_ne_zero d (x-y),char_ne_zero d y] <;> ring
theorem ratio_factors (r:G →+ D) (onto:Function.Surjective r) (c d:Char G)
    (same:res c r.ker=res d r.ker) :
    ∃ q:D→ℂ, ∀ x:G, c.val x = d.val x * q (r x) := by
  classical
  choose t ht using onto
  use fun a => c.val (t a) / d.val (t a)
  intro x; dsimp only; rw [← constant_ratio r c d same (ht (r x)).symm]
  field_simp [char_ne_zero d x]
#print axioms ratio_factors
end
end AIndependent.Fug.Analysis
