import ACompactCharacters
import AExtendCircle
open Set Topology
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G:Type} [AddCommGroup G] [TopologicalSpace G]
def circleHom (c:Char G) : G →+ Additive Circle where
  toFun x := Additive.ofMul ⟨c.val x,mem_sphere_zero_iff_norm.mpr (c.prop.2 x)⟩
  map_add' x y := Subtype.ext (c.prop.1 x y)
  map_zero' := by
    apply Subtype.ext
    change c.val 0=1
    have e:=c.prop.1 0 0;rw [zero_add] at e
    have h : c.val 0 ≠ 0 := fun h => by simpa [h] using c.prop.2 0
    exact (mul_eq_left₀ h).mp (by simpa [mul_comm] using e.symm)
theorem circleHom_continuous (c:Char G) : Continuous (circleHom c) :=
  c.val.continuous.subtype_mk _
def fromCircle (d:G →+ Additive Circle) (hd:Continuous d) : Char G :=
  ⟨⟨fun x => (d x).toMul.val,continuous_subtype_val.comp hd⟩,
   (fun x y => congrArg (fun v:Additive Circle => v.toMul.val) (d.map_add x y)),
   (fun x => Circle.norm_coe _)⟩
theorem actual_char_extension [IsTopologicalAddGroup G] (H:AddSubgroup G)
    (hH:IsOpen (H:Set G)) (c:Char H) : ∃ d:Char G, ∀ x:H,d.val x=c.val x := by
  obtain ⟨d,hd,h⟩ := extend_open H hH (circleHom c) (circleHom_continuous c)
  exact ⟨fromCircle d hd,fun x => congrArg (fun v:Additive Circle => v.toMul.val) (h x)⟩
#print axioms actual_char_extension
end
end AIndependent.Fug.Analysis
