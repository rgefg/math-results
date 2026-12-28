import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Basic
open Topology
namespace AIndependent.Fug.Analysis
noncomputable section
private theorem circle_divisible (n:ℤ) (hn:n≠0) (z:Additive Circle) :
    ∃ w:Additive Circle, n • w = z := by
  let t:= (Complex.arg z.toMul:ℝ)/(n:ℝ)
  refine ⟨Circle.expHom t,?_⟩
  rw [← Circle.expHom.map_zsmul]
  have eq : n • t = Complex.arg z.toMul := by
    rw [zsmul_eq_mul]; dsimp [t]; field_simp
  rw [eq]; exact Circle.exp_arg z.toMul
theorem circle_injective : Module.Injective ℤ (Additive Circle) := by
  apply Module.Baer.injective
  intro I f
  let a := Submodule.IsPrincipal.generator I
  let v : I := ⟨a,Submodule.IsPrincipal.generator_mem I⟩
  obtain ⟨w,hw⟩ : ∃ w:Additive Circle, a • w = f v := by
    by_cases h:a=0
    · refine ⟨0,?_⟩
      have e : v = 0 := Subtype.ext h
      rw [e,map_zero,smul_zero]
    · exact circle_divisible a h _
  refine ⟨LinearMap.toSpanSingleton ℤ _ w,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
  have e : (⟨x,hx⟩ : I) = k • v := Subtype.ext hk
  change x • w = f ⟨x,hx⟩
  rw [e,map_smul,hk,smul_assoc,hw]
/-- Every continuous circle character of an OPEN subgroup extends continuously;
    no Pontryagin duality or self-duality of Qp assumed. -/
theorem extend_open {G:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (H:AddSubgroup G) (hH:IsOpen (H:Set G)) (c:H →+ Additive Circle) (hc:Continuous c) :
    ∃ d:G →+ Additive Circle, Continuous d ∧ ∀ h:H, d h = c h := by
  obtain ⟨F,hF⟩ := circle_injective.out (H.subtype.toIntLinearMap) Subtype.val_injective (c.toIntLinearMap)
  let d:= F.toAddMonoidHom
  have hd (x:H) : d x=c x := hF x
  refine ⟨d,continuous_of_continuousAt_zero d ?_,hd⟩
  have e : (H:Set G).restrict d = c := funext hd
  apply ContinuousWithinAt.continuousAt _ (hH.mem_nhds H.zero_mem)
  apply (continuousWithinAt_iff_continuousAt_restrict d H.zero_mem).mpr
  rw [e]; exact hc.continuousAt
#print axioms extend_open
end
end AIndependent.Fug.Analysis
