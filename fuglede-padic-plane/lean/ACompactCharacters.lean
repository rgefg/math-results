import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.l2Space
open MeasureTheory Set Submodule Algebra
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
/-- Actual continuous, unit-modulus, additive characters; no finite digit surrogate. -/
def Char (G : Type*) [AddCommGroup G] [TopologicalSpace G] :=
 {f : C(G,ℂ) // (∀ x y, f (x+y) = f x * f y) ∧ ∀ x, ‖f x‖ = 1}
def maps : Char G → C(G,ℂ) := Subtype.val
private lemma one_mem : (1:C(G,ℂ)) ∈ range (maps (G:=G)) := by
  refine ⟨⟨1,?_⟩,rfl⟩; constructor <;> simp
private lemma mul_mem (x y : Char G) : x.val*y.val ∈ range (maps (G:=G)) := by
  refine ⟨⟨x.val*y.val,?_⟩,rfl⟩
  constructor
  · intro i j; simp only [ContinuousMap.mul_apply,x.prop.1,y.prop.1]; ring
  · intro i; simp [norm_mul,x.prop.2,y.prop.2]
private lemma star_mem (x : Char G) : star x.val ∈ range (maps (G:=G)) := by
  refine ⟨⟨star x.val,?_⟩,rfl⟩
  constructor
  · intro i j; simp [x.prop.1, mul_comm]
  · intro i; simp [x.prop.2]
def charAlg : StarSubalgebra ℂ C(G,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range maps)
  star_mem' := by
    show Algebra.adjoin ℂ (range (maps (G:=G))) ≤ star (Algebra.adjoin ℂ (range maps))
    apply adjoin_le
    rintro _ ⟨a,rfl⟩
    exact subset_adjoin (star_mem a)
theorem charAlg_submodule : (charAlg (G:=G)).toSubalgebra.toSubmodule = span ℂ (range maps) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) one_mem ?_ hx
  rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact mul_mem a b
theorem continuous_total (sep : ∀ x y:G, x≠y → ∃ c:Char G, c.val x ≠ c.val y) :
    (span ℂ (range (maps (G:=G)))).topologicalClosure = ⊤ := by
  have S : (charAlg (G:=G)).SeparatesPoints := by
    intro x y h; obtain ⟨a,ha⟩ := sep x y h
    exact ⟨_,⟨_,subset_adjoin ⟨a,rfl⟩,rfl⟩,ha⟩
  rw [← charAlg_submodule]
  exact congr_arg (fun A : StarSubalgebra ℂ C(G,ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ S)
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
variable (μ : Measure G) [IsFiniteMeasure μ] [μ.WeaklyRegular]
abbrev toL2 (c : Char G) : Lp ℂ 2 μ := ContinuousMap.toLp (E:=ℂ) 2 μ ℂ (maps c)
theorem l2_total (sep : ∀ x y:G, x≠y → ∃ c:Char G, c.val x ≠ c.val y) :
    (span ℂ (range (toL2 μ))).topologicalClosure = ⊤ := by
  convert (ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2:ℝ≥0∞)≠∞)).topologicalClosure_map_submodule (continuous_total sep)
  rw [map_span]; unfold toL2; rw [range_comp'];rfl
end
end AIndependent.Fug.Analysis
