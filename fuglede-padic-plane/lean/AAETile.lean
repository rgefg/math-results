import ATile
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel
open MeasureTheory Set
namespace AIndependent.Fug
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
def AETile (μ : Measure V) (A : Set V) := ∃ T : Set V, ∀ᵐ x ∂μ, ∃! t : V, t∈T ∧ x-t∈A
/-- For any full-support measure, locally translation-invariant data cannot conceal a failed tiling on a null boundary. -/
theorem ae_iff_exact_of_invariant (μ : Measure V) [μ.IsOpenPosMeasure] (A U : Set V)
    (hU : IsOpen U) (h0 : (0:V)∈U) (stable : ∀ d∈U, ∀ x, (x+d∈A ↔ x∈A)) :
    AETile μ A ↔ Tile A := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T,?_⟩
    intro x
    by_contra hx
    let W := (fun y:V => y-x) ⁻¹' U
    have hOpen : IsOpen W := hU.preimage (continuous_id.sub continuous_const)
    have ne : W.Nonempty := ⟨x,by simpa [W] using h0⟩
    have subsetbad : W ⊆ {y:V | ¬ ∃! t:V,t∈T ∧ y-t∈A} := by
      intro y hy good
      have same (t:V) : y-t∈A ↔ x-t∈A := by
        have k:=stable (y-x) hy (x-t)
        simpa only [show x-t+(y-x)=y-t by abel] using k
      exact hx (by simpa only [same] using good)
    exact (hOpen.measure_ne_zero μ ne) (measure_mono_null subsetbad (ae_iff.mp h))
  · rintro ⟨T,h⟩
    exact ⟨T,Filter.Eventually.of_forall h⟩
#print axioms ae_iff_exact_of_invariant
end AIndependent.Fug
