import BSectorMass
open Set MeasureTheory UniversalFuglede AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G D:Type} [AddCommGroup G] [AddCommGroup D] [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
theorem firstInner (r:G→+D) (hr:Measurable r) (onto:Function.Surjective r) (A:Finset D) (μ:Measure G)
 [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
 (c d:Char G) (hc:zeroSec r c) (hd:zeroSec r d) :
 ⟪toL2 (restricted r A μ) c,toL2 _ d⟫_ℂ=(μ.real (r ⁻¹' {0}):ℂ)*(∑ a∈A,down r onto d hd a*conj (down r onto c hc a)) := by
  let ψ (a:D):=down r onto d hd a * conj (down r onto c hc a)
  have U (a:D):‖ψ a‖=1 := by
    obtain ⟨x,rfl⟩:=onto a
    simp [ψ,downVal,norm_mul,d.prop.2,c.prop.2]
  have ig : Integrable ψ (Measure.map r μ) := by
    exact (integrable_const (μ:=Measure.map r μ) (1:ℝ)).mono' (measurable_of_countable ψ).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun a=>(U a).le))
  change ⟪ContinuousMap.toLp 2 (restricted r A μ) ℂ (maps c),ContinuousMap.toLp 2 (restricted r A μ) ℂ (maps d)⟫_ℂ=_
  rw [ContinuousMap.inner_toLp]
  have lift (x:G) : (maps d) x * conj ((maps c) x) = ψ (r x) := by simp [ψ,downVal,maps]
  simp_rw [lift]
  change (∫ x in r ⁻¹' (↑A:Set D),ψ (r x) ∂μ)=_
  rw [finite_cell_integral μ hr onto A ψ ig,Complex.real_smul]
#print axioms firstInner
end BReverse
