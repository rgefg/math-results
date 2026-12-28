import AFieldLineDigits
open Set MeasureTheory Topology
namespace AIndependent.Fug.Analysis
noncomputable section
variable {V:Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [T2Space V] [MeasurableSpace V] [BorelSpace V]
theorem probability_of_open_compact (A:Set V) (K:IsCompact A) (O:IsOpen A) (N:A.Nonempty):
 IsProbabilityMeasure (normalizedRestriction Measure.addHaar A) := by
 let μ:Measure V:=Measure.addHaar
 have nz:μ A≠0:=O.measure_ne_zero μ N
 have ft:μ A≠⊤:=K.measure_lt_top.ne
 constructor
 rw [normalizedRestriction,Measure.restrict_apply_univ]
 change ↑(((μ A).toNNReal)⁻¹) * μ A=1
 rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz,ft⟩),ENNReal.coe_toNNReal ft]
 exact ENNReal.inv_mul_cancel nz ft
#print axioms probability_of_open_compact
end
end AIndependent.Fug.Analysis
