import BRealMeasure
import AProbabilitySet
open Set MeasureTheory Topology TopologicalSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local instance : MeasurableSpace ℚ_[p]:=borel _
local instance : BorelSpace ℚ_[p]:=⟨rfl⟩
variable {H:Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
 [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
theorem line_and_arbitrary_measure (A:Set ℚ_[p]) (ak:IsCompact A) (ao:IsOpen A) (an:A.Nonempty)
 (ν:Measure H) [IsFiniteMeasure ν] (hn:ν≠0) :
 IsL2Spectral (ℚ_[p]×H) ((normalizedRestriction Measure.addHaar A).prod (normalizeFinite ν)) ↔
 IsL2Spectral ℚ_[p] (normalizedRestriction Measure.addHaar A) ∧ IsL2Spectral H (normalizeFinite ν) := by
 letI : IsProbabilityMeasure (normalizeFinite ν) := normalization_is_probability ν hn
 letI : IsProbabilityMeasure (normalizedRestriction Measure.addHaar A) := probability_of_open_compact A ak ao an
 constructor
 · obtain ⟨f,hf,m,a,na,eq⟩:=field_line_normal p A ak ao an
   rw [eq]
   exact BReverse.real_measure_line p m f hf (lineDigits p m) (lineDigits_open p m) (lineDigits_on p m) (coord_separates p 1) a na (normalizeFinite ν)
 · rintro ⟨h1,h2⟩;exact two_spectral_measures _ _ h1 h2
#print axioms line_and_arbitrary_measure
#check line_and_arbitrary_measure
end
end AIndependent.Fug.Analysis
