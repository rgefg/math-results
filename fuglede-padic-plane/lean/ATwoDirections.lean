import BPlaneNegative
import APlaneRegular
open Set MeasureTheory UniversalFuglede
namespace AIndependent.Fug.Analysis
variable (p:ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
variable [MeasurableSpace (ℚ_[p]×ℚ_[p])] [BorelSpace (ℚ_[p]×ℚ_[p])]
def Nice {V:Type} [AddCommGroup V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V] (T:Set V) := T.Nonempty ∧ IsCompact T ∧ IsOpen T ∧ 0<(Measure.addHaar:Measure V) T ∧ (Measure.addHaar:Measure V) T<⊤
theorem plane_both :
 (∃ T:Set (P×P), Nice T ∧ IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar T) ∧ ¬AETile Measure.addHaar T) ∧
 (∃ T:Set (P×P), Nice T ∧ AETile Measure.addHaar T ∧ ¬IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar T)) := by
 obtain ⟨T,n,c,o,h1,h2,s,t⟩:=forward_standard p
 refine ⟨⟨T,⟨n,c,o,h1,h2⟩,s,t⟩,?_⟩
 obtain ⟨_,⟨A,na,ht,hn⟩⟩:=verified_haar_witnesses p
 refine ⟨_,digit_regular p (4+15) (DigitMod p 15) (exp_eq p 15) A na,ht,?_⟩
 intro h
 obtain ⟨B,hB⟩:=BReverse.ambient_necessary p _ _ (exp_eq p 15) A na h
 exact hn B hB
#print axioms plane_both
#check plane_both
end AIndependent.Fug.Analysis
