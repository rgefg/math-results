import BPlaneNegative
import APlaneRegular
open Set MeasureTheory UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
noncomputable section
namespace BReverse
variable (p:ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
variable [MeasurableSpace (ℚ_[p]×ℚ_[p])] [BorelSpace (ℚ_[p]×ℚ_[p])]
abbrev Nice (T:Set (P×P)) := T.Nonempty ∧ IsCompact T ∧ IsOpen T ∧ 0<(Measure.addHaar : Measure (P×P)) T ∧ (Measure.addHaar:Measure (P×P)) T<⊤
abbrev Spectral (T:Set (P×P)) := IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar T)
theorem all_prime_plane_bidirectional :
  (∃ S:Set (P×P), Nice p S ∧ Spectral p S ∧ ¬ AETile Measure.addHaar S) ∧
  (∃ T:Set (P×P), Nice p T ∧ AETile Measure.addHaar T ∧ ¬ Spectral p T) := by
  obtain ⟨S,h1,h2,h3,h4,h5,hs,hn⟩:=forward_standard p
  refine ⟨⟨S,⟨h1,h2,h3,h4,h5⟩,hs,hn⟩,?_⟩
  obtain ⟨_,⟨A,na,ht,hne⟩⟩:=verified_haar_witnesses p
  obtain ⟨t1,t2,t3,t4,t5⟩:=digit_regular p (4+15) (DigitMod p 15) (exp_eq p 15) A na
  refine ⟨_,⟨t1,t2,t3,t4,t5⟩,ht,?_⟩
  intro h
  obtain ⟨e,he⟩:=ambient_necessary p _ _ (exp_eq p 15) A na h
  exact hne e he
#print axioms all_prime_plane_bidirectional
#check all_prime_plane_bidirectional
end BReverse
