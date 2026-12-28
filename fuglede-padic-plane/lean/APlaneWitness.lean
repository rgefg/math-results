import APlanePositive
import AFugWitness
open Set MeasureTheory UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "P" => ℚ_[p]
variable [MeasurableSpace (ℚ_[p]×ℚ_[p])] [BorelSpace (ℚ_[p]×ℚ_[p])]
theorem all_primes_spectral_nontile :
 ∃ A:Finset (SquareG p (p^34)), A.Nonempty ∧
 IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar (digitSet p (4+34) (DigitMod p 34) (exp_eq p 34) A)) ∧
 ¬ AETile (Measure.addHaar : Measure (P×P)) (digitSet p (4+34) (DigitMod p 34) (exp_eq p 34) A) := by
 obtain ⟨⟨A,B,ha,hb,hn⟩,_⟩ := verified_haar_witnesses p
 exact ⟨A,ha,ambient_positive p (p^34) (4+34) (exp_eq p 34) A B ha hb,hn⟩
#print axioms all_primes_spectral_nontile
#check all_primes_spectral_nontile
end
end AIndependent.Fug.Analysis
