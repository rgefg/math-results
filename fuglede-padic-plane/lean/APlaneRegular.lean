import APlaneWitness
open Set MeasureTheory UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "I" => ℤ_[p]
variable [MeasurableSpace (ℚ_[p]×ℚ_[p])] [BorelSpace (ℚ_[p]×ℚ_[p])]
theorem digit_regular (n q:ℕ) (e:q=p^n) (A:Finset (ZMod q×ZMod q)) (ha:A.Nonempty) :
 let T:=digitSet p n q e A
 T.Nonempty ∧ IsCompact T ∧ IsOpen T ∧ 0<(Measure.addHaar:Measure (P×P)) T ∧ (Measure.addHaar:Measure (P×P)) T<⊤ := by
 classical
 let S:=((aligned p q n e) ⁻¹' (A:Set _))
 let f := embedPair p
 have ET : f '' S=digitSet p n q e A := aligned_image p _ _ e _
 have O:IsOpen S := aligned_open p _ _ _ _
 have C:IsClosed S := by
   apply isOpen_compl_iff.mp
   change IsOpen (((aligned p q n e) ⁻¹' (↑A:Set (ZMod q×ZMod q)))ᶜ)
   rw [← Set.preimage_compl]
   exact aligned_open p q n e ((↑A:Set (ZMod q×ZMod q))ᶜ)
 have fO:=pair_open_embedding p
 obtain ⟨a,ha⟩:=ha;obtain ⟨x,hx⟩:=aligned_onto p q n e a
 have NE : S.Nonempty := ⟨x,by change aligned p q n e x∈A;rw [hx];exact ha⟩
 have NE':(f '' S).Nonempty:=NE.image _
 have CO:IsCompact (f '' S):=C.isCompact.image fO.continuous
 have OP:IsOpen (f '' S):=fO.isOpenMap _ O
 dsimp only
 rw [←ET]
 exact ⟨NE',CO,OP,lt_of_le_of_ne (zero_le _) (OP.measure_ne_zero Measure.addHaar NE').symm,CO.measure_lt_top⟩
theorem forward_standard :
 ∃ T:Set (P×P), T.Nonempty ∧ IsCompact T ∧ IsOpen T ∧ 0<(Measure.addHaar:Measure (P×P)) T ∧
 (Measure.addHaar:Measure (P×P)) T<⊤ ∧ IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar T) ∧ ¬AETile Measure.addHaar T := by
 obtain ⟨A,hn,hs,ht⟩:=all_primes_spectral_nontile p
 obtain ⟨h1,h2,h3,h4,h5⟩:=digit_regular p (4+34) (DigitMod p 34) (exp_eq p 34) A hn
 exact ⟨_,h1,h2,h3,h4,h5,hs,ht⟩
#print axioms forward_standard
#check forward_standard
end
end AIndependent.Fug.Analysis
