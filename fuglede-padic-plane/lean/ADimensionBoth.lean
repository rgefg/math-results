import AHighCoordinates
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime] (d:ℕ)
local instance : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "V" => (Fin d → ℚ_[p])
variable [MeasurableSpace (Fin d→ℚ_[p])] [BorelSpace (Fin d→ℚ_[p])]
theorem all_dimensions_both (hd:2≤d) :
 (∃ T:Set V, Nice T ∧ IsL2Spectral V (normalizedRestriction Measure.addHaar T) ∧ ¬AETile Measure.addHaar T) ∧
 (∃ T:Set V, Nice T ∧ AETile Measure.addHaar T ∧ ¬IsL2Spectral V (normalizedRestriction Measure.addHaar T)) := by
 classical
 let i:Fin d:=⟨0,by omega⟩;let j:Fin d:=⟨1,by omega⟩
 have ne:i≠j:=by intro h;have h':i.val=j.val:=congrArg Fin.val h;change 0=1 at h';omega
 let e:=coordinatesIn p d
 have he:=coord_embedding p d
 obtain ⟨⟨A,B,ha,sp,nt⟩,⟨C,E,hc,tc,ns⟩⟩:=universal_square_both p
 constructor
 · let r:=highR p (DigitMod p 34) (4+34) (exp_eq p 34) i j
   have op:=highR_open p (DigitMod p 34) (4+34) (exp_eq p 34) i j
   have on:=highR_on p (DigitMod p 34) (4+34) (exp_eq p 34) i j ne
   let T:=e '' (r ⁻¹' (↑A:Set _))
   have hA : (↑A:Set (SquareG p (p^34))).Nonempty := Finset.coe_nonempty.mpr ha
   refine ⟨T,general_regular e he r op on _ hA,general_positive p (p^34) e he r op on (coord_separates p d) A B ha sp,?_⟩
   intro h
   obtain ⟨W,hw⟩:=(digit_tile p (p^34) A).mp ((general_tile e he r op on A).mp h)
   exact nt W hw
 · let r:=highR p (DigitMod p 15) (4+15) (exp_eq p 15) i j
   have op:=highR_open p (DigitMod p 15) (4+15) (exp_eq p 15) i j
   have on:=highR_on p (DigitMod p 15) (4+15) (exp_eq p 15) i j ne
   let T:=e '' (r ⁻¹' (↑C:Set _))
   have hC : (↑C:Set (SquareG p (p^15))).Nonempty := Finset.coe_nonempty.mpr hc
   refine ⟨T,general_regular e he r op on _ hC,(general_tile e he r op on C).mpr ((digit_tile p _ C).mpr ⟨E,tc⟩),?_⟩
   intro h
   obtain ⟨B,hb⟩:=general_necessary p (p^15) e he r op on C hc h
   exact ns B hb
#print axioms all_dimensions_both
#check all_dimensions_both
end
end AIndependent.Fug.Analysis
