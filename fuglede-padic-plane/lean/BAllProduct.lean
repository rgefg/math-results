import BProductCartesian
import ADimensionBoth
open Set MeasureTheory Topology UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
noncomputable section
namespace BReverse
variable (p:ℕ) [Fact p.Prime] (d e:ℕ)
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩ 
local notation "V" => (Fin d→ℚ_[p])
local notation "W" => (Fin e→ℚ_[p])
variable [MeasurableSpace (Fin d→ℚ_[p])] [BorelSpace (Fin d→ℚ_[p])]
variable [MeasurableSpace (Fin e→ℚ_[p])] [BorelSpace (Fin e→ℚ_[p])]
variable [MeasurableSpace ((Fin d→ℚ_[p])×(Fin e→ℚ_[p]))] [BorelSpace ((Fin d→ℚ_[p])×(Fin e→ℚ_[p]))]
theorem all_products_both_ge_two (hd:2≤d) (he:2≤e) :
 ∃ A:Set V,∃ C:Set W,AIndependent.Fug.Analysis.Nice A ∧ AIndependent.Fug.Analysis.Nice C ∧
 AETile Measure.addHaar A ∧ AETile Measure.addHaar C ∧
 ¬ IsL2Spectral V (normalizedRestriction Measure.addHaar A) ∧
 IsL2Spectral (V×W) (normalizedRestriction Measure.addHaar (A ×ˢ C)) := by
 classical
 let i:Fin d:=⟨0,by omega⟩;let j:Fin d:=⟨1,by omega⟩
 let k:Fin e:=⟨0,by omega⟩;let t:Fin e:=⟨1,by omega⟩
 have nij:i≠j:=by intro h;have E:=congrArg Fin.val h;change 0=1 at E;omega
 have nkt:k≠t:=by intro h;have E:=congrArg Fin.val h;change 0=1 at E;omega
 let f:=coordinatesIn p d;let g:=coordinatesIn p e
 let r:=highR p (DigitMod p 15) (4+15) (exp_eq p 15) i j
 let s:=highR p (DigitMod p 15) (4+15) (exp_eq p 15) k t
 have hf:=coord_embedding p d;have hg:=coord_embedding p e
 have op:=highR_open p (DigitMod p 15) (4+15) (exp_eq p 15) i j
 have oq:=highR_open p (DigitMod p 15) (4+15) (exp_eq p 15) k t
 have on:=highR_on p (DigitMod p 15) (4+15) (exp_eq p 15) i j nij
 have ot:=highR_on p (DigitMod p 15) (4+15) (exp_eq p 15) k t nkt
 obtain ⟨A,C,na,nc,ht,ns,_⟩:=universal_square_product_counterexample p
 let AAA:=f '' (r ⁻¹' (A:Set _));let CCC:=g '' (s ⁻¹' (C:Set _))
 refine ⟨AAA,CCC,general_regular f hf r op on _ (Finset.coe_nonempty.mpr na),
    general_regular g hg s oq ot _ (Finset.coe_nonempty.mpr nc),?_,?_,?_,?_⟩
 · exact (general_tile f hf r op on A).mpr ((digit_tile p _ A).mpr ⟨C,ht⟩)
 · apply (general_tile g hg s oq ot C).mpr 
   apply (digit_tile p _ C).mpr
   refine ⟨A,?_⟩
   change Function.Bijective (fun x:(↑C:Set (SquareG p (p^15)))×(↑A:Set (SquareG p (p^15))) => x.1.val+x.2.val)
   let sw:((↑C:Set (SquareG p (p^15)))×(↑A:Set (SquareG p (p^15)))) ≃ ((↑A:Set (SquareG p (p^15)))×(↑C:Set (SquareG p (p^15)))):=Equiv.prodComm _ _
   have z:=ht.comp sw.bijective
   simpa [Function.comp_def,sw,add_comm] using z
 · intro h
   obtain ⟨B,hB⟩:=general_necessary p (p^15) f hf r op on A na h
   exact ns B hB
 · exact cartesian_spectral p (p^15) f g hf hg r s op oq on ot (coord_separates p d) (coord_separates p e) A C na nc ht
#print axioms all_products_both_ge_two
#check all_products_both_ge_two
end BReverse
