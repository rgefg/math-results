import ADimensionBoth
open Set MeasureTheory Topology TopologicalSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable {V:Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [SeparableSpace V] [MeasurableSpace V]
def CountableAETile (μ:Measure V) (A:Set V) := ∃ T:Set V,T.Countable ∧ ∀ᵐ x ∂μ,∃! t:V,t∈T ∧ x-t∈A
theorem honest_translates (μ:Measure V) [μ.IsOpenPosMeasure] (A:Set V) (oa:IsOpen A) (ne:A.Nonempty) :
 AETile μ A ↔ CountableAETile μ A := by
 constructor
 · rintro ⟨T,h⟩
   let U:V→Set V:=fun t=> (fun x:V=>x-t) ⁻¹' A
   have O:∀t,IsOpen (U t):=fun t=>oa.preimage (continuous_id.sub continuous_const)
   have N:∀t,(U t).Nonempty:=by
     intro t;obtain ⟨a,ha⟩:=ne;refine ⟨a+t,?_⟩;change a+t-t∈A;simpa using ha
   have dis:T.PairwiseDisjoint U:=by
     intro t ht u hu hne
     apply Set.disjoint_left.mpr;intro x hx hy
     have hm: μ (U t ∩ U u)=0 := by
       apply measure_mono_null _ (ae_iff.mp h);intro y hy handled
       obtain ⟨a,_,uniq⟩:=handled
       exact hne ((uniq t ⟨ht,hy.1⟩).trans (uniq u ⟨hu,hy.2⟩).symm)
     exact ((O t).inter (O u) |>.measure_ne_zero μ ⟨x,hx,hy⟩) hm
   exact ⟨T,dis.countable_of_isOpen (fun t _=>O t) (fun t _=>N t),h⟩
 · rintro ⟨T,_,h⟩; exact ⟨T,h⟩
variable (p d:ℕ) [Fact p.Prime]
local notation "P" => (Fin d → ℚ_[p])
variable [MeasurableSpace (Fin d→ℚ_[p])] [BorelSpace (Fin d→ℚ_[p])]
theorem both_countable (hd:2≤d) :
 (∃ T:Set P,Nice T ∧ IsL2Spectral P (normalizedRestriction Measure.addHaar T) ∧ ¬CountableAETile Measure.addHaar T) ∧
 (∃ T:Set P,Nice T ∧ CountableAETile Measure.addHaar T ∧ ¬IsL2Spectral P (normalizedRestriction Measure.addHaar T)) := by
 obtain ⟨⟨A,hA,s,n⟩,⟨B,hB,t,m⟩⟩:=all_dimensions_both p d hd
 exact ⟨⟨A,hA,s,fun h=>n ((honest_translates _ _ hA.2.2.1 hA.1).mpr h)⟩,⟨B,hB,(honest_translates _ _ hB.2.2.1 hB.1).mp t,m⟩⟩
#print axioms both_countable
end
end AIndependent.Fug.Analysis
