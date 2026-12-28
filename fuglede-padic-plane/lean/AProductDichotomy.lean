import AActualProductLine
import AActualProductLineSwap
import BAllProduct
open Set MeasureTheory Topology TopologicalSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local instance : MeasurableSpace ℚ_[p] := borel _
local instance : BorelSpace ℚ_[p] := ⟨rfl⟩
abbrev Vect (d:ℕ):=Fin d→ℚ_[p]
def ProductProperty (d e:ℕ) := ∀ (A:Set (Vect p d)) (C:Set (Vect p e)), IsCompact A → IsOpen A → A.Nonempty →
 IsCompact C → IsOpen C → C.Nonempty →
 (IsL2Spectral (Vect p d×Vect p e) (normalizedRestriction Measure.addHaar (A ×ˢ C)) ↔
 IsL2Spectral (Vect p d) (normalizedRestriction Measure.addHaar A) ∧ IsL2Spectral (Vect p e) (normalizedRestriction Measure.addHaar C))
theorem product_dimension_dichotomy (d e:ℕ) (hd:0<d) (he:0<e) :
 ProductProperty p d e ↔ min d e=1 := by
 constructor
 · intro all
   by_contra h
   have h1:2≤d:=by omega
   have h2:2≤e:=by omega
   obtain ⟨A,C,na,nc,_,_,bad,good⟩:=BReverse.all_products_both_ge_two p d e h1 h2
   exact bad (((all A C na.2.1 na.2.2.1 na.1 nc.2.1 nc.2.2.1 nc.1).mp good).1)
 · intro h
   have either:d=1 ∨ e=1:=by omega
   rcases either with rfl|rfl
   · exact all_line_products p e
   · intro A C ak ao an ck co cn
     exact (all_line_products_swapped p d C A ck co cn ak ao an).trans and_comm
#print axioms product_dimension_dichotomy
#check product_dimension_dichotomy
#print ProductProperty
end
end AIndependent.Fug.Analysis
