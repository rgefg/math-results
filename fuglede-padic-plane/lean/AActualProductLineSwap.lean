import ASwappedProduct
import ALineNormal
open Set MeasureTheory Topology TopologicalSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p d:ℕ) [Fact p.Prime]
local notation "X" => (Fin 1→ℚ_[p])
local notation "Y" => (Fin d→ℚ_[p])
variable [MeasurableSpace (Fin 1→ℚ_[p])] [BorelSpace (Fin 1→ℚ_[p])]
 [MeasurableSpace (Fin d→ℚ_[p])] [BorelSpace (Fin d→ℚ_[p])]
 [MeasurableSpace ((Fin d→ℚ_[p]) × (Fin 1→ℚ_[p]))] [BorelSpace ((Fin d→ℚ_[p]) × (Fin 1→ℚ_[p]))]
theorem all_line_products_swapped (A:Set X) (C:Set Y) (ak:IsCompact A) (ao:IsOpen A) (an:A.Nonempty)
 (ck:IsCompact C) (co:IsOpen C) (cn:C.Nonempty) :
 IsL2Spectral (Y×X) (normalizedRestriction Measure.addHaar (C ×ˢ A)) ↔
 IsL2Spectral X (normalizedRestriction Measure.addHaar A) ∧ IsL2Spectral Y (normalizedRestriction Measure.addHaar C) := by
 obtain ⟨u,uu,n,hn⟩:=line_normal p A ak ao an
 obtain ⟨v,vv,k,hk⟩:=vector_normal p d C ck co cn
 let m:=max n k
 obtain ⟨a,ha,ea⟩:=hn m (le_max_left ..)
 obtain ⟨b,hb,eb⟩:=hk m (le_max_right ..)
 rw [ea,eb]
 exact BReverse.line_vector_lift_swap p m d (scalarEmbed p 1 u) (scalarEmbed p d v) (scalarEmbed_open p 1 u uu) (scalarEmbed_open p d v vv)
   (lineDigits p m) (allDigits p d m) (lineDigits_open p m) (allDigits_open p d m)
   (lineDigits_on p m) (allDigits_on p d m) (coord_separates p 1) (coord_separates p d) a b ha hb
#print axioms all_line_products_swapped
#check all_line_products_swapped
end
end AIndependent.Fug.Analysis
