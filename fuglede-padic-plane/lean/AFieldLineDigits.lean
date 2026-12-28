import ALineNormal
import AArbitraryProduct
open Set MeasureTheory Topology TopologicalSpace Function
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "I" => ℤ_[p]
def evalZeroP : (Fin 1→P)→+P where
 toFun x:=x 0
 map_zero':=rfl
 map_add' _ _:=rfl
theorem evalZeroOpen : IsOpenEmbedding (evalZeroP p) := (Homeomorph.funUnique (Fin 1) (ℚ_[p])).isOpenEmbedding
theorem field_line_normal (A:Set P) (ak:IsCompact A) (ao:IsOpen A) (an:A.Nonempty) :
 ∃ (f:(Fin 1→I)→+P) (_hf:IsOpenEmbedding f) (m:ℕ) (a:Finset (ZMod (p^m))),
 a.Nonempty ∧ A=f '' ((lineDigits p m) ⁻¹' (↑a:Set _)) := by
 let E:=Homeomorph.funUnique (Fin 1) (ℚ_[p])
 let T:=E.symm '' A
 have nt:T.Nonempty:=an.image _
 obtain ⟨u,hu,n,hn⟩:=line_normal p T (ak.image E.symm.continuous) (E.symm.isOpenMap _ ao) nt
 obtain ⟨a,na,ea⟩:=hn n le_rfl
 let f:=(evalZeroP p).comp (scalarEmbed p 1 u)
 refine ⟨f,(evalZeroOpen p).comp (scalarEmbed_open p 1 u hu),n,a,na,?_⟩
 have et:E '' T=A:=by change E '' (E.symm '' A)=A;rw [Set.image_image];simp [Function.comp_def]
 rw [←et,ea,Set.image_image];rfl
variable {H:Type} [MeasurableSpace H]
def normalizeFinite (ν:Measure H) := (((ν univ).toNNReal)⁻¹ • ν)
theorem normalization_is_probability (ν:Measure H) [IsFiniteMeasure ν] (hn:ν≠0) :
 IsProbabilityMeasure (normalizeFinite ν) := by
 have nz:ν univ≠0:=fun e=>hn (Measure.measure_univ_eq_zero.mp e)
 have ft:ν univ≠⊤:=measure_ne_top _ _
 constructor
 change ↑(((ν univ).toNNReal)⁻¹) * ν univ=1
 rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz,ft⟩),ENNReal.coe_toNNReal ft]
 exact ENNReal.inv_mul_cancel nz ft
#print axioms field_line_normal
#print axioms normalization_is_probability
end
end AIndependent.Fug.Analysis
