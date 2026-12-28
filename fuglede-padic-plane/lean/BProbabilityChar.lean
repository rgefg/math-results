import BNoncompactPull
open Set MeasureTheory UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {Y:Type} [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem probability_char_norm (ν:Measure Y) [IsProbabilityMeasure ν] (χ:Char Y) : ‖boundedL2 ν χ‖=1 := by
 let c:=boundedL2 ν χ
 have ae:c=ᵐ[ν] χ.val:=BoundedContinuousFunction.coeFn_toLp 2 _ ℂ _
 have E:⟪c,c⟫_ℂ=1 := by
    rw [MeasureTheory.L2.inner_def]
    calc (∫ x:Y,⟪c x,c x⟫_ℂ ∂ν)=(∫ _:Y,(1:ℂ) ∂ν) := by
           apply integral_congr_ae;filter_upwards [ae] with x ex
           rw [ex,inner_self_eq_norm_sq_to_K,χ.prop.2];norm_num
         _ = _ := by simp
 rw [inner_self_eq_norm_sq_to_K] at E
 have zr:‖c‖^2=(1:ℝ) := by apply Complex.ofReal_injective;push_cast;exact E
 change ‖c‖=1
 nlinarith [norm_nonneg c]
#print axioms probability_char_norm
end BReverse
