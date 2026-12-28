import BBesselColors
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G H:Type} [MeasurableSpace G] [MeasurableSpace H] {μ:Measure G} {ν:Measure H} [SFinite μ] [SFinite ν]
theorem tensor_mem (f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν) :
 MemLp (fun z:G×H => f z.1*g z.2) 2 (μ.prod ν) := by
 have a: AEStronglyMeasurable (fun z:G×H=>f z.1*g z.2) (μ.prod ν) :=
   ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν))).mul
   ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)))
 apply (memLp_two_iff_integrable_sq_norm a).mpr
 simp_rw [norm_mul,mul_pow]
 exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).mul_prod
       ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
def tensor (f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) := (tensor_mem f g).toLp _
theorem tensor_eq (f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν) : tensor f g=ᵐ[μ.prod ν] fun z:G×H=>f z.1*g z.2 :=
 (tensor_mem f g).coeFn_toLp
theorem tensor_inner (f f':Lp ℂ 2 μ) (g g':Lp ℂ 2 ν) :
 ⟪tensor f g,tensor f' g'⟫_ℂ=⟪f,f'⟫_ℂ*⟪g,g'⟫_ℂ := by
 simp only [MeasureTheory.L2.inner_def]
 rw [←integral_prod_mul]
 apply integral_congr_ae
 filter_upwards [tensor_eq f g,tensor_eq f' g'] with z hz hw
 rw [hz,hw];simp only [RCLike.inner_apply, map_mul];ring
#print axioms tensor_inner
end BReverse
