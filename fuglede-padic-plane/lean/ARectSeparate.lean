import ATensorLinear
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
open Set MeasureTheory Submodule BReverse
open scoped InnerProductSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G H:Type} [MeasurableSpace G] [MeasurableSpace H] {μ:Measure G} {ν:Measure H}
 [IsFiniteMeasure μ] [IsFiniteMeasure ν]
theorem rectangle_sep (f:Lp ℂ 2 (μ.prod ν))
 (h:∀ s:Set G,MeasurableSet s→∀ t:Set H,MeasurableSet t→(∫ z in (s ×ˢ t), f z ∂(μ.prod ν))=0) :
 f=0 := by
 have ifi:Integrable f (μ.prod ν):=MemLp.integrable (by norm_num:1≤(2:ENNReal)) (Lp.memLp f)
 have tot:(∫ z,f z ∂(μ.prod ν))=0:=by simpa using h univ .univ univ .univ
 have az:=ifi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _=>by
   induction s,hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
   | empty => simp
   | basic s hrect => obtain ⟨a,ha,b,hb,rfl⟩:=hrect;exact h a ha b hb
   | compl s hs ih => simpa [ih] using (integral_add_compl hs ifi).trans tot
   | iUnion S hd hm ih => rw [integral_iUnion hm hd ifi.integrableOn];simp [ih])
 apply Lp.ext
 exact az.trans (Lp.coeFn_zero ℂ _ _).symm
theorem indicator_tensor (s:Set G) (t:Set H) (hs:MeasurableSet s) (ht:MeasurableSet t):
 tensor (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℂ)) (indicatorConstLp 2 ht (measure_ne_top ν t) (1:ℂ)) =
 indicatorConstLp 2 (hs.prod ht) (measure_ne_top (μ.prod ν) _) 1 := by
 apply Lp.ext
 have aa:= (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae (@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs (measure_ne_top μ s) (1:ℂ))
 have bb:= (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (@indicatorConstLp_coeFn _ _ _ 2 ν _ t ht (measure_ne_top ν t) (1:ℂ))
 filter_upwards [tensor_eq (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℂ)) (indicatorConstLp 2 ht (measure_ne_top ν t) (1:ℂ)),aa,bb,
   (@indicatorConstLp_coeFn _ _ _ 2 (μ.prod ν) _ (s×ˢt) (hs.prod ht) (measure_ne_top (μ.prod ν) _) (1:ℂ))] with z hz a b c
 rw [hz,a,b,c]
 by_cases h1:z.1∈s <;> by_cases h2:z.2∈t <;> simp [Set.indicator, h1,h2]
#print axioms rectangle_sep
#print axioms indicator_tensor
end
end AIndependent.Fug.Analysis
