import AProductHilbert
open Set MeasureTheory BReverse
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G H:Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup H] [TopologicalSpace H]
 [MeasurableSpace G] [MeasurableSpace H]
theorem two_spectral_measures (μ:Measure G) (ν:Measure H) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
 IsL2Spectral G μ → IsL2Spectral H ν → IsL2Spectral (G×H) (μ.prod ν) := by
 rintro ⟨J,φ,b,hb⟩ ⟨K,ψ,c,hc⟩
 obtain ⟨B,eq⟩:=product_hilbert b c
 refine ⟨J×K,fun i=>times (onFst (φ i.1)) (onSnd (ψ i.2)),B,?_⟩
 intro i;rw [eq]
 have f:=(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae (hb i.1)
 have g:=(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (hc i.2)
 filter_upwards [tensor_eq (b i.1) (c i.2),f,g] with x h1 h2 h3
 change (tensor (b i.1) (c i.2)) x=(φ i.1).val x.1*(ψ i.2).val x.2
 rw [h1,h2,h3]
#print axioms two_spectral_measures
#check two_spectral_measures
end
end AIndependent.Fug.Analysis
