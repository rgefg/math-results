import APushL2
import Mathlib.MeasureTheory.Measure.Regular
open Set MeasureTheory Topology
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G P:Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup P] [TopologicalSpace P]
variable [IsTopologicalAddGroup G] [IsTopologicalAddGroup P]
theorem along_embedding (f:G→+P) (hf:IsOpenEmbedding f) (c:Char G) :
 ∃ d:Char P,∀ x:G,d.val (f x)=c.val x := by
 classical
 choose g hg using f.rangeRestrict_surjective
 have inv (x:f.range) : f (g x) = x := congrArg Subtype.val (hg x)
 have cont:Continuous g := hf.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def,inv] using (continuous_subtype_val : Continuous (fun x:f.range => x.val)))
 let a:Char f.range:=⟨⟨fun x=>c.val (g x),c.val.continuous.comp cont⟩, (fun x y=>by
   have E:g (x+y)=g x+g y := hf.injective (by rw [map_add,inv,inv,inv];rfl)
   change c.val (g (x+y))=c.val (g x)*c.val (g y);rw [E,c.prop.1]), fun x=>c.prop.2 _⟩
 obtain ⟨d,hd⟩:=actual_char_extension f.range hf.isOpen_range a
 refine ⟨d,fun x=>?_⟩
 have e:= hd (f.rangeRestrict x)
 change d.val (f x) = c.val (g (f.rangeRestrict x)) at e
 rw [hf.injective (inv (f.rangeRestrict x))] at e;exact e
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
theorem comap_invariant (f:G→+P) (hf:IsOpenEmbedding f) (ρ:Measure P) [ρ.IsAddLeftInvariant] :
 (ρ.comap f).IsAddLeftInvariant := by
 constructor;intro k;ext T hT
 rw [Measure.map_apply (measurable_const_add k) hT,hf.measurableEmbedding.comap_apply,hf.measurableEmbedding.comap_apply]
 have e : f '' ((fun g:G =>k+g) ⁻¹' T) = (fun p:P =>f k+p) ⁻¹' (f '' T) := by
   ext a;constructor
   · rintro ⟨b,hb,rfl⟩;exact ⟨k+b,hb,f.map_add k b⟩
   · rintro ⟨b,hb,eb⟩; refine ⟨b-k,?_,?_⟩
     · change k+(b-k)∈T;simpa using hb
     · rw [map_sub,eb];change f k+a-f k=a;abel
 rw [e,measure_preimage_add]
theorem map_back (f:G→+P) (hf:IsOpenEmbedding f) (ρ:Measure P) (S:Set G) :
    ((ρ.comap f).restrict S).map f=ρ.restrict (f '' S) := by
 rw [hf.measurableEmbedding.restrict_comap,hf.measurableEmbedding.map_comap,
     Measure.restrict_restrict hf.measurableEmbedding.measurableSet_range,Set.inter_eq_right.mpr (image_subset_range f S)]
#print axioms along_embedding
#print axioms map_back
end
end AIndependent.Fug.Analysis
