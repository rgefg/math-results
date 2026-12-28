import BMeasureFactors
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G Y V:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] 
 [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [T2Space V]
 [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
theorem pull_split (f:G→+V) (hf:IsOpenEmbedding f) (α:Measure G) [IsFiniteMeasure α] (ν:Measure Y) [IsFiniteMeasure ν]
 (h:IsL2Spectral (V×Y) ((α.map f).prod ν)) :
 ∃ (J:Type) (b:HilbertBasis J ℂ (Lp ℂ 2 (α.prod ν))) (φ:J→Char G) (η:J→Char Y),
 ∀ j, b j=tensor (toL2 α (φ j)) (boundedL2 ν (η j)) := by
 classical
 let u := Prod.map f (id:Y→Y)
 have eu:IsOpenEmbedding u:=hf.prodMap .id
 have E : Measure.map u (α.prod ν)=(α.map f).prod ν:=by
   simpa [u] using (Measure.map_prod_map α ν hf.measurableEmbedding.measurable (measurable_id (α:=Y))).symm
 let β:=α.prod ν
 let τ:=β.map u
 let mp:MeasurePreserving u β τ:=⟨eu.measurableEmbedding.measurable,rfl⟩
 let T:Lp ℂ 2 τ →ₗᵢ[ℂ] Lp ℂ 2 β:=Lp.compMeasurePreservingₗᵢ ℂ u mp
 have onto:Function.Surjective T := by
   intro v
   let g:(V×Y)→ℂ:=Function.extend u (v:(G×Y)→ℂ) (fun _=>0)
   have eg:g ∘ u=(v:(G×Y)→ℂ):=funext fun x=>eu.injective.extend_apply (v:(G×Y)→ℂ) (fun _=>0) x
   have hg:MemLp g 2 τ:=eu.measurableEmbedding.memLp_map_measure_iff.mpr (by rw [eg]; exact Lp.memLp v)
   refine ⟨hg.toLp g,?_⟩
   apply Lp.ext
   have h1:=Lp.coeFn_compMeasurePreserving (hg.toLp g) mp
   have h2:=mp.quasiMeasurePreserving.ae hg.coeFn_toLp
   filter_upwards [h1,h2] with x hx hy
   exact hx.trans (hy.trans (congrFun eg x))
 let e:=LinearIsometryEquiv.ofSurjective T onto
 obtain ⟨J,χ,b,hb⟩:=(show IsL2Spectral (V×Y) τ from by change IsL2Spectral _ (Measure.map u (α.prod ν));rw [E];exact h)
 let left (j:J):Char G := pullChar ((AddMonoidHom.inl V Y).comp f) (hf.continuous.prodMk continuous_const) (χ j)
 let right (j:J):Char Y := pullChar (AddMonoidHom.inr V Y) (continuous_const.prodMk continuous_id) (χ j)
 let c:=HilbertBasis.ofRepr (e.symm.trans b.repr)
 refine ⟨J,c,left,right,?_⟩
 intro j
 have eq:c j=T (b j):=rfl
 rw [eq];apply Lp.ext
 have h1:=Lp.coeFn_compMeasurePreserving (b j) mp
 have h2:=mp.quasiMeasurePreserving.ae (hb j)
 have e1:toL2 α (left j)=ᵐ[α] (left j).val := (maps _).coeFn_toLp (p:=2) (𝕜:=ℂ) α
 have e2:boundedL2 ν (right j)=ᵐ[ν] (right j).val := BoundedContinuousFunction.coeFn_toLp 2 _ ℂ _
 have h3:∀ᵐ z ∂α.prod ν,toL2 α (left j) z.1=(left j).val z.1 := Measure.quasiMeasurePreserving_fst.ae e1
 have h4:∀ᵐ z ∂α.prod ν,boundedL2 ν (right j) z.2=(right j).val z.2 := Measure.quasiMeasurePreserving_snd.ae e2
 filter_upwards [h1,h2,h3,h4,tensor_eq (toL2 α (left j)) (boundedL2 ν (right j))] with z hz hu h3 h4 h5
 change ((Lp.compMeasurePreserving u mp) (b j)) z=_
 rw [hz,Function.comp_apply,hu,h5,h3,h4]
 change (χ j).val (f z.1,z.2)=(χ j).val (f z.1,0)*(χ j).val (0,z.2)
 rw [←(χ j).prop.1];simp
#print axioms pull_split
end BReverse
