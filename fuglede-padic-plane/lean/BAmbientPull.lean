import APlanePositive
import BSquareNecessity
open Set MeasureTheory Topology AIndependent.Fug.Analysis
noncomputable section
namespace BReverse
variable {G P:Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup P] [TopologicalSpace P]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P] [CompactSpace G]
def pullChar (f:G→+P) (cf:Continuous f) (φ:Char P) : Char G :=
 ⟨⟨fun x => φ.val (f x),φ.val.continuous.comp cf⟩,fun x y=>by change φ.val (f (x+y))=_;rw [map_add,φ.prop.1];rfl, fun x=>φ.prop.2 _⟩
theorem pull_actual_basis (f:G→+P) (emb:IsOpenEmbedding f) (ν:Measure G) [IsFiniteMeasure ν]
 (h:IsL2Spectral P (ν.map f)) :
 ∃ (J:Type) (φ:J→Char G) (b:HilbertBasis J ℂ (Lp ℂ 2 ν)),∀ j,b j=toL2 ν (φ j) := by
 classical
 let τ:=ν.map f
 let mp:MeasurePreserving f ν τ:=⟨emb.measurableEmbedding.measurable,rfl⟩
 let T:Lp ℂ 2 τ →ₗᵢ[ℂ] Lp ℂ 2 ν:=Lp.compMeasurePreservingₗᵢ ℂ f mp
 have onto:Function.Surjective T := by
   intro v
   let g:P→ℂ:=Function.extend f (v:G→ℂ) (fun _=>0)
   have eg:g ∘ f=(v:G→ℂ):=funext fun x=>emb.injective.extend_apply (v:G→ℂ) (fun _=>0) x
   have hg:MemLp g 2 τ:=emb.measurableEmbedding.memLp_map_measure_iff.mpr (by rw [eg]; exact Lp.memLp v)
   refine ⟨hg.toLp g,?_⟩
   apply Lp.ext
   have h1:=Lp.coeFn_compMeasurePreserving (hg.toLp g) mp
   have h2:=mp.quasiMeasurePreserving.ae hg.coeFn_toLp
   filter_upwards [h1,h2] with x hx hy
   exact hx.trans (hy.trans (congrFun eg x))
 let e:=LinearIsometryEquiv.ofSurjective T onto
 obtain ⟨J,χ,b,hb⟩:=h
 let c:=HilbertBasis.ofRepr (e.symm.trans b.repr)
 refine ⟨J,fun j=>pullChar f emb.continuous (χ j),c,?_⟩
 intro j
 have eq:c j=T (b j):=rfl
 rw [eq];apply Lp.ext
 have h1:=Lp.coeFn_compMeasurePreserving (b j) mp
 have h2:=mp.quasiMeasurePreserving.ae (hb j)
 have h3:toL2 ν (pullChar f emb.continuous (χ j)) =ᵐ[ν] (pullChar f emb.continuous (χ j)).val :=
   (maps _).coeFn_toLp (p:=2) (𝕜:=ℂ) ν
 filter_upwards [h1,h2,h3] with x hx hy hz
 exact hx.trans (hy.trans hz.symm)
#print axioms pull_actual_basis
end BReverse
