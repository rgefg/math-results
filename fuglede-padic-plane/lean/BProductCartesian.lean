import BProductDiag
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BReverse
variable {G H V W D E:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G]
 [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
 [CompactSpace H] [T2Space H] [PseudoMetrizableSpace H] [SecondCountableTopology H]
 [AddCommGroup V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [AddCommGroup W] [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [LocallyCompactSpace W]
 [MeasurableSpace (V×W)] [BorelSpace (V×W)] [AddCommGroup D] [AddCommGroup E]
theorem prodPreOpen (r:G→+D) (s:H→+E) (op:∀X:Set D,IsOpen (r ⁻¹' X)) (oq:∀Y:Set E,IsOpen (s ⁻¹' Y)) (U:Set (D×E)) :
 IsOpen ((r.prodMap s) ⁻¹' U) := by
 apply isOpen_iff_mem_nhds.mpr
 intro x hx
 let S := r ⁻¹' ({r x.1}:Set D)
 let T := s ⁻¹' ({s x.2}:Set E)
 have hS:IsOpen S:=op _
 have hT:IsOpen T:=oq _
 have mem:x∈S×ˢT := ⟨rfl,rfl⟩
 filter_upwards [(hS.prod hT).mem_nhds mem] with y hy
 change (r y.1,s y.2)∈U
 rw [show r y.1=r x.1 from hy.1,show s y.2=s x.2 from hy.2]
 exact hx
theorem prodSep (c:∀x y:G,x≠y → ∃χ:Char G,χ.val x≠χ.val y)
 (d:∀x y:H,x≠y → ∃χ:Char H,χ.val x≠χ.val y)
 (x y:G×H) (h:x≠y) : ∃χ:Char (G×H),χ.val x≠χ.val y := by
 by_cases e:x.1=y.1
 · obtain ⟨χ,n⟩:=d x.2 y.2 (fun z=> h (Prod.ext e z));exact ⟨onSnd χ,n⟩
 · obtain ⟨χ,n⟩:=c x.1 y.1 e;exact ⟨onFst χ,n⟩
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
theorem cartesian_spectral (f:G→+V) (g:H→+W) (hf:IsOpenEmbedding f) (hg:IsOpenEmbedding g)
 (r:G→+SquareG p L) (s:H→+SquareG p L)
 (op:∀X:Set (SquareG p L),IsOpen (r ⁻¹' X)) (oq:∀Y:Set (SquareG p L),IsOpen (s ⁻¹' Y))
 (on:Function.Surjective r) (ot:Function.Surjective s)
 (c:∀x y:G,x≠y → ∃χ:Char G,χ.val x≠χ.val y) (d:∀x y:H,x≠y → ∃χ:Char H,χ.val x≠χ.val y)
 (A C:Finset (SquareG p L)) (na:A.Nonempty) (nc:C.Nonempty) (ht:SquareTilePair p L A C) :
 IsL2Spectral (V×W) (normalizedRestriction Measure.addHaar ((f '' (r ⁻¹' (A:Set _))) ×ˢ (g '' (s ⁻¹' (C:Set _))))) := by
 classical
 have su : Function.Surjective (r.prodMap s) := by
   rintro ⟨x,y⟩;obtain ⟨a,ea⟩:=on x;obtain ⟨b,eb⟩:=ot y;exact ⟨(a,b),Prod.ext ea eb⟩
 have eq:(f.prodMap g) '' ((r.prodMap s) ⁻¹' (↑(A.product C):Set _))=
            (f '' (r ⁻¹' (A:Set _))) ×ˢ (g '' (s ⁻¹' (C:Set _))) := by
   have p0: ((r.prodMap s) ⁻¹' (↑(A.product C):Set _)) = (r ⁻¹' (A:Set _)) ×ˢ (s ⁻¹' (C:Set _)) := by
     ext z; exact Finset.mem_product
   rw [p0];exact Set.prodMap_image_prod _ _ _ _
 rw [←eq]
 apply real_finite_orthobasis_lift (f.prodMap g) (hf.prodMap hg) (r.prodMap s)
    (prodPreOpen r s op oq) su (prodSep c d) (A.product C) (na.product nc) (diag p L)
    (diagNorm p L) _ (diagGram p L A C ht)
 exact (square_tile_card p L _ _ ht).symm.trans (Finset.card_product A C).symm
#print axioms cartesian_spectral
end BReverse
