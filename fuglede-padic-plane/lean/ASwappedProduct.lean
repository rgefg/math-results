/- Coordinate-swapped version of BLineVector, using the same finite duality proof; source B, adaptation and verified geometry A. -/
import BLineVector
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
 [MeasurableSpace (W×V)] [BorelSpace (W×V)] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
variable (p m d:ℕ) [Fact p.Prime]
local instance : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "Z" => ZMod (p^m)
local notation "F" => Fin d→Z
theorem line_vector_lift_swap (f:G→+V) (g:H→+W) (hf:IsOpenEmbedding f) (hg:IsOpenEmbedding g)
 (r:G→+Z) (s:H→+F)
 (op:∀X:Set Z,IsOpen (r ⁻¹' X)) (oq:∀Y:Set F,IsOpen (s ⁻¹' Y))
 (on:Function.Surjective r) (ot:Function.Surjective s)
 (c:∀x y:G,x≠y → ∃χ:Char G,χ.val x≠χ.val y) (ds:∀x y:H,x≠y → ∃χ:Char H,χ.val x≠χ.val y)
 (A:Finset Z) (B:Finset F) (na:A.Nonempty) (nb:B.Nonempty) :
 let X:=f '' (r ⁻¹' (A:Set Z));let Y:=g '' (s ⁻¹' (B:Set F))
 IsL2Spectral (W×V) (normalizedRestriction Measure.addHaar (Y ×ˢ X)) ↔
 IsL2Spectral V (normalizedRestriction Measure.addHaar X) ∧ IsL2Spectral W (normalizedRestriction Measure.addHaar Y) := by
 classical
 dsimp only
 have su : Function.Surjective (r.prodMap s) := by
   rintro ⟨x,y⟩;obtain ⟨a,ea⟩:=on x;obtain ⟨b,eb⟩:=ot y;exact ⟨(a,b),Prod.ext ea eb⟩
 let swap:(V×W)→+(W×V):=⟨⟨Prod.swap,rfl⟩,fun _ _=>rfl⟩
 let hfg:=swap.comp (f.prodMap g)
 have wedge : IsOpenEmbedding hfg := (Homeomorph.prodComm V W).isOpenEmbedding.comp (hf.prodMap hg)
 have eq:hfg '' ((r.prodMap s) ⁻¹' (↑(A.product B):Set _))=
            (g '' (s ⁻¹' (B:Set _))) ×ˢ (f '' (r ⁻¹' (A:Set _))) := by
   ext z;constructor
   · rintro ⟨⟨x,y⟩,h,rfl⟩
     obtain ⟨hx,hy⟩:=Finset.mem_product.mp h
     exact ⟨⟨y,hy,rfl⟩,⟨x,hx,rfl⟩⟩
   · rintro ⟨⟨y,hy,ey⟩,⟨x,hx,ex⟩⟩
     exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,Prod.ext ey ex⟩
 rw [←eq]
 constructor
 · intro h
   obtain ⟨C,hC⟩:=arbitrary_necessary hfg wedge (r.prodMap s) (prodPreOpen r s op oq) su
     (productPair (vectorPair p m d)) (pv_sym p m d) (pv_sep p m d) (A.product B) (na.product nb) h
   obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=complex_cyclic_vector_product_factors p m d A B na nb C hC
   exact ⟨arbitrary_sufficient f hf r op on c cyclicPair (cyclic_sym p m) A a na ha,
      arbitrary_sufficient g hg s oq ot ds (vectorPair p m d) (vec_sym p m d) B b nb hb⟩
 · rintro ⟨hA,hB⟩
   obtain ⟨a,ha⟩:=arbitrary_necessary f hf r op on cyclicPair (cyclic_sym p m) (cyclic_sep p m) A na hA
   obtain ⟨b,hb⟩:=arbitrary_necessary g hg s oq ot (vectorPair p m d) (vec_sym p m d) (vec_sep p m d) B nb hB
   exact arbitrary_sufficient hfg wedge (r.prodMap s) (prodPreOpen r s op oq) su
     (prodSep c ds) (productPair (vectorPair p m d)) (pv_sym p m d) _ _ (na.product nb) (finite_prod_suff p m d A a B b ha hb)
#print axioms line_vector_lift_swap
#check line_vector_lift_swap
end BReverse
