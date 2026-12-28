import BSquareDual
import BDescendedChar
open Set MeasureTheory AIndependent.Fug.Analysis UniversalFuglede Finset
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
theorem fourSwap {n:ℕ} [NeZero n] (j x:ZMod n×ZMod n) : four j x=four x j := by
  change ZMod.stdAddChar (x.1*j.1+x.2*j.2)=ZMod.stdAddChar (j.1*x.1+j.2*x.2);congr 1;ring
theorem fourDiff {n:ℕ} [NeZero n] (j k x:ZMod n×ZMod n) : four j x*conj (four k x)=four (j-k) x := by
  rw [fourSwap j x,fourSwap k x,fourSwap (j-k) x,AddChar.map_sub_eq_div,div_eq_mul_inv]
  have hn : ‖four x k‖=1 := Circle.norm_coe _
  have iv : (four x k)⁻¹ = conj (four x k) := RCLike.inv_eq_conj hn
  exact congrArg (fun v:ℂ => four x j * v) iv.symm
variable {G:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
variable {J:Type}
theorem finite_square_of_l2 (p L:ℕ) [Fact p.Prime] [NeZero p] [NeZero L] (r:G→+SquareG p L)
    [MeasurableSpace (SquareG p L)] [MeasurableSingletonClass (SquareG p L)]
    (hr:Measurable r) (hop:∀ S:Set (SquareG p L),IsOpen (r ⁻¹' S))
    (onto:Function.Surjective r) (A:Finset (SquareG p L)) (na:A.Nonempty) (μ:Measure G)
    [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
    (b:HilbertBasis J ℂ (Lp ℂ 2 (restricted r A μ))) (φ:J→Char G) (hb:∀ j,b j=toL2 _ (φ j)) :
    ∃ T:Finset (SquareG p L),SquareSpectrum p L (complexCharacter (p^4*L)) A T := by
  classical
  let S:Type := {j:J // zeroSec r (φ j)}
  obtain ⟨ff,card⟩:=zeroSectorCard r hr hop onto A na μ b φ hb
  letI : Finite S := ff
  letI : Fintype S := Fintype.ofFinite S
  let η (j:S) := down r onto (φ j.val) j.property
  choose w hw using (fun j:S=>fourOnto (η j))
  have eq (j:S) (a:SquareG p L) : four (w j) a=η j a := congrArg (fun c:AddChar (SquareG p L) ℂ=>c a) (hw j)
  have inj : Function.Injective w := by
    intro i j je
    have same : φ i.val=φ j.val := by
      apply Subtype.ext;apply ContinuousMap.ext;intro x
      change (φ i.val).val x=(φ j.val).val x
      rw [←downVal r onto _ i.property x,←downVal r onto _ j.property x]
      change η i (r x)=η j (r x);rw [←eq,←eq,je]
    apply Subtype.ext;apply b.orthonormal.linearIndependent.injective
    rw [hb,hb,same]
  refine ⟨Finset.univ.image w,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact card.symm
  · intro u hu v hv ne;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hu;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    have diff:i.val≠j.val := fun e=>ne (congrArg w (Subtype.ext e.symm))
    have gram:=outerGram r hr onto A μ b φ hb diff i.property j.property
    change (∑ a∈A,η j a*conj (η i a))=0 at gram
    simp_rw [←eq,fourDiff] at gram
    exact gram
#print axioms finite_square_of_l2
end BReverse
