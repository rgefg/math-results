import ASectorBasis
import ADigitTopology
import AFugBasis
open Set MeasureTheory UniversalFuglede
open scoped ComplexConjugate BigOperators
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
abbrev sqVal (j x:SquareG p L) : ℂ := (complexCharacter (p^4*L)).eval (squarePhase p L x j)
private theorem sqnorm (j x:SquareG p L) : ‖sqVal p L j x‖=1 := Circle.norm_coe _
private theorem conj_as_neg (i x:SquareG p L) : conj (sqVal p L i x)=sqVal p L (-i) x := by
  have prod1 : sqVal p L i x * conj (sqVal p L i x)=1 := by rw [RCLike.mul_conj,sqnorm]; norm_num
  have pn : sqVal p L i x * sqVal p L (-i) x=1 := by
    unfold sqVal;rw [←PrimChar.map_add]
    have e : squarePhase p L x i + squarePhase p L x (-i) = 0 := by
      unfold squarePhase;simp only [Prod.fst_neg,Prod.snd_neg];ring
    rw [e,PrimChar.map_zero]
  exact mul_left_cancel₀ (fun h => by simpa [h] using sqnorm p L i x) (prod1.trans pn.symm)
theorem sqGram (A B:Finset (SquareG p L)) (σ:SquareSpectrum p L (complexCharacter (p^4*L)) A B)
 (i j:B) (ne:i≠j) : ∑ x∈A, sqVal p L j.val x * conj (sqVal p L i.val x)=0 := by
  simp_rw [conj_as_neg]
  have prod (x:SquareG p L) : sqVal p L j x * sqVal p L (-i.val) x=sqVal p L (j.val-i.val) x := by
    unfold sqVal;rw [←PrimChar.map_add];congr 1
    unfold squarePhase;simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg];ring
  simp_rw [prod]
  exact σ.2 j.val j.prop i.val i.prop (fun e => ne (Subtype.ext e.symm))
variable {G:Type} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
variable (r:G →+ SquareG p L)
private def liftSq (hopen: ∀ S:Set (SquareG p L),IsOpen (r ⁻¹' S)) (j:SquareG p L) : Char G := by
  refine ⟨⟨fun x => sqVal p L j (r x),?_⟩,?_,fun x => sqnorm p L j _⟩
  · apply continuous_def.mpr;intro S _;exact hopen ((sqVal p L j) ⁻¹' S)
  · intro x y; change sqVal p L j (r (x+y))=sqVal p L j (r x)*sqVal p L j (r y); unfold sqVal;rw [←PrimChar.map_add,map_add];congr 1
    unfold squarePhase;simp only [Prod.fst_add,Prod.snd_add];ring
/-- Real finite-square certificate → actual L² restricted to its inverse image in
any suitable compact group, including the p-adic integer plane. -/
theorem square_positive_lift (hopen : ∀ S:Set (SquareG p L),IsOpen (r ⁻¹' S))
 (sep:∀ x y:G,x≠y → ∃ c:Char G,c.val x≠c.val y) (onto:Function.Surjective r)
 (A B:Finset (SquareG p L)) (ha:A.Nonempty) (σ:SquareSpectrum p L (complexCharacter (p^4*L)) A B)
 (μ:Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ]
 [IsProbabilityMeasure (μ.restrict (r ⁻¹' (↑A:Set _)))] [(μ.restrict (r ⁻¹' (↑A:Set _))).WeaklyRegular] :
 ∃ (J:Type) (χ:J→Char G) (b:HilbertBasis J ℂ (Lp ℂ 2 (μ.restrict (r ⁻¹' (↑A:Set _))))), ∀ j,b j=toL2 _ (χ j) := by
  classical
  letI : MeasurableSpace (SquareG p L):=⊤
  letI : MeasurableSingletonClass (SquareG p L):=⟨fun _=>trivial⟩
  have hm:Measurable r:=fun S _ => (hopen S).measurableSet
  choose pick hp using actual_char_extension r.ker (hopen {0})
  obtain ⟨bb,bbEq⟩ := squareSpectrum_basis p L A B ha σ
  let ψ := fun j:B => liftSq p L r hopen j.val
  obtain ⟨basis,eb⟩ := finite_to_l2_basis r hm onto A μ sep pick
    (fun τ => Subtype.ext (ContinuousMap.ext (hp τ))) bb ψ
    (fun j:B => sqVal p L j.val) (fun _ _ => rfl) bbEq
    (by intro j; simp [sqVal,squarePhase,PrimChar.map_zero])
    (sqGram p L A B σ)
    (fun _ _ => integrableOn_univ.mp (IntegrableOn.of_finite (Set.toFinite _)))
  exact ⟨Char r.ker × B,fun i => times (pick i.1) (ψ i.2),basis,congrFun eb⟩
#print axioms square_positive_lift
end
end AIndependent.Fug.Analysis
