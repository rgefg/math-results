import BPhaseChart
import BPairNecessity
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate
namespace BReverse
noncomputable section
variable {G V D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [AddCommGroup D]

variable [Fintype D] [DecidableEq D] {n:ℕ} [NeZero n]
theorem arbitrary_sufficient (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+D)
 (op:∀X:Set D,IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (split:∀x y:G,x≠y→ ∃ c:Char G,c.val x≠c.val y)
 (phase:D→D→+ZMod n) (symm:∀x y,phase x y=phase y x)
 (A B:Finset D) (ha:A.Nonempty) (hs:PairedSpectrum (complexCharacter n) phase A B) :
 IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _)))) := by
 classical
 have hB:B.Nonempty := Finset.card_pos.mp (hs.1 ▸ Finset.card_pos.mpr ha)
 letI : Nonempty (↑B):=⟨⟨_,hB.choose_spec⟩⟩
 apply real_finite_orthobasis_lift f hf r op on split A ha (fun j:B=> chart phase j.val)
    (fun _ _ => Circle.norm_coe _) ((Fintype.card_coe B).trans hs.1.symm)
 intro j k h;simpa only [chartDiff symm] using hs.2 _ k.prop _ j.prop (fun z=>h (Subtype.ext z.symm))
#print axioms arbitrary_sufficient
end
end BReverse
