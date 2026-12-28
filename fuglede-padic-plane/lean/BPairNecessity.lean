import BPhaseChart
import BAmbientPull
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis Finset
open scoped BigOperators ComplexConjugate
namespace BReverse
noncomputable section
variable {G V D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [AddCommGroup D]

variable [Fintype D] [DecidableEq D] {n:ℕ} [NeZero n]
theorem arbitrary_necessary (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+D)
 (op:∀X:Set D,IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (phase:D→D→+ZMod n) (symm:∀x y,phase x y=phase y x)
 (sep:∀j k,(∀ x,phase j x=phase k x)→j=k)
 (A:Finset D) (ha:A.Nonempty)
 (hs:IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _))))) :
 ∃ B:Finset D,PairedSpectrum (complexCharacter n) phase A B := by
 classical
 letI : MeasurableSpace G:=borel _
 letI : BorelSpace G:=⟨rfl⟩
 let S:=r ⁻¹' (↑A:Set _); let T:=f '' S
 let ρ:Measure V:=Measure.addHaar
 obtain ⟨_,_,_,nz,ft⟩:=general_regular f hf r op on (↑A:Set D) (Finset.coe_nonempty.mpr ha)
 have fK:IsCompact (Set.range f) := isCompact_range hf.continuous
 let Pμ:=((ρ T).toNNReal)⁻¹ • ρ
 let Gμ:=Pμ.comap f
 let ν:=Gμ.restrict S
 letI : Gμ.IsAddLeftInvariant := comap_invariant f hf Pμ
 letI : IsFiniteMeasure Gμ := ⟨by
   change (Pμ.comap f) Set.univ<⊤
   rw [hf.measurableEmbedding.comap_apply,Set.image_univ]
   exact fK.measure_lt_top⟩
 letI : IsProbabilityMeasure ν := ⟨by
   rw [Measure.restrict_apply_univ];change Pμ.comap f S=1
   rw [hf.measurableEmbedding.comap_apply]
   change ↑(((ρ T).toNNReal)⁻¹) * ρ T=1
   rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz.ne',ft.ne⟩),ENNReal.coe_toNNReal ft.ne]; exact ENNReal.inv_mul_cancel nz.ne' ft.ne⟩
 have E : Measure.map f ν=normalizedRestriction ρ T := map_back f hf Pμ S
 obtain ⟨J,χ,b,hb⟩:=BReverse.pull_actual_basis f hf ν (E ▸ hs)
 letI : MeasurableSpace D:=⊤
 letI : MeasurableSingletonClass D:=⟨fun _=>trivial⟩
 have mr:Measurable r:=fun U _=> (op U).measurableSet
 let Sec:Type := {j:J // zeroSec r (χ j)}
 obtain ⟨ff,card⟩:=zeroSectorCard r mr op on A ha Gμ b χ hb
 letI : Finite Sec := ff
 letI : Fintype Sec := Fintype.ofFinite Sec
 let η (j:Sec) := down r on (χ j.val) j.property
 choose w hw using (fun j:Sec=>chartOnto sep (η j))
 have eq (j:Sec) (a:D) : chart phase (w j) a=η j a := congrArg (fun c:AddChar D ℂ=>c a) (hw j)
 have inj : Function.Injective w := by
   intro i j je
   have same : χ i.val=χ j.val := by
     apply Subtype.ext;apply ContinuousMap.ext;intro x
     change (χ i.val).val x=(χ j.val).val x
     rw [←downVal r on _ i.property x,←downVal r on _ j.property x]
     change η i (r x)=η j (r x);rw [←eq,←eq,je]
   apply Subtype.ext;apply b.orthonormal.linearIndependent.injective
   rw [hb,hb,same]
 refine ⟨Finset.univ.image w,?_,?_⟩
 · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,←Nat.card_eq_fintype_card]
   exact card.symm
 · intro u hu v hv ne;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hu;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
   have diff:i.val≠j.val := fun e=>ne (congrArg w (Subtype.ext e.symm))
   have gram:=outerGram r mr on A Gμ b χ hb diff i.property j.property
   change (∑ a∈A,η j a*conj (η i a))=0 at gram
   simp_rw [←eq,chartDiff symm] at gram
   exact gram
#print axioms arbitrary_necessary
end
end BReverse
