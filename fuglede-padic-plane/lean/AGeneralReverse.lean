import AGeneralDigit
import BPlaneNegative
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G V D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [AddCommGroup D]
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
theorem general_necessary (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+SquareG p L)
 (op:∀X:Set (SquareG p L),IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (A:Finset (SquareG p L)) (ha:A.Nonempty) (hs:IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _))))) :
 ∃ B,SquareSpectrum p L (complexCharacter (p^4*L)) A B := by
 classical
 letI : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
 letI : MeasurableSpace G:=borel _
 letI : BorelSpace G:=⟨rfl⟩
 let S:=r ⁻¹' (↑A:Set _); let T:=f '' S
 let ρ:Measure V:=Measure.addHaar
 obtain ⟨_,_,_,nz,ft⟩:=general_regular f hf r op on (↑A:Set (SquareG p L)) (Finset.coe_nonempty.mpr ha)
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
 letI : MeasurableSpace (SquareG p L):=⊤
 letI : MeasurableSingletonClass (SquareG p L):=⟨fun _=>trivial⟩
 have mr:Measurable r:=fun U _=> (op U).measurableSet
 exact BReverse.finite_square_of_l2 p L r mr op on A ha Gμ b χ hb
#print axioms general_necessary
end
end AIndependent.Fug.Analysis
