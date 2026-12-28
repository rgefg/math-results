import BProbabilityChar
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G V:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]


variable {Y:Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
 [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable (p m:ℕ) [Fact p.Prime]
local instance : NeZero p:=⟨(Fact.out:Nat.Prime p).ne_zero⟩
local notation "Z" => ZMod (p^m)
theorem real_measure_line (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+Z)
 (op:∀X:Set Z,IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (split:∀x y:G,x≠y→ ∃ c:Char G,c.val x≠c.val y)
 (A:Finset Z) (ha:A.Nonempty) (ν:Measure Y) [IsProbabilityMeasure ν]
 (hs:IsL2Spectral (V×Y) ((normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _)))).prod ν)) :
 IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _)))) ∧ IsL2Spectral Y ν := by
 classical
 letI : MeasurableSpace G:=borel _
 letI : BorelSpace G:=⟨rfl⟩
 let S:=r ⁻¹' (↑A:Set _); let T:=f '' S
 let ρ:Measure V:=Measure.addHaar
 obtain ⟨_,_,_,nz,ft⟩:=general_regular f hf r op on (↑A:Set Z) (Finset.coe_nonempty.mpr ha)
 have fK:IsCompact (Set.range f) := isCompact_range hf.continuous
 let Pμ:=((ρ T).toNNReal)⁻¹ • ρ
 let Gμ:=Pμ.comap f
 let α:=Gμ.restrict S
 letI : Gμ.IsAddLeftInvariant := comap_invariant f hf Pμ
 letI : IsFiniteMeasure Gμ := ⟨by
   change (Pμ.comap f) Set.univ<⊤
   rw [hf.measurableEmbedding.comap_apply,Set.image_univ]
   exact fK.measure_lt_top⟩
 letI : IsProbabilityMeasure α := ⟨by
   rw [Measure.restrict_apply_univ];change Pμ.comap f S=1
   rw [hf.measurableEmbedding.comap_apply]
   change ↑(((ρ T).toNNReal)⁻¹) * ρ T=1
   rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz.ne',ft.ne⟩),ENNReal.coe_toNNReal ft.ne]; exact ENNReal.inv_mul_cancel nz.ne' ft.ne⟩
 have E : Measure.map f α=normalizedRestriction ρ T := map_back f hf Pμ S
 have hP : IsL2Spectral (V×Y) ((α.map f).prod ν) := by rw [E];exact hs
 obtain ⟨J,b,φ,η,hb⟩:=pull_split f hf α ν hP
 let w (j:J):Lp ℂ 2 ν:=boundedL2 ν (η j)
 have wn (j:J):‖w j‖=1:=probability_char_norm ν _
 have unit : ∃y:Lp ℂ 2 ν,‖y‖=1:=⟨boundedL2 ν (oneChar:Char Y),probability_char_norm ν _⟩
 obtain ⟨⟨C,hC⟩,⟨I,pick,base,eq⟩⟩:=measure_factor_frequencies p m r op on A ha Gμ ν b φ w hb wn unit
 refine ⟨arbitrary_sufficient f hf r op on split cyclicPair (cyclic_sym p m) A C ha hC,?_⟩
 refine ⟨I,fun i=>η (pick i),base,fun i=>?_⟩
 rw [eq];exact BoundedContinuousFunction.coeFn_toLp 2 ν ℂ _
#print axioms real_measure_line
#check real_measure_line
end BReverse
