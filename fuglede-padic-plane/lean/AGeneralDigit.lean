import APlaneRegular
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G V D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
 [CompactSpace G] [T2Space G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [AddCommGroup V]
 [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
 [MeasurableSpace V] [BorelSpace V] [AddCommGroup D]
theorem general_tile (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+D)
 (op:∀X:Set D,IsOpen (r ⁻¹' X)) (on:Function.Surjective r) (A:Set D) :
 AETile (Measure.addHaar:Measure V) (f '' (r ⁻¹' A)) ↔ Tile A := by
 let U:=f '' (r ⁻¹' ({0}:Set D))
 have O:IsOpen U:=hf.isOpenMap _ (op _)
 have Z:(0:V)∈U:=⟨0,by simp,by simp⟩
 apply Iff.trans (ae_iff_exact_of_invariant Measure.addHaar _ U O Z ?_) ((embed_tile f hf.injective _).trans (lift_exact r on A))
 rintro t ⟨k,hk,rfl⟩ x
 have k0 : r k=0:=hk
 constructor
 · rintro ⟨a,ha,eq⟩
   refine ⟨a-k,?_,?_⟩
   · change r (a-k)∈A;rw [map_sub,k0,sub_zero];exact ha
   · rw [map_sub,eq];abel
 · rintro ⟨a,ha,eq⟩
   refine ⟨a+k,?_,?_⟩
   · change r (a+k)∈A;rw [map_add,k0,add_zero];exact ha
   · rw [map_add,eq]
theorem general_regular (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+D)
 (op:∀X:Set D,IsOpen (r ⁻¹' X)) (on:Function.Surjective r) (A:Set D) (ne:A.Nonempty) :
 let T := f '' (r ⁻¹' A)
 T.Nonempty ∧ IsCompact T ∧ IsOpen T ∧ 0<(Measure.addHaar:Measure V) T ∧ (Measure.addHaar:Measure V) T<⊤ := by
 have C:IsClosed (r ⁻¹' A):=isOpen_compl_iff.mp (by rw [←Set.preimage_compl];exact op _)
 obtain ⟨a,ha⟩:=ne;obtain ⟨x,hx⟩:=on a
 have sn:(r ⁻¹' A).Nonempty := ⟨x,by change r x∈A;rwa [hx]⟩
 have O:=hf.isOpenMap _ (op A)
 have K:=C.isCompact.image hf.continuous
 exact ⟨sn.image _,K,O,(O.measure_ne_zero Measure.addHaar (sn.image _)).bot_lt,K.measure_lt_top⟩
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
theorem general_positive (f:G→+V) (hf:IsOpenEmbedding f) (r:G→+SquareG p L)
 (op:∀X:Set (SquareG p L),IsOpen (r ⁻¹' X)) (on:Function.Surjective r)
 (sep:∀x y:G,x≠y→ ∃ c:Char G,c.val x≠c.val y)
 (A B:Finset (SquareG p L)) (ha:A.Nonempty) (σ:SquareSpectrum p L (complexCharacter (p^4*L)) A B) :
 IsL2Spectral V (normalizedRestriction Measure.addHaar (f '' (r ⁻¹' (A:Set _)))) := by
 classical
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
 letI : (Gμ.restrict S).WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top (measure_ne_top Gμ S)
 obtain ⟨J,χ,b,hb⟩:=square_positive_lift p L r op sep on A B ha σ Gμ
 choose γ hγ using fun i => along_embedding f hf (χ i)
 obtain ⟨b',eb⟩:= lift_basis_by_map f hf.measurableEmbedding.measurable ν b χ hb γ hγ
 have E : Measure.map f ν=normalizedRestriction ρ T := map_back f hf Pμ S
 change IsL2Spectral V (normalizedRestriction ρ T)
 rw [←E]
 exact ⟨J,γ,b',fun i => (eb i) ▸ BoundedContinuousFunction.coeFn_toLp 2 _ ℂ (bounded (γ i))⟩
#print axioms general_tile
#print axioms general_positive
end
end AIndependent.Fug.Analysis
