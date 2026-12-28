import BAmbientPull
import AFugWitness
open Set MeasureTheory Topology UniversalFuglede AIndependent.Fug AIndependent.Fug.Analysis
namespace BReverse
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
variable [MeasurableSpace (ℚ_[p]×ℚ_[p])] [BorelSpace (ℚ_[p]×ℚ_[p])]
theorem ambient_necessary (L n:ℕ) [NeZero L] (eq:p^4*L=p^n)
 (A:Finset (SquareG p L)) (hA:A.Nonempty) (hs:
 IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar (digitSet p n (p^4*L) eq A))) :
 ∃ B,SquareSpectrum p L (complexCharacter (p^4*L)) A B := by
 classical
 letI : MeasurableSpace (I×I):=borel _
 letI : BorelSpace (I×I):=⟨rfl⟩
 let r:=aligned p (p^4*L) n eq
 let S:=r ⁻¹' (↑A:Set _)
 let f:=embedPair p
 let T:=f '' S
 have ET : T=digitSet p n (p^4*L) eq A := aligned_image p _ n eq _
 have hf : IsOpenEmbedding f:=pair_open_embedding p
 let ρ:Measure (P×P):=Measure.addHaar
 have on:=aligned_onto p (p^4*L) n eq
 have os:IsOpen S:=aligned_open p _ _ _ _
 obtain ⟨a,ha⟩:=hA; obtain ⟨x,hx⟩:=on a
 have sne:S.Nonempty:=⟨x,by change r x∈A;rw [show r x=a from hx];exact ha⟩
 have nz:ρ T≠0 := (hf.isOpenMap _ os).measure_ne_zero ρ (sne.image f)
 have fK:IsCompact (Set.range f) := isCompact_range hf.continuous
 have ft : ρ T≠⊤ := (measure_mono (image_subset_range f S) |>.trans_lt fK.measure_lt_top).ne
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
   rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz,ft⟩),ENNReal.coe_toNNReal ft]; exact ENNReal.inv_mul_cancel nz ft⟩
 have E : Measure.map f ν=normalizedRestriction ρ (digitSet p n (p^4*L) eq A) := by
   rw [←ET];exact map_back f hf Pμ S
 obtain ⟨J,χ,b,hb⟩:=pull_actual_basis f hf ν (E ▸ hs)
 letI : MeasurableSpace (SquareG p L):=⊤
 letI : MeasurableSingletonClass (SquareG p L):=⟨fun _=>trivial⟩
 have mr:Measurable r:=fun U _=> (aligned_open p _ _ eq U).measurableSet
 exact finite_square_of_l2 p L r mr (aligned_open p _ _ eq) on A ⟨a,ha⟩ Gμ b χ hb
#print axioms ambient_necessary
theorem reverse_standard :
 ∃ T:Set (P×P),AETile (Measure.addHaar : Measure (P×P)) T ∧
 ¬ IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar T) := by
 obtain ⟨_,⟨A,na,ht,hn⟩⟩ := verified_haar_witnesses p
 refine ⟨_,ht,?_⟩
 intro h
 obtain ⟨B,hB⟩:=ambient_necessary p _ _ (exp_eq p 15) A na h
 exact hn B hB
#print axioms reverse_standard
end
end BReverse
