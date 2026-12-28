import AOpenEmbeddingHaar
import Mathlib.Topology.MetricSpace.Ultra.Basic
open Set MeasureTheory Topology UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
theorem pair_open_embedding : IsOpenEmbedding (embedPair p) := by
 have O: IsOpen {x:P | ‖x‖ ≤ 1} := by
   simpa [Metric.closedBall,dist_zero_right] using (IsUltrametricDist.isOpen_closedBall (0:P) (one_ne_zero: (1:ℝ) ≠ 0))
 exact O.isOpenEmbedding_subtypeVal.prodMap O.isOpenEmbedding_subtypeVal
/-- Standard spectrality: actual Hilbert basis, each basis function agrees almost
everywhere with an actual continuous unitary character of the ENTIRE ambient group. -/
def IsL2Spectral (G:Type) [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] (μ:Measure G) :=
 ∃ (J:Type) (χ:J→Char G) (b:HilbertBasis J ℂ (Lp ℂ 2 μ)), ∀ i, b i =ᵐ[μ] (χ i).val
/-- The ambient restriction is normalized as a probability measure so its
unit-modulus restricted characters have precisely unit norm. -/
def normalizedRestriction {G:Type} [MeasurableSpace G] (ρ:Measure G) (T:Set G) : Measure G :=
 (((ρ T).toNNReal)⁻¹ • ρ).restrict T
variable [MeasurableSpace (ℚ_[p] × ℚ_[p])] [BorelSpace (ℚ_[p] × ℚ_[p])]
theorem aligned_image (q n:ℕ) (eq:q=p^n) (a:Set (ZMod q×ZMod q)) :
 (embedPair p) '' ((aligned p q n eq) ⁻¹' a) = digitSet p n q eq a := by
 subst q;rfl
theorem ambient_positive (L n:ℕ) [NeZero L] (eq:p^4*L=p^n)
 (A B:Finset (SquareG p L)) (hA:A.Nonempty) (σ:SquareSpectrum p L (complexCharacter (p^4*L)) A B) :
 IsL2Spectral (P×P) (normalizedRestriction Measure.addHaar (digitSet p n (p^4*L) eq A)) := by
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
 obtain ⟨J,χ,b,hb⟩:=square_positive_lift p L r (aligned_open p _ _ _) (pair_separates p) on A B ⟨a,ha⟩ σ Gμ
 choose γ hγ using fun i => along_embedding f hf (χ i)
 obtain ⟨b',eb⟩:= lift_basis_by_map f hf.measurableEmbedding.measurable ν b χ hb γ hγ
 have E : Measure.map f ν=normalizedRestriction ρ (digitSet p n (p^4*L) eq A) := by
   rw [←ET];exact map_back f hf Pμ S
 rw [←E]
 exact ⟨J,γ,b',fun i => (eb i) ▸ BoundedContinuousFunction.coeFn_toLp 2 _ ℂ (bounded (γ i))⟩
#print axioms ambient_positive
end
end AIndependent.Fug.Analysis
