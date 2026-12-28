import ASquareSector
import AHaar
open Set MeasureTheory UniversalFuglede
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime]
local notation "I" => ℤ_[p]
def aligned (q n:ℕ) (eq:q=p^n) : I×I →+ (ZMod q × ZMod q) := by
  subst q;exact padicPair p n
theorem aligned_onto (q n:ℕ) (eq:q=p^n) : Function.Surjective (aligned p q n eq) := by subst q;exact source_onto p n
theorem aligned_open (q n:ℕ) (eq:q=p^n) (S:Set (ZMod q×ZMod q)) : IsOpen ((aligned p q n eq) ⁻¹' S) := by subst q;exact res_open p n S
variable [MeasurableSpace (ℤ_[p] × ℤ_[p])] [BorelSpace (ℤ_[p] × ℤ_[p])]
/-- Normalized Haar measure on the actual pulled-back integer-plane digit set. -/
abbrev normalizedDigits (S:Set (I×I)) : Measure (I×I) :=
 let ρ:Measure (I×I):=Measure.addHaar; ((((ρ S).toNNReal)⁻¹ • ρ).restrict S)
theorem padic_positive (L n:ℕ) [NeZero L] (eq:p^4*L=p^n)
 (A B:Finset (SquareG p L)) (hA:A.Nonempty) (σ:SquareSpectrum p L (complexCharacter (p^4*L)) A B) :
 (∃ (J:Type) (χ:J→Char (I×I)) (b:HilbertBasis J ℂ (Lp ℂ 2 (normalizedDigits p ((aligned p (p^4*L) n eq) ⁻¹' (↑A:Set _))))),
   ∀ j,b j=toL2 _ (χ j)) := by
  classical
  let r:=aligned p (p^4*L) n eq
  let S:=r ⁻¹' (↑A:Set _)
  let ρ : Measure (I×I) := Measure.addHaar
  have op : IsOpen S := aligned_open p _ _ _ _
  have on := aligned_onto p (p^4*L) n eq
  obtain ⟨a,ha⟩:=hA
  obtain ⟨x,hx⟩:=on a
  have sNe : S.Nonempty := ⟨x,by change r x∈A;rw [show r x=a from hx];exact ha⟩
  have nz : ρ S ≠ 0 := op.measure_ne_zero ρ sNe
  have fin : ρ S≠⊤ := measure_ne_top _ _
  let μ := ((ρ S).toNNReal)⁻¹ • ρ
  letI : IsProbabilityMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; change ↑(((ρ S).toNNReal)⁻¹) * ρ S=1;rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨nz,fin⟩),ENNReal.coe_toNNReal fin];exact ENNReal.inv_mul_cancel nz fin⟩
  letI : (μ.restrict S).WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top (measure_ne_top μ S)
  exact square_positive_lift p L r (aligned_open p _ _ _) (pair_separates p) on A B ⟨a,ha⟩ σ μ
#print axioms padic_positive
end
end AIndependent.Fug.Analysis
