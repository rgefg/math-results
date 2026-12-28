import AHaar
import UniversalSquareFinal
namespace AIndependent.Fug
open MeasureTheory UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

theorem digit_tile (L:ℕ) [NeZero L] (A:Finset (SquareG p L)) :
  Tile (↑A : Set (SquareG p L)) ↔ ∃ C:Finset (SquareG p L), SquareTilePair p L A C := by
  classical
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T.toFinset,?_⟩
    unfold SquareTilePair
    rw [Set.coe_toFinset]
    exact (witness_iff (↑A:Set (SquareG p L)) T).mp h
  · rintro ⟨C,h⟩
    exact ⟨(↑C:Set (SquareG p L)),(witness_iff (↑A:Set (SquareG p L)) (↑C:Set (SquareG p L))).mpr h⟩

abbrev DigitMod (m:ℕ) := p^4*p^m
theorem exp_eq (m:ℕ) : DigitMod p m=p^(4+m) := (pow_add _ _ _).symm
local notation "P" => ℚ_[p]
/-- From the repository's exact finite witnesses to actual Haar a.e. tiling or nontiling of their p-adic digit sets. Spectrality in this result is explicitly *finite*, not a claim about Hilbert-space completeness in the p-adic plane. -/
theorem verified_haar_witnesses [MeasurableSpace (P×P)] [BorelSpace (P×P)] :
  (∃ A B:Finset (SquareG p (p^34)), A.Nonempty ∧
    SquareSpectrum p (p^34) (complexCharacter (DigitMod p 34)) A B ∧
    ¬AETile (Measure.addHaar : Measure (P×P)) (digitSet p (4+34) (DigitMod p 34) (exp_eq p 34) A)) ∧
  (∃ A:Finset (SquareG p (p^15)), A.Nonempty ∧
    AETile (Measure.addHaar : Measure (P×P)) (digitSet p (4+15) (DigitMod p 15) (exp_eq p 15) A) ∧
    ∀ B:Finset (SquareG p (p^15)),¬SquareSpectrum p (p^15) (complexCharacter (DigitMod p 15)) A B) := by
  obtain ⟨⟨A,B,ha,hb,hn⟩,⟨D,C,hd,ht,ns⟩⟩ := universal_square_both p
  constructor
  · refine ⟨A,B,ha,hb,?_⟩
    intro h
    obtain ⟨C, hc⟩ := (digit_tile p _ A).mp ((standard_haar_tiling p _ _ _ _).mp h)
    exact hn C hc
  · refine ⟨D,hd,?_,ns⟩
    exact (standard_haar_tiling p _ _ _ _).mpr ((digit_tile p _ D).mpr ⟨C,ht⟩)
#print axioms verified_haar_witnesses
#check verified_haar_witnesses
end AIndependent.Fug
