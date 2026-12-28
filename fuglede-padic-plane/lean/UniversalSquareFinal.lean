import UniversalSquareSpectra
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

/-- The all-prime spectral non-tile in the square group of modulus p^38.
The spectrum and tiling obstruction are actual complex characters and
unrestricted finite translational tilings in the square. -/
theorem universal_square_ST :
    ∃ A B:Finset (SquareG p (p^34)), A.card=p^34*p^3 ∧ A.Nonempty ∧
      SquareSpectrum p (p^34) (complexCharacter (p^4*p^34)) A B ∧
      ∀ C:Finset (SquareG p (p^34)),¬SquareTilePair p (p^34) A C := by
  obtain ⟨A,B,ha,_,hne,hs,hn⟩:=uniform_ranktwo_ST_complex p
  obtain ⟨D,hd⟩:=square_spectrum_lift p (p^34) (complexCharacter (p^4*p^34)) A B hs
  refine ⟨squareSet p (p^34) A,D,?_,?_,hd,?_⟩
  · rw [squareSet_card,ha]
  · apply Finset.card_pos.mp
    rw [squareSet_card]
    exact Finset.card_pos.mpr hne
  · intro C hc
    obtain ⟨E,he⟩:=square_tile_restrict p (p^34) A C hc
    exact hn E he

/-- The all-prime tile without spectrum in the square group p^19,
with genuine complex Fourier non-spectrality and actual tiling. -/
theorem universal_square_TS :
    ∃ A C:Finset (SquareG p (p^15)), A.card=p^15*p^4 ∧ A.Nonempty ∧
      SquareTilePair p (p^15) A C ∧
      ∀ B:Finset (SquareG p (p^15)),¬SquareSpectrum p (p^15)
        (complexCharacter (p^4*p^15)) A B := by
  obtain ⟨A,C,ha,hne,ht,hn⟩:=universal_ranktwo_TS_complex p
  refine ⟨squareSet p (p^15) A,squareComp p (p^15) C,?_,?_,square_tile_lift p (p^15) A C ht,?_⟩
  · rw [squareSet_card,ha]
  · apply Finset.card_pos.mp
    rw [squareSet_card]
    exact Finset.card_pos.mpr hne
  · intro B hb
    obtain ⟨D,hd⟩:=square_spectrum_restrict p (p^15) (complexCharacter (p^4*p^15)) A B hne hb
    exact hn D hd

/-- For each prime, both implications fail in rank-two square p-groups,
with independently chosen exponents 38 and 19. -/
theorem universal_square_both :
    (∃ A B:Finset (SquareG p (p^34)), A.Nonempty ∧
      SquareSpectrum p (p^34) (complexCharacter (p^4*p^34)) A B ∧
      ∀ C:Finset (SquareG p (p^34)),¬SquareTilePair p (p^34) A C) ∧
    (∃ A C:Finset (SquareG p (p^15)), A.Nonempty ∧
      SquareTilePair p (p^15) A C ∧
      ∀ B:Finset (SquareG p (p^15)),¬SquareSpectrum p (p^15)
        (complexCharacter (p^4*p^15)) A B) := by
  obtain ⟨A,B,_,ha,hs,hn⟩:=universal_square_ST p
  obtain ⟨D,C,_,hd,ht,hns⟩:=universal_square_TS p
  exact ⟨⟨A,B,ha,hs,hn⟩,⟨D,C,hd,ht,hns⟩⟩

#print axioms universal_square_ST
#print axioms universal_square_TS
#print axioms universal_square_both
end UniversalFuglede
