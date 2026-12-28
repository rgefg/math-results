import UniversalST
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace UniversalFuglede

/-- The genuine standard complex Fourier character, not an assumed character. -/
noncomputable def complexCharacter (n : ℕ) [NeZero n] : PrimChar n ℂ where
  eval := ZMod.stdAddChar
  map_zero := ZMod.stdAddChar.map_zero_eq_one
  map_add := ZMod.stdAddChar.map_add_eq_mul
  injective := ZMod.injective_stdAddChar

theorem complexCharacter_exp (n : ℕ) [NeZero n] (x : ZMod n) :
    (complexCharacter n).eval x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x.val / n) := by
  simpa [complexCharacter,ZMod.stdAddChar_apply] using ZMod.toCircle_apply x

variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- For every prime p there is a finite two-generator p-group and a genuine
complex-Fourier spectral set which has no translational tiling complement.
All sets, frequency differences and bijective tiling sums are actual
finite-group objects. -/
theorem universal_ranktwo_ST_complex :
    ∃ k : ℕ, let L := p^k
      ∃ A B : Finset (G p L),
        A.card=L*p^3 ∧ B.card=L*p^3 ∧ A.Nonempty ∧
        CharSpectrumG p L (complexCharacter (p^4*L)) A B ∧
        ∀ C : Finset (G p L), ¬ STTilePairG p L A C := by
  obtain ⟨k,A,B,hA,hB,hS,hT⟩ := universal_ranktwo_ST p
  have hpos : A.Nonempty := by
    apply Finset.card_pos.mp
    rw [hA]
    exact Nat.mul_pos (Nat.pow_pos (Fact.out : p.Prime).pos) (Nat.pow_pos (Fact.out : p.Prime).pos)
  exact ⟨k,A,B,hA,hB,hpos,hS ℂ (complexCharacter (p^4*p^k)),hT⟩

#print axioms complexCharacter_exp
#print axioms universal_ranktwo_ST_complex
end UniversalFuglede
