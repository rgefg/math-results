import ADigitIntegrals
open Set MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
/-- Parseval on *one* coset. It even forces finiteness: Nat.card of an infinite type is zero. -/
theorem oneCellCount {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b:HilbertBasis J ℂ V) (δ:V) (S:Set J) (mass:ℂ) (n:ℕ) (massPos:mass≠0)
    (size:mass*n=1) (self:⟪δ,δ⟫_ℂ=mass)
    (coef:∀ j,⟪δ,b j⟫_ℂ * ⟪b j,δ⟫_ℂ = S.indicator (fun _=>mass^2) j) :
    Finite S ∧ Nat.card S=n := by
  classical
  have h:=b.tsum_inner_mul_inner δ δ
  simp_rw [coef] at h
  rw [←tsum_subtype,tsum_const,self,nsmul_eq_mul] at h
  have cn : (Nat.card S:ℂ)=n := by apply mul_right_cancel₀ (pow_ne_zero 2 massPos);linear_combination h - mass*size
  have c : Nat.card S=n := by exact_mod_cast cn
  have pos : n≠0 := by intro he;rw [he,Nat.cast_zero,mul_zero] at size;exact zero_ne_one size
  refine ⟨?_,c⟩
  by_contra ni
  haveI : Infinite S := not_finite_iff_infinite.mp ni
  exact pos (c.symm.trans (Nat.card_eq_zero_of_infinite))
#print axioms oneCellCount
end BReverse
