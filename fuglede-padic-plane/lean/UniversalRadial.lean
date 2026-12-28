import UniversalCyclotomic
open scoped BigOperators
open Polynomial
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]

theorem PrimChar.pow_nsmul {n:ℕ} [NeZero n] (χ:PrimChar n K) (x:ZMod n) (k:ℕ) :
    χ.eval x ^ k=χ.eval (k•x) := by
  induction k with
  | zero => simp [χ.map_zero]
  | succ k ih => rw [pow_succ,ih,succ_nsmul,χ.map_add]

theorem PrimChar.primitive_at {n:ℕ} [NeZero n] (χ:PrimChar n K) (x:ZMod n) :
    IsPrimitiveRoot (χ.eval x) (addOrderOf x) := by
  constructor
  · rw [χ.pow_nsmul,(addOrderOf_dvd_iff_nsmul_eq_zero).mp (dvd_refl _),χ.map_zero]
  · intro k hk
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply χ.injective
    rw [← χ.pow_nsmul,hk,χ.map_zero]

def cyclicCharSum {n:ℕ} (χ:PrimChar n K) (A:Finset (ZMod n)) (f:ZMod n) : K :=
    ∑ x∈A,χ.eval (x*f)

noncomputable def cyclicMask {n:ℕ} (A:Finset (ZMod n)) : ℚ[X] :=
    ∑ x∈A,monomial x.val (1:ℚ)

theorem cyclicMask_eval {n:ℕ} [NeZero n] (χ:PrimChar n K) (A:Finset (ZMod n)) (f:ZMod n) :
    aeval (χ.eval f) (cyclicMask A)=cyclicCharSum χ A f := by
  classical
  unfold cyclicMask cyclicCharSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [aeval_monomial,map_one,one_mul,χ.pow_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

/-- Equality of additive orders forces equality of Fourier-zero status
of an ordinary finite character sum with integer multiplicities. -/
theorem cyclic_zero_radial {n:ℕ} [NeZero n] (χ:PrimChar n K) (A:Finset (ZMod n)) (f g:ZMod n)
    (he:addOrderOf f=addOrderOf g) :
    cyclicCharSum χ A f=0 ↔ cyclicCharSum χ A g=0 := by
  rw [← cyclicMask_eval,← cyclicMask_eval]
  have H : minpoly ℚ (χ.eval f)=minpoly ℚ (χ.eval g) := by
    rw [← cyclotomic_eq_minpoly_rat (χ.primitive_at f) (addOrderOf_pos f),
      ← cyclotomic_eq_minpoly_rat (χ.primitive_at g) (addOrderOf_pos g),he]
  constructor
  · intro h
    obtain ⟨Q,hQ⟩:=minpoly.dvd ℚ (χ.eval f) h
    rw [hQ,H,map_mul,minpoly.aeval,zero_mul]
  · intro h
    obtain ⟨Q,hQ⟩:=minpoly.dvd ℚ (χ.eval g) h
    rw [hQ,← H,map_mul,minpoly.aeval,zero_mul]

#print axioms cyclic_zero_radial
end UniversalFuglede
