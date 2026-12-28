import UniversalDigitColor
import Mathlib.LinearAlgebra.Dimension.Finite
open scoped BigOperators
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]
variable {n:ℕ}
variable {J:Type*} [AddCommGroup J]

def pairedSum (χ:PrimChar n K) (phase:J→J→+ZMod n) (A:Finset J) (f:J) : K :=
  ∑ x∈A,χ.eval (phase x f)

def PairedOrtho (χ:PrimChar n K) (phase:J→J→+ZMod n) (A C:Finset J) : Prop :=
  ∀ x∈C,∀ y∈C,x≠y→pairedSum χ phase A (x-y)=0

def PairedSpectrum (χ:PrimChar n K) (phase:J→J→+ZMod n) (A C:Finset J) : Prop :=
  A.card=C.card ∧ PairedOrtho χ phase A C

theorem paired_zero_freq (χ:PrimChar n K) (phase:J→J→+ZMod n) (A:Finset J) :
    pairedSum χ phase A 0=A.card := by simp [pairedSum,χ.map_zero]

/-- Cardinality bound for an actual orthogonal family, proved by
linear independence in the vector space of complex-valued functions
on the finite primal set. The proof works over any characteristic-zero
field with the primitive character. -/
theorem paired_ortho_card (χ:PrimChar n K) (phase:J→J→+ZMod n) (A C:Finset J)
    (hA:A.Nonempty) (hC:PairedOrtho χ phase A C) :
    C.card≤A.card := by
  classical
  let V : (↑C:Set J)→((↑A:Set J)→K) := fun f x=>χ.eval (phase x.val f.val)
  have hlin : LinearIndependent K V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 (x:(↑A:Set J)) : ∑ f:(↑C:Set J),c f*χ.eval (phase x.val f.val)=0 := by
      have H:=congrArg (fun v:(↑A:Set J)→K => v x) hc
      simpa [V,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H
    have hz : ∑ x:(↑A:Set J),(∑ f:(↑C:Set J),c f*χ.eval (phase x.val f.val))*
        χ.eval (-phase x.val j.val)=0 := by
      simp only [h0,zero_mul,Finset.sum_const_zero]
    have h1 : ∑ x:(↑A:Set J),(∑ f:(↑C:Set J),c f*χ.eval (phase x.val f.val))*
        χ.eval (-phase x.val j.val)
        = ∑ f:(↑C:Set J),c f*pairedSum χ phase A (f.val-j.val) := by
      simp_rw [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      calc
        _ = ∑ x:(↑A:Set J), c f*χ.eval (phase x.val (f.val-j.val)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [map_sub,sub_eq_add_neg,χ.map_add]
        _ = c f * ∑ x:(↑A:Set J),χ.eval (phase x.val (f.val-j.val)) := by rw [Finset.mul_sum]
        _ = _ := by
          unfold pairedSum
          congr 1
          exact Finset.sum_coe_sort A (fun x:J=>χ.eval (phase x (f.val-j.val)))
    rw [h1,Finset.sum_eq_single j] at hz
    · rw [sub_self,paired_zero_freq] at hz
      exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne')
    · intro f _ hne
      have hh:f.val≠j.val := fun h=>hne (Subtype.ext h)
      rw [hC f.val f.property j.val j.property hh,mul_zero]
    · simp
  have H:=hlin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at H
  change Fintype.card {x // x∈C}≤Fintype.card {x // x∈A} at H
  simpa using H

def cyclicPair (x:ZMod n) : ZMod n→+ZMod n where
  toFun f := x*f
  map_zero' := by simp
  map_add' f g := by simp [mul_add]

theorem cyclic_paired_sum (χ:PrimChar n K) (A:Finset (ZMod n)) (f:ZMod n) :
    pairedSum χ cyclicPair A f=cyclicCharSum χ A f := rfl

#print axioms paired_ortho_card
end UniversalFuglede
