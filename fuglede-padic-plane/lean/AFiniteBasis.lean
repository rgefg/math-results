import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
open Finset
open scoped BigOperators
namespace AIndependent.Fug
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
theorem complete_basis (b : J→I→ℂ) (test : J→I→ℂ) (c : ℂ) (hc:c≠0)
    [Nonempty J] (cards : Fintype.card J = Fintype.card I)
    (pair : ∀ j k, (∑ x:I, b j x*test k x) = if j=k then c else 0) :
    ∃ B : Basis J ℂ (I→ℂ), (B : J→(I→ℂ))=b := by
  classical
  have ind : LinearIndependent ℂ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h k
    have vanish : (∑ j:J, a j * (∑ x:I, b j x*test k x)) = 0 := by
      simp_rw [Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hz (x:I) : (∑ j:J, a j*b j x)=0 := by
        have q := congrFun h x
        simpa [Finset.sum_apply,Pi.smul_apply] using q
      simp [hz]
    simpa [pair,mul_ite,hc] using vanish
  have eq : Fintype.card J=Module.finrank ℂ (I→ℂ) := cards.trans (Module.finrank_fintype_fun_eq_card ℂ).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank ind eq,coe_basisOfLinearIndependentOfCardEqFinrank ind eq⟩
#print axioms complete_basis
end AIndependent.Fug
