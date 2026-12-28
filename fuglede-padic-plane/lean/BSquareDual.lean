import AFugBasis
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
open UniversalFuglede Finset
open scoped ComplexConjugate BigOperators
noncomputable section
namespace BReverse
def four {n:ℕ} [NeZero n] (j:ZMod n×ZMod n) : AddChar (ZMod n×ZMod n) ℂ where
  toFun x:=ZMod.stdAddChar (x.1*j.1+x.2*j.2)
  map_zero_eq_one':=by simp
  map_add_eq_mul':=by intro x y;rw [←AddChar.map_add_eq_mul];congr 1;simp only [Prod.fst_add,Prod.snd_add];ring
theorem fourInj {n:ℕ} [NeZero n] : Function.Injective (@four n _) := by
  intro j k e
  have h1:=congrArg (fun c:AddChar (ZMod n×ZMod n) ℂ=>c ((1,0):ZMod n×ZMod n)) e
  have h2:=congrArg (fun c:AddChar (ZMod n×ZMod n) ℂ=>c ((0,1):ZMod n×ZMod n)) e
  apply Prod.ext
  · apply ZMod.injective_stdAddChar;simpa [four] using h1
  · apply ZMod.injective_stdAddChar;simpa [four] using h2
theorem fourOnto {n:ℕ} [NeZero n] : Function.Surjective (@four n _) := by
  classical
  letI : Fintype (AddChar (ZMod n×ZMod n) ℂ) := Fintype.ofFinite _
  have h:=Fintype.card_le_of_injective _ (@fourInj n _)
  have e := le_antisymm h (AddChar.card_addChar_le (ZMod n×ZMod n) ℂ)
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fourInj,e⟩).2
#print axioms fourOnto
end BReverse
