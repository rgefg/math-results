import BProductTransfer
import UniversalProductBoundary
open Set MeasureTheory UniversalFuglede Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BReverse
variable {n:ℕ} [NeZero n] {D:Type} [AddCommGroup D] [Fintype D]
def chart (phase:D→D→+ZMod n) (j:D) : AddChar D ℂ where
 toFun x := ZMod.stdAddChar (phase j x)
 map_zero_eq_one' := by simp
 map_add_eq_mul' := by intro x y;rw [map_add,AddChar.map_add_eq_mul]
theorem chartEval {phase:D→D→+ZMod n} (symm:∀x y,phase x y=phase y x) (j x:D) :
 chart phase j x=(complexCharacter n).eval (phase x j) := by change (ZMod.stdAddChar (phase j x):ℂ)=_;rw [symm j x];rfl
theorem chartDiff {phase:D→D→+ZMod n} (symm:∀x y,phase x y=phase y x) (j k x:D) :
 chart phase j x*conj (chart phase k x)= (complexCharacter n).eval (phase x (j-k)) := by
 have ej:chart phase j x=chart phase x j:=congrArg (fun z:ZMod n=>(ZMod.stdAddChar z:ℂ)) (symm j x)
 have ek:chart phase k x=chart phase x k:=congrArg (fun z:ZMod n=>(ZMod.stdAddChar z:ℂ)) (symm k x)
 have hn:‖chart phase x k‖=1:=Circle.norm_coe _
 have iv:(chart phase x k)⁻¹=conj (chart phase x k):=RCLike.inv_eq_conj hn
 rw [ej,ek,←iv,←div_eq_mul_inv,←AddChar.map_sub_eq_div];rfl
theorem chartOnto {phase:D→D→+ZMod n} (sep:∀ j k:D,(∀x:D,phase j x=phase k x)→j=k) :
 Function.Surjective (chart phase) := by
 classical
 have inj : Function.Injective (chart phase) := by
    intro j k h;apply sep;intro x
    apply ZMod.injective_stdAddChar
    exact congrArg (fun f:AddChar D ℂ=>f x) h
 letI : Fintype (AddChar D ℂ):=Fintype.ofFinite _
 have sz:=le_antisymm (Fintype.card_le_of_injective _ inj) (AddChar.card_addChar_le D ℂ)
 exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,sz⟩).2
#print axioms chartOnto
end BReverse
