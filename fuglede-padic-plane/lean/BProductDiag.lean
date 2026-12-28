import BProductTransfer
open Set MeasureTheory Topology UniversalFuglede Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace BReverse
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
def diag (j:SquareG p L) : AddChar (ProductSquareG p L) ℂ where
 toFun x := four j (x.1+x.2)
 map_zero_eq_one' := by change four j (0+0)=1;simp
 map_add_eq_mul' := by intro x y;change four j ((x.1+y.1)+(x.2+y.2))=_;rw [show (x.1+y.1)+(x.2+y.2)=(x.1+x.2)+(y.1+y.2) by abel,AddChar.map_add_eq_mul]
theorem diagNorm (j:SquareG p L) (x:ProductSquareG p L) : ‖diag p L j x‖=1 := Circle.norm_coe _
theorem diagGram (A C:Finset (SquareG p L)) (ht:SquareTilePair p L A C)
  (j k:SquareG p L) (ne:j≠k): ∑ x∈A.product C,diag p L k x*conj (diag p L j x)=0 := by
  have step (x:ProductSquareG p L) : diag p L k x*conj (diag p L j x)=
   (complexCharacter (p^4*L)).eval (productPhase p L x (k-j,k-j)) := by
     change four k (x.1+x.2)*conj (four j (x.1+x.2))=_
     rw [fourDiff]
     change (complexCharacter (p^4*L)).eval (squarePhase p L (x.1+x.2) (k-j))=_
     rw [square_phase_add];rfl
  simp_rw [step]
  change productCharSum p L _ (A.product C) (k-j,k-j)=0
  rw [tiling_diag_sum p L _ A C ht]
  exact square_full_sum_zero p L _ _ (sub_ne_zero.mpr ne.symm)
#print axioms diagGram
end BReverse
