import SLBase
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Pointwise BigOperators Classical
noncomputable section
namespace SL
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {k n j : ℕ}
abbrev Blocks (k n j : ℕ) := (Fin k → E n) × (Fin j → ℝ)
abbrev Idx (k n j : ℕ) := (Fin k × Fin n) ⊕ Fin j
def idx (k n j : ℕ) : Idx k n j ≃ Fin (k*n+j) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def flat (z : Blocks k n j) : Idx k n j → ℝ := Sum.elim (fun p => z.1 p.1 p.2) z.2
def pack (z : Blocks k n j) : E (k*n+j) :=
  (EuclideanSpace.measurableEquiv (Fin (k*n+j))).symm (fun i => flat z ((idx k n j).symm i))

theorem mpFlat : MeasurePreserving (flat (k:=k) (n:=n) (j:=j)) := by
  have hm : Measurable (flat (k:=k) (n:=n) (j:=j)) := by
    apply measurable_pi_iff.mpr
    rintro (⟨i,l⟩|i)
    · exact (measurable_pi_apply l).comp ((EuclideanSpace.measurableEquiv (Fin n)).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
    · exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm,?_⟩
  rw [show (volume : Measure (Idx k n j → ℝ)) = Measure.pi (fun _ => volume) from volume_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let A i := Set.univ.pi (fun l => s (Sum.inl (i,l)))
  let B := Set.univ.pi (fun i => s (Sum.inr i))
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have he : flat ⁻¹' Set.univ.pi s = (Set.univ.pi (fun i => e ⁻¹' A i)) ×ˢ B := by
    ext z
    simp [Set.mem_pi,flat,A,B,Sum.forall,Prod.forall,e]
    intro _; rfl
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,volume_pi,Measure.pi_pi,volume_pi,Measure.pi_pi,
    Fintype.prod_sum_type,Fintype.prod_prod_type]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold e A
  rw [(EuclideanSpace.volume_preserving_measurableEquiv _).measure_preimage
    (MeasurableSet.univ_pi (fun l => hs (Sum.inl (i,l)))).nullMeasurableSet,volume_pi,Measure.pi_pi]

theorem mpPack : MeasurePreserving (pack (k:=k) (n:=n) (j:=j)) := by
  have hh : MeasurePreserving (fun z : Idx k n j → ℝ => fun i => z ((idx k n j).symm i)) := by
    simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft'] using
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (idx k n j))
  exact (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv _)).comp (hh.comp mpFlat)

theorem pack_sq (z w : Blocks k n j) :
    ‖pack z - pack w‖^2 = (∑ i, ‖z.1 i - w.1 i‖^2) + ∑ l, |z.2 l - w.2 l|^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← (idx k n j).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pack,flat,EuclideanSpace.measurableEquiv,PiLp.norm_sq_eq_of_L2]

#print axioms mpPack
end SL
