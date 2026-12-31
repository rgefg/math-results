import SpBound
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Abel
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


def sVolumes (d c : ℝ) (n : ℕ) : Set ℝ :=
   {v | ∃ A : Set (E n), Acute d A ∧ v = volume.real (Sector c A)}
def sMin (d c : ℝ) (n : ℕ) : ℝ := sInf (sVolumes d c n)
variable {n : ℕ} {c d : ℝ}

theorem sbdd (d c : ℝ) (n : ℕ) : (0:ℝ) ∈ lowerBounds (sVolumes d c n) := by
  rintro _ ⟨_,_,rfl⟩
  exact measureReal_nonneg

theorem snonempty (full : SpComplete) (hn : 0<n) (hd : 0≤d) (hd' : d<1) (c:ℝ) :
    (sVolumes d c n).Nonempty := by
  let e := EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ)
  have he : ‖e‖=1 := by unfold e; rw [EuclideanSpace.norm_single,norm_one]
  obtain ⟨A,hA,_⟩ := full hn d hd hd' {e} (Set.singleton_nonempty _)
    (by simpa using he)
    (by
      intro x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx,hy,real_inner_self_eq_norm_sq,he,one_pow]
      exact hd'.le)
  exact ⟨_,A,hA,rfl⟩

theorem sphereTransfer (full : SpComplete) (bm : BM) (panel : SpBM) (digits : DigitBound)
    (growth : Growth) (center : SpCenter) (count : Count) (lim : SpLimit)
    (hd : 0≤d) (hd' : d<1) (hc : 0≤c) (hcd : c≤d) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => (sMin d c n / ballVol n) ^ (1/(n:ℝ))) atTop (nhds r) := by
  obtain ⟨C,hC,h⟩ := stest_vol bm panel digits growth center count hd hd' hc hcd
  refine lim (sMin d c) (fun n hn => le_csInf (snonempty full hn hd hd' c) (sbdd d c n))
    ⟨C,hC,?_⟩
  intro n k j hn hk hj
  let F := fun v : ℝ => (C*n^6*v)^k * (4*√(k:ℝ))^j
  have hf : Continuous F := by unfold F; fun_prop
  let s := {v : ℝ | (√(k:ℝ))^(k*n+j) * sMin d c (k*n+j) ≤ F v}
  have hclosed : IsClosed s := isClosed_le continuous_const hf
  have hsub : sVolumes d c n ⊆ s := by
    rintro _ ⟨K,hK,rfl⟩
    obtain ⟨L,hL,hs⟩ := sp_lift (c:=c) full hn hk j hd hd' hK
    have hmin : sMin d c (k*n+j) ≤ volume.real (Sector c L) :=
      csInf_le ⟨0,sbdd _ _ _⟩ ⟨L,hL,rfl⟩
    have h' := h hn hk K hK _ hs
    have he := mpPack (k:=k) (n:=n) (j:=j) |>.measure_preimage
      ((sector_compact c L).smul (√(k:ℝ))).measurableSet.nullMeasurableSet
    rw [Measure.real_def,he,← Measure.real_def,vol_smul _ (Real.sqrt_nonneg _)] at h'
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans h'
  exact (closure_minimal hsub hclosed) (csInf_mem_closure (snonempty full hn hd hd' c) ⟨0,sbdd d c n⟩)

#print axioms sphereTransfer
end SL
