import SLBins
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

variable {n k j : ℕ} {K : Set (E n)}

def vols (n : ℕ) : Set ℝ := {v | ∃ K : Set (E n), Body K ∧ v = volume.real K}
def vmin (n : ℕ) := sInf (vols n)
theorem below (n : ℕ) : (0:ℝ) ∈ lowerBounds (vols n) := by
  rintro _ ⟨K,_,rfl⟩
  exact measureReal_nonneg

theorem nonempty (complete : Complete) (hn : 0<n) : (vols n).Nonempty := by
  obtain ⟨K,hK,_⟩ := complete hn {0} (Set.singleton_nonempty _) (by simp)
  exact ⟨_,K,hK,rfl⟩

theorem lift (complete : Complete) (hn : 0<n) (hk : 0<k) (j : ℕ) (hK : Body K) :
    ∃ L : Set (E (k*n+j)), Body L ∧
      pack ⁻¹' (√(k:ℝ) • L) ⊆ test K k j := by
  obtain ⟨⟨o,ho⟩,hd,_⟩ := geometry hn hK
  let c := √(k:ℝ)
  have hc : 0<c := by unfold c; positivity
  have hc2 : c^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  let f (u : Fin k → E n) := c⁻¹ • pack (u,(0:Fin j → ℝ))
  let S := f '' (Set.univ.pi fun _ : Fin k => K)
  have hs : S.Nonempty := ⟨_,(fun _ => o),fun _ _ => ho,rfl⟩
  have hd' : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 2 := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    unfold f
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
    apply le_of_sq_le_sq _ (by positivity)
    rw [pack_sq,mul_pow,hc2]
    simp only [sub_self,abs_zero,show (0:ℝ)^2=0 by norm_num,
      sum_const_zero,add_zero]
    refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (hd (u i) (hu i (Set.mem_univ i)) (v i) (hv i (Set.mem_univ i))) 2)).trans ?_
    simp
  obtain ⟨L,hL,hsl⟩ := complete (n:=k*n+j) (by positivity) S hs hd'
  refine ⟨L,hL,?_⟩
  intro x hx v hv
  obtain ⟨z,hz,he⟩ : ∃ z ∈ L, c • z = pack x := hx
  have hr := (geometry (n:=k*n+j) (by positivity) hL).2.1 z hz (f v)
    (hsl ⟨v,fun i _ => hv i,rfl⟩)
  have he' : c • f v = pack (v,(0:Fin j → ℝ)) := smul_inv_smul₀ hc.ne' _
  rw [←he,←he',←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hr hc.le).trans_eq (mul_comm c _)

theorem transfer (complete : Complete) (bm : BM) (count : Count) (lim : Limit) :
  ∃ r : ℝ, Tendsto (fun n : ℕ => (vmin n / ballVol n) ^ (1/(n:ℝ))) atTop (nhds r) := by
  obtain ⟨C,hC,hcount⟩ := count
  refine lim vmin (fun n hn => le_csInf (nonempty complete hn) (below n))
    ⟨C*exp 4,by positivity,?_⟩
  intro n k j hn hk hj
  let F := fun v : ℝ => (C*exp 4*n*v)^k * (4*√(k:ℝ))^j
  have hf : Continuous F := by unfold F; fun_prop
  let s := {v : ℝ | (√(k:ℝ))^(k*n+j) * vmin (k*n+j) ≤ F v}
  have hclosed : IsClosed s := isClosed_le continuous_const hf
  have hsub : vols n ⊆ s := by
    rintro _ ⟨K,hK,rfl⟩
    obtain ⟨L,hL,hs⟩ := lift complete hn hk j hK
    have hmin : vmin (k*n+j) ≤ volume.real L :=
      csInf_le ⟨0,below _⟩ ⟨L,hL,rfl⟩
    have h := test_vol bm hn hk hK (hcount k n hk hn) hs
    have he := mpPack (k:=k) (n:=n) (j:=j) |>.measure_preimage
      (hL.1.smul (√(k:ℝ))).measurableSet.nullMeasurableSet
    rw [Measure.real_def,he,← Measure.real_def,vol_smul _ (Real.sqrt_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans h
  exact (closure_minimal hsub hclosed) (csInf_mem_closure (nonempty complete hn) ⟨0,below n⟩)

#print axioms transfer
end SL
