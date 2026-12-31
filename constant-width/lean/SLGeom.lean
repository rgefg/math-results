import SLBase
import Mathlib.MeasureTheory.Measure.Real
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

variable {n : ℕ} {K : Set (E n)}

def band (K : Set (E n)) (r : ℝ) := {x : E n | ∀ y ∈ K, ‖x-y‖ ≤ r}

theorem band_mono (K : Set (E n)) {r s : ℝ} (h : r ≤ s) :
    band K r ⊆ band K s :=
  fun _ hx y hy => (hx y hy).trans h

theorem band_mix {x y : E n} {r s a b : ℝ} (hx : x ∈ band K r) (hy : y ∈ band K s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • x + b • y ∈ band K (a*r+b*s) := by
  intro z hz
  rw [show a • x + b • y - z = a • (x-z) + b • (y-z) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul]]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx z hz) ha) (mul_le_mul_of_nonneg_left (hy z hz) hb)

theorem band_convex (K : Set (E n)) (r : ℝ) : Convex ℝ (band K r) := by
  intro x hx y hy a b ha hb hab
  simpa only [←add_mul,hab,one_mul] using band_mix hx hy ha hb hab

theorem band_compact (hk : K.Nonempty) (r : ℝ) : IsCompact (band K r) := by
  obtain ⟨x,hx⟩ := hk
  apply (isCompact_closedBall x r).of_isClosed_subset
  · have he : band K r = ⋂ y ∈ K, Metric.closedBall y r := by
      ext z
      simp [band,Metric.mem_closedBall,dist_eq_norm]
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  · intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hz x hx

theorem geometry (hn : 0<n) (hK : Body K) :
    K.Nonempty ∧ (∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2) ∧ band K 2 ⊆ K ∧
    (band K (7/4)).Nonempty := by
  obtain ⟨hc,hv,hw⟩ := hK
  have unit_dir {v : E n} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have self_dir {v : E n} (hv : v ≠ 0) : ⟪‖v‖⁻¹ • v,v⟫ = ‖v‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_mul_norm,
      ←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]
  obtain ⟨a,ha,b,hb,hab,_⟩ := hw (EuclideanSpace.single (⟨0,hn⟩ : Fin n) 1)
      (by rw [EuclideanSpace.norm_single,norm_one])
  have hk : K.Nonempty := ⟨a,ha⟩
  have hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2 := by
    intro x hx y hy
    by_cases h : x - y = 0
    · simp [h]
    obtain ⟨_,_,_,_,_,hxy⟩ := hw _ (unit_dir h)
    exact (self_dir h).symm.trans_le (hxy x hx y hy)
  refine ⟨hk,hd,?_,?_⟩
  · intro z hz
    obtain ⟨v,hv',hm⟩ := exists_norm_eq_iInf_of_complete_convex hk hc.isComplete hv z
    by_cases h : z-v = 0
    · rwa [sub_eq_zero.mp h]
    let e := ‖z-v‖⁻¹ • (z-v)
    have he : ‖e‖ = 1 := unit_dir h
    obtain ⟨p,hp,q,hq,hpq,_⟩ := hw e he
    have hl : ⟪e,p-v⟫ ≤ 0 := by
      unfold e; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((norm_eq_iInf_iff_real_inner_le_zero hv hv').mp hm p hp)
    have hi : ⟪e,z-q⟫ ≤ 2 := by
      apply (real_inner_le_norm e (z-q)).trans
      rw [he,one_mul]
      exact hz q hq
    have hdir : ⟪e,z-v⟫ = ‖z-v‖ := self_dir h
    rw [inner_sub_right] at hl hpq hi hdir
    linarith [norm_pos_iff.mpr h]
  · have hab' := real_inner_le_norm (EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ)) (a-b)
    rw [EuclideanSpace.norm_single,norm_one,one_mul,hab] at hab'
    refine ⟨(1/2:ℝ) • (a+b),?_⟩
    intro x hx
    have h := parallelogram_law_with_norm ℝ (a-x) (b-x)
    rw [sub_sub_sub_cancel_right,sub_add_sub_comm,←two_smul ℝ] at h
    rw [show (1/2:ℝ) • (a+b)-x = (1/2:ℝ) • (a+b-(2:ℝ) • x) by
      rw [smul_sub,smul_smul];norm_num,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith [norm_nonneg (a-b),norm_nonneg (a-x),norm_nonneg (b-x),hd a ha x hx,hd b hb x hx]
