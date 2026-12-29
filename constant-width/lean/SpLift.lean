import SpAux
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

variable {n k j : ℕ} {A : Set (E n)} {c d : ℝ}

theorem pack_norm (x : Blocks k n j) :
    ‖pack x‖^2 = (∑ i, ‖x.1 i‖^2) + ∑ l, |x.2 l|^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← (idx k n j).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pack,flat,EuclideanSpace.measurableEquiv,PiLp.norm_sq_eq_of_L2]

theorem pack_inner (x : Blocks k n j) (v : Fin k → E n) :
    ⟪pack x, pack (v,(0:Fin j → ℝ))⟫ = ∑ i, ⟪x.1 i,v i⟫ := by
  have h := pack_sq x (v,(0:Fin j → ℝ))
  rw [norm_sub_sq_real,pack_norm,pack_norm] at h
  simp only [Pi.zero_apply,abs_zero,show (0:ℝ)^2=0 by norm_num,sum_const_zero,add_zero,
    sub_zero,norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at h
  linarith

def STest (c : ℝ) (A : Set (E n)) (k j : ℕ) : Set (Blocks k n j) :=
  {x | ‖pack x‖ ≤ √(k:ℝ) ∧
    ∀ v : Fin k → E n, (∀ i, v i ∈ A) → c * √(k:ℝ) * ‖pack x‖ ≤ ∑ i, ⟪x.1 i, v i⟫}

theorem sector_compact (c : ℝ) (A : Set (E n)) : IsCompact (Sector c A) := by
  have he : Sector c A = Metric.closedBall (0:E n) 1 ∩
      ⋂ z ∈ A, {x | c * ‖x‖ ≤ ⟪x,z⟫} := by
    ext
    simp [Sector,Metric.mem_closedBall,dist_eq_norm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun z => isClosed_iInter
    fun _ => isClosed_le (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const))

theorem sp_lift (full : SpComplete) (hn : 0<n) (hk : 0<k) (j : ℕ)
    (hd : 0≤d) (hd' : d<1) (hA : Acute d A) :
    ∃ L : Set (E (k*n+j)), Acute d L ∧
      pack ⁻¹' (√(k:ℝ) • Sector c L) ⊆ STest c A k j := by
  obtain ⟨_,⟨o,ho⟩,hu,hpair,_⟩ := hA
  let r := √(k:ℝ)
  have hr : 0<r := by unfold r;positivity
  have hr2 : r^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  let f (v : Fin k → E n) := r⁻¹ • pack (v,(0:Fin j → ℝ))
  let S := f '' (Set.univ.pi fun _ : Fin k => A)
  have hs : S.Nonempty := ⟨_,(fun _ => o),fun _ _ => ho,rfl⟩
  have hunit : ∀ x ∈ S, ‖x‖=1 := by
    rintro _ ⟨v,hv,rfl⟩
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_eq_one_iff_eq hr.ne']
    have he (i) := hu (v i) (hv i (Set.mem_univ _))
    have h : ‖pack (v,(0:Fin j → ℝ))‖^2 = r^2 := by
      rw [pack_norm,hr2]
      simp [he]
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h
  have hd2 : ∀ x ∈ S, ∀ y ∈ S, d ≤ ⟪x,y⟫ := by
    rintro _ ⟨u,hx,rfl⟩ _ ⟨v,hy,rfl⟩
    unfold f
    rw [real_inner_smul_left,real_inner_smul_right,pack_inner,
      le_inv_mul_iff₀ hr,le_inv_mul_iff₀ hr,←mul_assoc,←pow_two,hr2]
    simpa using Finset.sum_le_sum (s:=univ) (fun i _ => hpair (u i)
      (hx i (Set.mem_univ i)) (v i) (hy i (Set.mem_univ i)))
  obtain ⟨L,hL,hsl⟩ := full (n:=k*n+j) (by positivity) d hd hd' S hs hunit hd2
  refine ⟨L,hL,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ : ∃ z ∈ Sector c L, r • z = pack x := hx
  constructor
  · rw [←he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz.1
  intro v hv
  have hv' := hz.2 (f v) (hsl ⟨v,fun i _ => hv i,rfl⟩)
  unfold f at hv'
  rw [real_inner_smul_right,le_inv_mul_iff₀ hr] at hv'
  rw [←pack_inner (j:=j),←he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,real_inner_smul_left]
  change c*r*(r*‖z‖) ≤ _
  convert mul_le_mul_of_nonneg_left hv' hr.le using 1
  ring

#print axioms sp_lift
end SL
