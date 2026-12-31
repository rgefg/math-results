import SpBase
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
variable {n : ℕ} {A : Set (E n)} {c : ℝ}

theorem panel_monotone {s t u v : ℝ} (hs : s ≤ u) (ht : t ≤ v) :
    Panel c A s t ⊆ Panel c A u v :=
  fun _ hx => ⟨hx.1.trans hs,fun z hz => (hx.2 z hz).trans (add_le_add_left ht _)⟩

theorem panel_interpolate (hc : 0 ≤ c) {x y : E n} {s t u v a b : ℝ}
    (hx : x ∈ Panel c A s t) (hy : y ∈ Panel c A u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • x + b • y ∈ Panel c A (a*s+b*u) (a*t+b*v) := by
  have h : ‖a • x + b • y‖ ≤ a*‖x‖ + b*‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (mul_le_mul_of_nonneg_left hy.1 hb))
    have hx' := congrArg (fun z => z * (a*‖x‖^2+b*‖y‖^2)) hab
    dsimp only at hx'
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]
  · intro z hz
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply (mul_le_mul_of_nonneg_left h hc).trans
    linarith only [mul_le_mul_of_nonneg_left (hx.2 z hz) ha,
      mul_le_mul_of_nonneg_left (hy.2 z hz) hb]

theorem panel_isConvex (hc : 0 ≤ c) (A : Set (E n)) (s t : ℝ) : Convex ℝ (Panel c A s t) := by
  intro x hx y hy a b ha hb hab
  simpa only [←add_mul,hab,one_mul] using panel_interpolate hc hx hy ha hb hab

theorem panelCompact (c : ℝ) (A : Set (E n)) (s t : ℝ) : IsCompact (Panel c A s t) := by
  apply (isCompact_closedBall (0:E n) (√s)).of_isClosed_subset
  · have he : Panel c A s t = {x : E n | ‖x‖^2 ≤ s} ∩
        ⋂ z ∈ A, {x : E n | c*‖x‖ ≤ ⟪x,z⟫ + t} := by
      ext x
      simp [Panel]
    rw [he]
    apply IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le hx.1

def panelSet (c : ℝ) (A : Set (E n)) (z : ℝ × ℝ) := Panel c A z.1 z.2
def panelRegion (c : ℝ) (A : Set (E n)) :=
  {z : ℝ × ℝ | 0 < volume.real (panelSet c A z)}

theorem panel_log (bm : BM) (hn : 0<n) (hc : 0 ≤ c) (A : Set (E n)) :
    ConcaveOn ℝ (panelRegion c A) (fun z => log (volume.real (panelSet c A z))) := by
  have q : ∀ r ∈ panelRegion c A, ∀ s ∈ panelRegion c A,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      (volume.real (panelSet c A r))^a * (volume.real (panelSet c A s))^b ≤
        volume.real (panelSet c A (a • r + b • s)) := by
    intro r hr s hs a b ha hb hab
    rcases ha.eq_or_lt with h|ha
    · have hb' : b=1 := by linarith
      simp [←h,hb']
    rcases hb.eq_or_lt with h|hb
    · have ha' : a=1 := by linarith
      simp [←h,ha']
    have ha' : a=1-b := by linarith
    subst a
    exact bm hn _ _ _ (panelCompact _ _ _ _) (panelCompact _ _ _ _)
      (panelCompact _ _ _ _) (panel_isConvex hc _ _ _) (panel_isConvex hc _ _ _)
      (panel_isConvex hc _ _ _) hr hs b hb (by linarith)
      (fun _ hx _ hy => panel_interpolate hc hx hy ha.le hb.le hab)
  have hd : Convex ℝ (panelRegion c A) := by
    intro r hr s hs a b ha hb hab
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hs _))
      (q r hr s hs a b ha hb hab)
  refine ⟨hd,?_⟩
  intro r hr s hs a b ha hb hab
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hs _))
    (q r hr s hs a b ha hb hab)
  rw [Real.log_mul (Real.rpow_pos_of_pos hr a).ne' (Real.rpow_pos_of_pos hs b).ne',
    Real.log_rpow hr, Real.log_rpow hs] at h
  exact h

end SL
