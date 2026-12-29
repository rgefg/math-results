import SpLift
import SpAPanel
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

def strip (c : ℝ) (A : Set (E n)) (a : Digits k) (i : Fin k) :=
  Panel c A (sr n (a.1 i)) (tr n (a.1 i) (a.2 i))
def cell (c : ℝ) (A : Set (E n)) (j : ℕ) (a : Digits k) : Set (Blocks k n j) :=
  (Set.univ.pi (strip c A a)) ×ˢ tailBox k j
def allowed (k n : ℕ) := (Choice k n).filter fun a =>
    ((∑ i, sr n (a.1 i)) ≤ k*(1+1/(n:ℝ)^2)) ∧
    ((∑ i, tr n (a.1 i) (a.2 i)) ≤ k*(1/(n:ℝ)^2))

theorem sp_bins (digits : DigitBound) (hn : 0<n) (hk : 0<k) (hA : Acute d A)
    (hc : 0≤c) : STest c A k j ⊆ ⋃ a ∈ allowed k n, cell c A j a := by
  intro x hx
  have hm (i : Fin k) : ∃ y ∈ A, ∀ z ∈ A, ⟪x.1 i,y⟫ ≤ ⟪x.1 i,z⟫ := by
    obtain ⟨y,hy,hmin⟩ := hA.1.exists_isMinOn hA.2.1
      (f:=fun z => ⟪x.1 i,z⟫) (continuous_const.inner continuous_id).continuousOn
    exact ⟨y,hy,fun z hz => hmin hz⟩
  choose v hv hleast using hm
  let s i := ‖x.1 i‖^2
  let t i := c*‖x.1 i‖ - ⟪x.1 i,v i⟫
  have hs (i) : 0≤s i := sq_nonneg _
  have ht (i) : 0≤t i + s i + 1 := by
    have h := real_inner_le_norm (x.1 i) (v i)
    rw [hA.2.2.1 _ (hv i),mul_one] at h
    unfold t s
    nlinarith [mul_nonneg hc (norm_nonneg (x.1 i)),sq_nonneg (‖x.1 i‖-1)]
  have hsum : ∑ i, s i ≤ ‖pack x‖^2 := by
    rw [pack_norm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn2 : ‖pack x‖^2 ≤ (k:ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) hx.1 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have hsq : ∑ i, ‖x.1 i‖ ≤ √(k:ℝ)*‖pack x‖ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
       (fun _ => (1:ℝ)) (fun i => ‖x.1 i‖)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hts : ∑ i, t i ≤ 0 := by
    unfold t
    rw [sum_sub_distrib,←Finset.mul_sum,sub_nonpos]
    refine (mul_le_mul_of_nonneg_left hsq hc).trans ?_
    rw [←mul_assoc];exact hx.2 v hv
  obtain ⟨a,ha,has,hat,has',hat'⟩ := digits hn hk s t hs ht (hsum.trans hn2) hts
  refine Set.mem_iUnion₂.mpr ⟨a,mem_filter.mpr ⟨ha,has',hat'⟩,?_,?_⟩
  · intro i _
    refine ⟨has i,fun z hz => ?_⟩
    have h := hat i
    unfold t at h
    linarith [hleast i z hz]
  · have h (l : Fin j) : |x.2 l| ≤ 2*√(k:ℝ) := by
      have he : |x.2 l|^2 ≤ ∑ i, |x.2 i|^2 :=
        Finset.single_le_sum (f:=fun i => |x.2 i|^2) (fun _ _ => sq_nonneg _) (mem_univ l)
      have h₀ := Finset.sum_nonneg (s:=univ) (fun (i:Fin k) _ => sq_nonneg ‖x.1 i‖)
      rw [pack_norm] at hn2
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),Real.sqrt_nonneg (k:ℝ),abs_nonneg (x.2 l)]
    exact ⟨fun l => (abs_le.mp (h l)).1,fun l => (abs_le.mp (h l)).2⟩

#print axioms sp_bins
