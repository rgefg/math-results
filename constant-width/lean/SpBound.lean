import SpBins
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

theorem cell_lt (a : Digits k) (j : ℕ) :
    volume (cell c A j a) < ⊤ := by
  unfold cell tailBox
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_pi,Measure.pi_pi,Real.volume_Icc_pi]
  exact ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun i _ =>
    (panelCompact _ _ _ _).measure_lt_top)) (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))

abbrev largePanel (c : ℝ) (A : Set (E n)) :=
  Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2)

theorem cell_vol (bm : BM) (panel : SpBM) (hn : 0<n) (hk : 0<k) (hA : Acute d A)
    (hc : 0≤c) {a : Digits k} (ha : a ∈ allowed k n) (j : ℕ) :
    volume.real (cell c A j a) ≤ (volume.real (largePanel c A))^k * (4*√(k:ℝ))^j := by
  have ht : volume.real (tailBox k j) = (4*√(k:ℝ))^j := by
    unfold tailBox
    rw [Measure.real_def,Real.volume_Icc_pi_toReal (by intro i;dsimp;linarith [Real.sqrt_nonneg (k:ℝ)])]
    simp [show 2 * √(k:ℝ) - -(2 * √(k:ℝ)) = 4 * √(k:ℝ) by ring]
  unfold cell
  rw [Measure.volume_eq_prod,measureReal_prod_prod,ht]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Measure.real_def,volume_pi,Measure.pi_pi, ENNReal.toReal_prod]
  obtain ⟨hs,ht'⟩ := (Finset.mem_filter.mp ha).2
  exact panel bm hn hk c hc A hA.2.1 _ _ hs ht'

theorem allow_count (count : Count) :
    ∃ D : ℝ, 0<D ∧ ∀ n k : ℕ, 0<n → 0<k → ((allowed k n).card:ℝ) ≤ (D*n^6)^k := by
  obtain ⟨C,hC,h⟩ := count
  refine ⟨(2*C)^2,by positivity,?_⟩
  intro n k hn hk
  have hh := h k (2*n^2) hk (by positivity)
  have hsub : (allowed k n).card ≤ (Choice k n).card := Finset.card_filter_le _ _
  erw [Finset.card_product] at hsub
  refine (Nat.cast_le.mpr hsub).trans ?_
  rw [Nat.cast_mul]
  refine (mul_self_le_mul_self (by positivity) hh).trans ?_
  rw [←mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply pow_le_pow_left₀ (by positivity)
  have hnn : (1:ℝ)≤n := by exact_mod_cast hn
  calc
    _ = (2*C)^2 * (n:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnn (by decide : 4≤6)) (by positivity)

theorem stest_vol (bm : BM) (panel : SpBM) (digits : DigitBound) (growth : Growth)
    (center : SpCenter) (count : Count) (hd : 0≤d) (hd' : d<1) (hc : 0≤c) (hcd : c≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {n k j : ℕ}, 0<n → 0<k → ∀ A : Set (E n), Acute d A →
      ∀ S : Set (Blocks k n j), S ⊆ STest c A k j →
      volume.real S ≤ (C*n^6*volume.real (Sector c A))^k * (4*√(k:ℝ))^j := by
  obtain ⟨D,hD,hh⟩ := allow_count count
  obtain ⟨G,hG,hg⟩ := growth center d c hd hd' hc hcd
  refine ⟨D*G,by positivity,?_⟩
  intro n k j hn hk A hA S hs
  have hf : volume (⋃ a ∈ allowed k n, cell c A j a) ≠ ⊤ :=
    (measure_biUnion_lt_top (μ:=volume) (f:=cell c A j) (allowed k n).finite_toSet
      (fun a _ => cell_lt _ _)).ne
  refine (measureReal_mono (hs.trans (sp_bins digits hn hk hA hc)) hf).trans ?_
  refine (measureReal_biUnion_finset_le _ (cell c A j)).trans ?_
  refine (Finset.sum_le_sum (fun a ha => cell_vol bm panel hn hk hA hc ha j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hv : 0 ≤ volume.real (largePanel c A) := measureReal_nonneg
  refine (mul_le_mul (hh n k hn hk) (pow_le_pow_left₀ hv (hg hn A hA) k)
    (pow_nonneg hv _) (by positivity)).trans ?_
  rw [←mul_pow]
  exact le_of_eq (by ring)

#print axioms stest_vol
end SL
