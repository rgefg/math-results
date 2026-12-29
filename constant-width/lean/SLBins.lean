import SLBand
import SLFlat
import SLCounts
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

def rad (n a : ℕ) := (a+1:ℝ)/n
def tailBox (k j : ℕ) : Set (Fin j → ℝ) :=
    Set.Icc (fun _ => -(2 * √(k:ℝ))) (fun _ => 2 * √(k:ℝ))
def box (K : Set (E n)) (j : ℕ) (a : Fin k → ℕ) : Set (Blocks k n j) :=
    (Set.univ.pi fun i => band K (rad n (a i))) ×ˢ tailBox k j
def test (K : Set (E n)) (k j : ℕ) : Set (Blocks k n j) :=
    {x | ∀ v : Fin k → E n, (∀ i, v i ∈ K) → ‖pack x - pack (v,(0:Fin j → ℝ))‖ ≤ 2 * √(k:ℝ)}

theorem sum_rad (hn : 0<n) {a : Fin k → ℕ} (ha : a ∈ lists k n) :
    ∑ i, rad n (a i) ≤ k*(2+1/(n:ℝ)) := by
  have nh : (0:ℝ)<n := by exact_mod_cast hn
  have h : ∑ i, a i ≤ 2*k*n := (mem_filter.mp ha).2
  have h' : (∑ i, (a i:ℝ)) ≤ 2*k*n := by exact_mod_cast h
  simp only [rad,←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [div_le_iff₀ nh]
  apply le_trans (add_le_add_right h' (k:ℝ))
  field_simp
  <;> nlinarith

theorem bins (hn : 0<n) (hK : Body K) :
    test K k j ⊆ ⋃ a ∈ lists k n, box K j a := by
  intro x hx
  have nh : (0:ℝ)<n := by exact_mod_cast hn
  have hk := (geometry hn hK).1
  have hm (i : Fin k) : ∃ y ∈ K, ∀ z ∈ K, ‖x.1 i - z‖ ≤ ‖x.1 i-y‖ := by
    obtain ⟨y,hy,hmax⟩ := hK.1.exists_isMaxOn hk
      (f:=fun z => ‖x.1 i-z‖) (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨y,hy,fun z hz => hmax hz⟩
  choose v hv hfar using hm
  let r i := ‖x.1 i - v i‖
  have hr (i) : 0 ≤ r i := norm_nonneg _
  have hs : (∑ i, (r i)^2) + (∑ l, |x.2 l|^2) ≤ 4*(k:ℝ) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hx v hv) 2
    rw [pack_sq,mul_pow,Real.sq_sqrt (by positivity)] at h
    simpa only [r,Pi.zero_apply,sub_zero,show (2:ℝ)^2=4 by norm_num] using h
  have h1 : ∑ i, r i ≤ 2*(k:ℝ) := by
    have h₀ := Finset.sum_nonneg (s:=univ) (fun (l:Fin j) _ => sq_nonneg |x.2 l|)
    have h₂ : ∑ i, (4*r i-4) ≤ ∑ i, r i^2 :=
      Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (r i-2)])
    simp only [sum_sub_distrib,←Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
    linarith
  let a (i : Fin k) := ⌊(n:ℝ)*r i⌋₊
  have ha : ∑ i, a i ≤ 2*k*n := by
    have h : ∑ i, (a i:ℝ) ≤ 2*k*n := by
      refine le_trans (Finset.sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg nh.le (hr i)))) ?_
      rw [←Finset.mul_sum]
      nlinarith
    exact_mod_cast h
  have hmem : a ∈ lists k n := by
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)),ha⟩
    exact (Finset.single_le_sum (f:=a) (fun i _ => Nat.zero_le _) (mem_univ i)).trans ha
  apply Set.mem_iUnion₂.mpr
  refine ⟨a,hmem,?_,?_⟩
  · intro i _ z hz
    exact (hfar i z hz).trans ((le_div_iff₀ nh).mpr
      (by rw [mul_comm];exact (Nat.lt_floor_add_one ((n:ℝ)*r i)).le))
  · have ht (l: Fin j) : |x.2 l| ≤ 2*√(k:ℝ) := by
      have h₂ : |x.2 l|^2 ≤ ∑ i, |x.2 i|^2 :=
        Finset.single_le_sum (f:=fun i => |x.2 i|^2) (fun _ _ => sq_nonneg _) (mem_univ l)
      have h₀ := Finset.sum_nonneg (s:=univ) (fun (i:Fin k) _ => sq_nonneg (r i))
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),Real.sqrt_nonneg (k:ℝ),abs_nonneg (x.2 l)]
    exact ⟨fun l => (abs_le.mp (ht l)).1,fun l => (abs_le.mp (ht l)).2⟩

theorem box_compact (hk : K.Nonempty) (a : Fin k → ℕ) (j : ℕ) :
    IsCompact (box K j a) :=
  (isCompact_univ_pi (fun i => band_compact hk (rad n (a i)))).prod isCompact_Icc

theorem box_vol (bm : BM) (hn : 0<n) (hk : 0<k) (hK : Body K)
    {a : Fin k → ℕ} (ha : a ∈ lists k n) (j : ℕ) :
    volume.real (box K j a) ≤ (exp 4 * volume.real K)^k * (4*√(k:ℝ))^j := by
  have ht : volume.real (tailBox k j) = (4*√(k:ℝ))^j := by
    unfold tailBox
    rw [Measure.real_def,Real.volume_Icc_pi_toReal (by intro i;dsimp;linarith [Real.sqrt_nonneg (k:ℝ)])]
    simp [show 2 * √(k:ℝ) - -(2 * √(k:ℝ)) = 4 * √(k:ℝ) by ring]
  unfold box
  rw [Measure.volume_eq_prod,measureReal_prod_prod,ht]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Measure.real_def,volume_pi,Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_volume bm hn hk hK _ (sum_rad hn ha)

theorem box_lt (hK : K.Nonempty) (j : ℕ) (a : Fin k → ℕ) : volume (box K j a) < ⊤ := by
  unfold box tailBox
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_pi,Measure.pi_pi,Real.volume_Icc_pi]
  exact ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun i _ => (band_compact hK _).measure_lt_top))
    (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))

theorem test_vol (bm : BM) (hn : 0<n) (hk : 0<k) (hK : Body K)
    {C:ℝ} (hc : ((lists k n).card:ℝ) ≤ (C*n)^k)
    {S : Set (Blocks k n j)} (h : S ⊆ test K k j) :
    volume.real S ≤ (C*exp 4*n*volume.real K)^k * (4*√(k:ℝ))^j := by
  have hf : volume (⋃ a ∈ lists k n, box K j a) ≠ ⊤ :=
    (measure_biUnion_lt_top (μ:=volume) (f:=box K j) (lists k n).finite_toSet
      (fun a _ => box_lt (geometry hn hK).1 j a)).ne
  refine (measureReal_mono (h.trans (bins hn hK)) hf).trans ?_
  refine (measureReal_biUnion_finset_le _ (box K j)).trans ?_
  refine (Finset.sum_le_sum (fun a ha => box_vol bm hn hk hK ha j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hv : 0 ≤ volume.real K := measureReal_nonneg
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  apply le_of_eq
  rw [←mul_assoc,←mul_pow]
  ring

#print axioms test_vol
end SL
