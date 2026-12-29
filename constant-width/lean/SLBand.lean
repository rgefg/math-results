import SLGeom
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

variable {n k : ℕ} {K : Set (E n)}

theorem vol_smul (s : Set (E n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • s) = r^n * volume.real s := by
  rw [Measure.real_def,Measure.addHaar_smul_of_nonneg _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

theorem band_grow (hn : 0<n) (hK : Body K) :
    volume.real (band K (2+1/n)) ≤ exp 4 * volume.real K := by
  obtain ⟨_,_,h2,o,ho⟩ := geometry hn hK
  have nh : (0:ℝ)<n := by exact_mod_cast hn
  let c : ℝ := 1+4/n
  have hc : 0<c := by unfold c;positivity
  have ht : 0 ≤ c-1 := by unfold c; linarith [show (0:ℝ) ≤ 4/n by positivity]
  let w := (c-1) • o
  have hs : band K (2+1/n) ⊆ (fun x => x+w) ⁻¹' (c • K) := by
    intro x hx
    have hcx : c⁻¹ • (x+w) ∈ band K 2 := by
      intro y hy
      rw [show c⁻¹ • (x+w) - y = c⁻¹ • (x-y+(c-1) • (o-y)) by
        unfold w;rw [smul_sub,sub_smul c 1 y,one_smul,
          show x-y + ((c-1) • o - (c • y-y)) = x + (c-1) • o - c • y by abel,
          smul_sub,inv_smul_smul₀ hc.ne']]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      apply (add_le_add (hx y hy) (mul_le_mul_of_nonneg_left (ho y hy) ht)).trans
      unfold c
      exact le_of_eq (by ring)
    exact ⟨_,h2 hcx,smul_inv_smul₀ hc.ne' _⟩
  have hf : volume ((fun x => x+w) ⁻¹' (c • K)) ≠ ⊤ := by
    rw [measure_preimage_add_right]
    exact (hK.1.smul c).measure_lt_top.ne
  have h := measureReal_mono hs hf
  rw [Measure.real_def (s:=(fun x => x+w) ⁻¹' (c • K)),measure_preimage_add_right,
    ←Measure.real_def,vol_smul _ hc.le] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  calc
    c^n ≤ (exp (4/n))^n := by
      apply pow_le_pow_left₀ hc.le
      unfold c;linarith [Real.add_one_le_exp ((4:ℝ)/n)]
    _ = exp 4 := by rw [←exp_nat_mul,mul_div_cancel₀ _ nh.ne']

def domain (K : Set (E n)) := {r : ℝ | 0 < volume.real (band K r)}
theorem log_bands (bm : BM) (hn : 0<n) (hk : K.Nonempty) :
    ConcaveOn ℝ (domain K) (fun r => log (volume.real (band K r))) := by
  have q : ∀ r ∈ domain K, ∀ s ∈ domain K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      (volume.real (band K r))^a * (volume.real (band K s))^b ≤
        volume.real (band K (a*r+b*s)) := by
    intro r hr s hs a b ha hb hab
    rcases ha.eq_or_lt with h|ha
    · have hb' : b=1 := by linarith
      simp [←h,hb']
    rcases hb.eq_or_lt with h|hb
    · have ha' : a=1 := by linarith
      simp [←h,ha']
    have ha' : a=1-b := by linarith
    subst a
    exact bm hn _ _ _ (band_compact hk _) (band_compact hk _) (band_compact hk _)
      (band_convex _ _) (band_convex _ _) (band_convex _ _) hr hs b hb (by linarith)
      (fun _ hx _ hy => band_mix hx hy ha.le hb.le hab)
  have hd : Convex ℝ (domain K) := by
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

theorem prod_volume (bm : BM) (hn : 0<n) (hk : 0<k) (hK : Body K)
    (r : Fin k → ℝ) (hs : ∑ i, r i ≤ k*(2+1/(n:ℝ))) :
    ∏ i, volume.real (band K (r i)) ≤ (exp 4 * volume.real K)^k := by
  by_cases ht : ∀ i, r i ∈ domain K
  · have kk : (0:ℝ)<k := by exact_mod_cast hk
    let b := ∑ i, (k:ℝ)⁻¹ * r i
    have hb : b ≤ 2+1/n := by
      unfold b
      rw [← Finset.mul_sum,inv_mul_le_iff₀ kk]
      exact hs
    have hp : ∀ i, 0 < volume.real (band K (r i)) := ht
    have hx := log_bands bm hn (geometry hn hK).1
    have hw : ∑ _i : Fin k, (k:ℝ)⁻¹ = 1 := by
      simp [kk.ne']
    have hz : 0 < volume.real (band K b) :=
      hx.1.sum_mem (fun _ _ => (inv_pos.mpr kk).le) hw (fun i _ => ht i)
    have hy := hx.le_map_sum (t:=Finset.univ)
      (fun _ _ => (inv_pos.mpr kk).le) hw (fun i _ => ht i)
    change ∑ i, (k:ℝ)⁻¹ * log (volume.real (band K (r i))) ≤ log (volume.real (band K b)) at hy
    rw [← Finset.mul_sum,inv_mul_le_iff₀ kk] at hy
    have hu : volume.real (band K b) ≤ exp 4 * volume.real K :=
      (measureReal_mono (band_mono K hb) (band_compact (geometry hn hK).1 _).measure_lt_top.ne).trans (band_grow hn hK)
    apply le_trans _ (pow_le_pow_left₀ hz.le hu k)
    rw [←Real.log_le_log_iff (Finset.prod_pos (fun i _ => hp i)) (pow_pos hz _),
      Real.log_prod _ _ (fun i _ => (hp i).ne'),Real.log_pow]
    exact hy
  · push_neg at ht
    obtain ⟨i,hi⟩ := ht
    have hz : volume.real (band K (r i)) = 0 := le_antisymm (not_lt.mp hi) measureReal_nonneg
    rw [Finset.prod_eq_zero (mem_univ i) hz]
    exact pow_nonneg (mul_nonneg (exp_pos _).le measureReal_nonneg) _

#print axioms prod_volume
end SL
