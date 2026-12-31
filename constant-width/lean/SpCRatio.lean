import SpCCap
open MeasureTheory Filter Real Topology
open scoped RealInnerProductSpace
noncomputable section
namespace SL

theorem sectorRatioLimit (v : ℕ → ℝ) (hv : ∀ n, 0 < n → 0 ≤ v n) (r : ℝ)
    (hr : Tendsto (fun n : ℕ => (v n / ballVol n) ^ (1 / (n:ℝ))) atTop (𝓝 r))
    (t : ℝ) (ht : 0<t) (ht1 : t<1) (e : ∀ n, E n)
    (he : ∀ n, 0<n → ‖e n‖=1) :
    Tendsto (fun n : ℕ => (v n / volume.real (Sector t {e n})) ^ (1 / ((n:ℝ)-1)))
      atTop (𝓝 (r / √(1-t^2))) := by
  have hcap := capLimit t ht ht1 e he
  have h0 : 0 < √(1-t^2) := sqrt_pos_of_pos (by nlinarith)
  have hq := hr.div hcap h0.ne'
  have ha : Tendsto (fun n : ℕ => 1 - 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have hb := ha.inv₀ one_ne_zero
  rw [inv_one] at hb
  have hp := hq.rpow hb (Or.inr zero_lt_one)
  rw [Real.rpow_one] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : 0 < n := by omega
  have hb0 := ballVol_pos n hn0
  have hc : 0 ≤ volume.real (Sector t {e n}) := measureReal_nonneg
  simp only [Pi.div_apply]
  rw [← Real.div_rpow (div_nonneg (hv _ hn0) hb0.le) (div_nonneg hc hb0.le),
    div_div_div_cancel_right₀ hb0.ne', ← Real.rpow_mul (div_nonneg (hv _ hn0) hc)]
  congr 1
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  field_simp
#print axioms SL.sectorRatioLimit
end SL
