import SLCBall
open Filter Real Topology
noncomputable section
namespace SL

theorem normalized_limit (v d : ℕ → ℝ) (hv : ∀ m, 0 < m → 0 ≤ v m)
    (hd : ∀ m, 0 < m → 0 < d m)
    (hd1 : Tendsto (fun m : ℕ => (d m) ^ (1 / (m:ℝ))) atTop (𝓝 1))
    (h : ∀ n k j : ℕ, 0 < n → 0 < k → j < n →
      (√(k:ℝ))^(k*n+j) * v (k*n+j) ≤ (d n * v n)^k * (4*√(k:ℝ))^j) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => (v n / ballVol n) ^ (1/(n:ℝ))) atTop (𝓝 r) := by
  obtain ⟨r, hr⟩ := amp_limit v d hv hd hd1 h
  refine ⟨r / √(2 * π * exp 1), (hr.div ballVol_limit (by positivity)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply, amp, amp, Real.div_rpow (hv n hn) (ballVol_pos n hn).le]
  exact mul_div_mul_left _ _ (show √(n:ℝ) ≠ 0 by positivity)

theorem limit : Limit := by
  rintro v hv ⟨C, hC, h⟩
  exact normalized_limit v (fun n => C * n) hv
    (by intro n hn; positivity) (root_factor C hC) h

#print axioms SL.limit
#print axioms SL.normalized_limit
#print axioms SL.ballVol_limit
end SL
