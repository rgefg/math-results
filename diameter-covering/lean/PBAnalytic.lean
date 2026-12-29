import Mathlib.Analysis.Complex.LocallyUniformLimit
import PBPsi

noncomputable section
open Complex Metric

namespace PB

theorem heat_pos (n : ℝ) (k : ℕ) : 0 < heat n k := Real.exp_pos _

theorem heat_le_one {n : ℝ} (hn : 0 ≤ n) (k : ℕ) : heat n k ≤ 1 := by
  rw [heat,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

lemma heat_dominates {n r : ℝ} {z : ℂ} (hn : 0 ≤ n) (hz : ‖z‖ ≤ r) (p : ℕ → ℂ) (k : ℕ) :
    ‖p k * z^k * (heat n k:ℂ)‖ ≤ ‖p k * (r:ℂ)^k‖ := by
  rw [norm_mul, norm_mul,norm_mul,norm_pow,norm_pow,
    Complex.norm_of_nonneg (heat_pos n k).le, Complex.norm_of_nonneg ((norm_nonneg z).trans hz)]
  have ht := mul_le_mul_of_nonneg_left (heat_le_one hn k)
    (by positivity : 0 ≤ ‖p k‖*‖z‖^k)
  rw [mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _))

theorem psi_hasSum {m : ℕ} {t : ℝ} {p : ℕ → ℂ} (hm : 0 < m)
    (hp : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => p k * z^k) ((quad t z ^ m)⁻¹))
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => p k * z^k * (heat (2*m) k:ℂ)) (psi (2*m) p z) := by
  have h := (hp (‖z‖:ℂ) (by rwa [Complex.norm_of_nonneg (norm_nonneg _)])).summable.norm
  exact (Summable.of_norm_bounded _ h (heat_dominates (by positivity) le_rfl p)).hasSum

theorem psi_differentiableOn {m : ℕ} {t : ℝ} {p : ℕ → ℂ} (hm : 0 < m)
    (hp : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => p k * z^k) ((quad t z ^ m)⁻¹)) :
    DifferentiableOn ℂ (psi (2*m) p) (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hpos := (norm_nonneg _).trans hr.le
  have h₁ := (hp (r:ℂ) (by rwa [Complex.norm_of_nonneg hpos])).summable.norm
  let f (k : ℕ) (w : ℂ) := p k * w^k * (heat (2*m) k:ℂ)
  have h₂ : ∀ k, DifferentiableOn ℂ (f k) (ball 0 r) := by intro k; unfold f; fun_prop
  have h₃ := Complex.differentiableOn_tsum_of_summable_norm h₁ h₂ isOpen_ball
    (fun k w hw => heat_dominates (by positivity : (0:ℝ) ≤ 2*m)
      (show ‖w‖ ≤ r by rw [mem_ball,dist_zero_right] at hw; exact hw.le) p k)
  exact (h₃.differentiableAt (isOpen_ball.mem_nhds
    (show z ∈ ball (0:ℂ) r by rwa [mem_ball,dist_zero_right]))).differentiableWithinAt

#print axioms psi_differentiableOn
#print axioms psi_hasSum

end PB
