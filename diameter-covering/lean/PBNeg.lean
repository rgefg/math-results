import PBMax

noncomputable section
open Complex Set Metric Filter Topology

namespace PB

def g₁ (z : ℂ) := g z + (0.00001 : ℝ)

lemma first {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hf : DifferentiableOn ℂ f (disk 1))
    (hl : ∀ z ∈ disk 1, z.re ≤ 0 → ‖f z‖ ≤ Real.exp (m * 0.00001))
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      ‖f z‖ ≤ Real.exp (m * (z.im^2 - z.re^2 + 0.02))) :
    ∀ z ∈ half, ‖f z‖ ≤ Real.exp (m * (g₁ z).re) := by
  apply half_max hf (by unfold g₁ g; fun_prop) m
  · intro z hz hx
    refine (hr z hz hx).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hm.le))
    simp only [g₁, add_re, ofReal_re]
    linarith [g_boundary hz hx]
  · intro z hz hx
    refine (hl z hz hx.le).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hm.le))
    simp only [g₁, add_re, ofReal_re]
    linarith [g_diameter hx]

lemma second {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hf : DifferentiableOn ℂ f (disk 1))
    (hl : ∀ z ∈ disk 1, z.re ≤ 0 → ‖f z‖ ≤ Real.exp (m * 0.00001))
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      ‖f z‖ ≤ Real.exp (m * (z.im^2 - z.re^2 + 0.02))) :
    ∀ z ∈ disk 1, ‖f ((0.01 : ℝ)*z)‖ ≤ Real.exp (m * (h z).re) := by
  have he (z : ℂ) (hz : z ∈ disk 1) : (0.01 : ℝ)*z ∈ disk 1 := by
    change ‖(0.01 : ℝ)*z‖ ≤ 1
    rw [norm_mul, Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.01)]
    change ‖z‖ ≤ 1 at hz
    linarith
  have hdf : DifferentiableOn ℂ (fun z : ℂ => f ((0.01 : ℝ)*z)) (disk 1) :=
    hf.comp (by fun_prop) he
  apply disk_max hdf (by unfold h; fun_prop) m
  intro z hz
  have hrz : (((0.01 : ℝ) : ℂ)*z).re = 0.01*z.re := by simp [mul_re]
  rcases le_total z.re 0 with hx | hx
  · refine (hl _ (he z hz.le) (by rw [hrz]; linarith)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hm.le))
    linarith [h_left hz hx]
  · refine (first hm hf hl hr _ ⟨he z hz.le, show 0 ≤ (((0.01 : ℝ) : ℂ)*z).re by
       rw [hrz]; linarith⟩).trans
       (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hm.le))
    simp only [g₁, add_re, ofReal_re]
    linarith [h_right hz hx]

lemma near_zero : ∀ᶠ z : ℂ in 𝓝 0, z ∈ disk 1 ∧ (h z).re ≤ -0.00001 := by
  have h₀ : (h 0).re < -0.00001 := by norm_num [h, mul_re]
  have h₁ : Continuous (fun z : ℂ => (h z).re) := by unfold h; fun_prop
  have h₂ := h₁.continuousAt (x := 0) (gt_mem_nhds h₀)
  filter_upwards [h₂,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z hz hb
  rw [Metric.mem_ball,dist_zero_right] at hb
  exact ⟨hb.le,(show (h z).re < -0.00001 from hz).le⟩

end PB
