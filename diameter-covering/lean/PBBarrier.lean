import PBEnd

noncomputable section
open Complex Set Metric

namespace PB

theorem barrier {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℝ), 0 < n → ∀ F : ℂ → ℂ,
    DifferentiableOn ℂ F (Metric.ball 0 1) → F 0 = 1 →
    (∀ z : ℂ, ‖z‖ ≤ 1/3 → ‖F z‖ ≤ Real.exp (n * ε)) →
    (∀ x y : ℝ, 0 ≤ x → x^2 + y^2 = r^2 →
      ‖F (-(1/3 : ℂ) * Complex.exp (x + y * Complex.I))‖ ≤
      Real.exp (n * (y^2 - x^2 + 0.02 * r^2))) → False := by
  obtain ⟨δ,hδ,hd⟩ := change_near hr
  obtain ⟨b,hb,hb',he⟩ := tail_choice hδ
  let L := r^2*0.00001*b/2
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L*0.25, by positivity, fun n hn F hf h₀ h₁ h₂ => ?_⟩
  have hdf : DifferentiableOn ℂ (F ∘ negP r) (disk 1) :=
    hf.comp (by unfold negP; fun_prop) (neg_mem hr hr')
  have hl (z : ℂ) (hz : ‖z‖ ≤ 1/3) : ‖F z‖ ≤ Real.exp (n*r^2*0.00001) := by
    refine (h₁ z hz).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_assoc n (r^2)]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    unfold L
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (show 0 ≤ 1/2-b by linarith)]
  have hs := second (by positivity : 0 < n*r^2) hdf (far_left hr hl) (far_right hr h₂)
  have hf' : DifferentiableOn ℂ F (disk (1/3)) := by
    apply hf.mono
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt hz (by norm_num : (1:ℝ)/3 < 1)
  have hu : DifferentiableOn ℂ (tail (1-b)) (disk (1/3)) := by
    unfold tail den
    apply DifferentiableOn.sub
    · fun_prop
    · exact DifferentiableOn.div (by fun_prop) (by fun_prop)
        (fun z hz => den_ne (by linarith : 0 ≤ 1-b) (by linarith) hz)
  have hfro (z : ℂ) (hz : ‖z‖ = 1/3) :
      ‖F z‖ ≤ Real.exp (n*L*(tail (1-b) z).re) := by
    obtain ⟨hd₁,hd₂⟩ := he z hz
    rcases lt_or_ge ‖z-negC‖ δ with hnear | hfar
    · obtain ⟨w,hw,hw',heq⟩ := hd z hnear
      have hsw : ‖F z‖ ≤ Real.exp (n*r^2*(h w).re) := by
        rw [← heq]
        exact hs w hw
      refine hsw.trans (Real.exp_le_exp.mpr ?_)
      calc
        _ ≤ n*r^2*(-0.00001) := mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = n*L*(-2/b) := by unfold L; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd₁ (by positivity)
    · refine (h₁ z hz.le).trans (Real.exp_le_exp.mpr ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd₂ hfar) (by positivity)
  have hmax := disk_max hf' hu (n*L) hfro 0 (show ‖(0:ℂ)‖ ≤ 1/3 by norm_num)
  rw [h₀,norm_one, Real.one_le_exp_iff] at hmax
  have ht : (tail (1-b) 0).re = -0.5 := by norm_num [tail,den]
  rw [ht] at hmax
  nlinarith [mul_pos hn hL]

#print axioms barrier

end PB
