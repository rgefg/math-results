import PBNear

noncomputable section
open Complex Set Metric

namespace PB

def den (a : ℝ) (z : ℂ) := 1 + 3*(a:ℂ)*z
def tail (a : ℝ) (z : ℂ) := (0.5 : ℝ) - ((1 - 3*(a:ℂ)*z) / den a z)

lemma den_ne {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : z ∈ disk (1/3)) :
    den a z ≠ 0 := by
  have h₀ : ‖(3:ℂ)*a*z‖ < 1 := by
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg ha]
    have he : ‖(3 : ℂ)‖ = 3 := by
      rw [← Complex.ofReal_ofNat]
      exact Complex.norm_of_nonneg (by norm_num)
    rw [he]
    change ‖z‖ ≤ 1/3 at hz
    nlinarith
  intro h
  have he : (3:ℂ)*a*z = -1 := by unfold den at h; exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  rw [he,norm_neg,norm_one] at h₀
  exact lt_irrefl _ h₀

lemma den_sq {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1/3) :
    Complex.normSq (den a z) = (1-a)^2 + 9*a*‖z-negC‖^2 := by
  have h : z.re^2+z.im^2 = (1/3:ℝ)^2 := by
    rw [← hz,Complex.sq_norm,Complex.normSq_apply]; ring
  have hr : negC.re = -1/3 ∧ negC.im = 0 := by norm_num [negC]
  simp only [den, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,hr.1,hr.2]
  nlinarith only [congrArg (fun t : ℝ => (9*a^2-9*a)*t) h]

lemma tail_re {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1/3) :
    (tail a z).re = 0.5 - (1-a^2)/Complex.normSq (den a z) := by
  have h : z.re^2+z.im^2 = (1/3:ℝ)^2 := by
    rw [← hz,Complex.sq_norm,Complex.normSq_apply]; ring
  rw [tail, Complex.sub_re, Complex.ofReal_re,Complex.div_re, ← add_div]
  congr 2
  simp only [den, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  nlinarith only [congrArg (fun t : ℝ => 9*a^2*t) h]

lemma tail_choice {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ z : ℂ, ‖z‖ = 1/3 →
       (-2/b ≤ (tail (1-b) z).re ∧ (δ ≤ ‖z-negC‖ → 0.25 ≤ (tail (1-b) z).re)) := by
  let b := min (1/2) (δ^2/5)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ 1/2 := min_le_left _ _
  have h₂ : b ≤ δ^2/5 := min_le_right _ _
  refine ⟨b,hb,h₁,fun z hz => ?_⟩
  rw [tail_re hz,den_sq hz,show (1:ℝ)-(1-b)=b by ring]
  let d := b^2+9*(1-b)*‖z-negC‖^2
  have h₃ : b^2 + 4*‖z-negC‖^2 ≤ d := by
    unfold d
    nlinarith [mul_nonneg (show 0 ≤ 1/2-b by linarith) (sq_nonneg ‖z-negC‖)]
  have h₄ : b^2 ≤ d := by nlinarith
  have h₅ : 0 < d := lt_of_lt_of_le (by positivity) h₄
  constructor
  · have : (1-(1-b)^2)/d ≤ 2/b := by
      rw [div_le_div_iff₀ h₅ hb]
      nlinarith [show 0 ≤ b^3 by positivity]
    change -2/b ≤ 0.5-(1-(1-b)^2)/d
    rw [neg_div]
    linarith
  · intro hz'
    have : (1-(1-b)^2)/d ≤ 0.25 := by
      rw [div_le_iff₀ h₅]
      nlinarith
    change 0.25 ≤ 0.5-(1-(1-b)^2)/d
    linarith

end PB
