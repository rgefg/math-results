import PBNeg

noncomputable section
open Complex Set Metric Filter Topology

namespace PB

def negC : ℂ := -(1/3 : ℂ)
def negP (r : ℝ) (z : ℂ) : ℂ := negC * Complex.exp (r*z)

lemma neg_norm (r : ℝ) (z : ℂ) :
    ‖negP r z‖ = 1/3 * Real.exp (r*z.re) := by
  have c : ‖negC‖ = 1/3 := by
    rw [negC, norm_neg, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    exact Complex.norm_of_nonneg (by norm_num)
  rw [negP, norm_mul, c, Complex.norm_exp, mul_re, ofReal_re, ofReal_im]
  ring_nf

lemma neg_mem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10) :
    MapsTo (negP r) (disk 1) (ball 0 1) := by
  intro z hz
  have hre : z.re ≤ 1 := (re_le_norm z).trans hz
  have h₁ : r*z.re ≤ 1/10 := by nlinarith
  have h₂ := Real.add_one_le_exp (-(r*z.re))
  rw [Real.exp_neg, show ∀ x : ℝ, x⁻¹ = 1/x from fun _ => (one_div _).symm,
      le_div_iff₀ (Real.exp_pos _)] at h₂
  rw [mem_ball,dist_zero_right,neg_norm]
  nlinarith [Real.exp_pos (r*z.re)]

lemma far_left {r n : ℝ} {F : ℂ → ℂ} (hr : 0 < r)
    (hl : ∀ z : ℂ, ‖z‖ ≤ 1/3 → ‖F z‖ ≤ Real.exp (n*r^2*0.00001)) :
    ∀ z ∈ disk 1, z.re ≤ 0 →
      ‖(F ∘ negP r) z‖ ≤ Real.exp (n*r^2*0.00001) := by
  intro z _ hz
  apply hl
  rw [neg_norm]
  have h₁ := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hz)
  linarith

lemma far_right {r n : ℝ} {F : ℂ → ℂ} (hr : 0 < r)
    (hb : ∀ x y : ℝ, 0 ≤ x → x^2+y^2 = r^2 →
        ‖F (-(1/3 : ℂ) * Complex.exp (x+y*I))‖ ≤
        Real.exp (n * (y^2-x^2+0.02*r^2))) :
    ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
      ‖(F ∘ negP r) z‖ ≤ Real.exp (n*r^2*(z.im^2-z.re^2+0.02)) := by
  intro z hz hx
  have he : (r*z.re)^2+(r*z.im)^2 = r^2 := by
    rw [mul_pow, mul_pow, ← mul_add, norm_eq hz, mul_one]
  have hp := hb _ _ (mul_nonneg hr.le hx) he
  have hi : ((r*z.re : ℝ) : ℂ)+((r*z.im : ℝ) : ℂ)*I = r*z := by
    rw [ofReal_mul,ofReal_mul, mul_assoc, ← mul_add, re_add_im]
  rw [hi, show n*((r*z.im)^2-(r*z.re)^2+0.02*r^2) =
      n*r^2*(z.im^2-z.re^2+0.02) by ring] at hp
  exact hp

lemma change_near {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z - negC‖ < δ →
      ∃ w ∈ disk 1, (h w).re ≤ -0.00001 ∧ negP r ((0.01 : ℝ)*w) = z := by
  let g : ℂ → ℂ := fun z => Complex.log (-3*z) / ((r:ℂ)*(0.01 : ℝ))
  have he : (-3 : ℂ) * negC = 1 := by norm_num [negC]
  have hc : ContinuousAt g negC := by
    apply ContinuousAt.div_const
    refine ContinuousAt.clog (by fun_prop) ?_
    rw [he]
    exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hg : Tendsto g (𝓝 negC) (𝓝 0) := by
    have he' : g negC = 0 := by simp only [g,he,Complex.log_one,zero_div]
    exact he' ▸ hc.tendsto
  have hp : ∀ᶠ z : ℂ in 𝓝 negC, -3*z ≠ 0 := by
    exact (show ContinuousAt (fun z : ℂ => -3*z) negC by fun_prop)
      (isOpen_ne.mem_nhds (show (-3:ℂ)*negC ≠ 0 by rw [he]; norm_num))
  have hboth := (hg.eventually near_zero).and hp
  obtain ⟨δ,hδ,hm⟩ := Metric.mem_nhds_iff.mp hboth
  refine ⟨δ,hδ,fun z hz => ?_⟩
  have ha := hm (show z ∈ ball negC δ by rwa [mem_ball,dist_eq_norm])
  refine ⟨g z,ha.1.1,ha.1.2,?_⟩
  have hd : ((r:ℂ)*(0.01 : ℝ)) ≠ 0 := by exact_mod_cast (by positivity : r*0.01 ≠ 0)
  have hz' : -3*z ≠ 0 := ha.2
  rw [negP, ← mul_assoc, show ((r:ℂ)*(0.01 : ℝ))*g z = Complex.log (-3*z) from
    mul_div_cancel₀ _ hd, Complex.exp_log hz']
  unfold negC
  ring

end PB
