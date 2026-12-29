import PBFields
import PBGlobal
import MACapEnd

noncomputable section
open Complex Metric
open scoped RealInnerProductSpace

namespace MM.MC.Poisson

lemma rate_bounds (t : ℝ) : -1 ≤ rate t ∧ rate t ≤ 0 := by
  unfold rate
  have hm : 0 < max (2/3:ℝ) (1-t^2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht := Real.log_le_log (by norm_num : (0:ℝ)<2/3) (le_max_left (2/3:ℝ) (1-t^2))
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [show (3/2:ℝ) = (2/3:ℝ)⁻¹ by norm_num, Real.log_inv] at hl
  have hu := Real.log_nonpos hm.le (max_le (by norm_num) (by nlinarith))
  constructor <;> linarith

lemma rate_neg (t : ℝ) : rate (-t) = rate t := by simp [rate]

lemma small_id (δ θ : ℝ) : 1/3 * PB.phase δ θ = PB.u 0 0 θ δ := by
  simp [PB.u,PB.phase]

lemma large_id (a b δ θ : ℝ) :
    -(1/3:ℂ)*Complex.exp (a+b*I) * PB.phase δ θ = -PB.u a b θ δ := by
  unfold PB.u PB.phase
  rw [mul_assoc,← Complex.exp_add,neg_mul]
  push_cast
  congr 3
  ring

lemma quad_neg (t : ℝ) (w : ℂ) : PB.quad t (-w) = PB.quad (-t) w := by
  unfold PB.quad
  push_cast
  ring

variable {m : ℕ} {p : ℝ → ℕ → ℂ}

lemma small_point (hm : 0 < m) (hp : Valid m p) {t : ℝ} (ht : |t| ≤ 1) :
    ‖PB.psi (2*m) (p t) (1/3)‖ ≤ 100*(2*m:ℝ)*Real.exp ((2*m:ℝ)*(0-rate t)) := by
  obtain ⟨δ,hd,hθ⟩ := PB.small_bound t ht
  apply PB.psi_bound hm ht (hp t ht) hd (by linarith [(rate_bounds t).2])
  · intro θ
    change ‖1/3 * PB.phase δ θ‖ ≤ _
    rw [small_id]
    linarith [(hθ θ).1]
  · intro θ
    change _ - Real.log ‖PB.quad t (1/3 * PB.phase δ θ)‖ / 2 ≤ _
    rw [small_id]
    unfold rate
    have h := (hθ θ).2
    unfold PB.C at h
    linarith

lemma large_point (hm : 0 < m) (hp : Valid m p) {t : ℝ} (ht : |t| ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hf : ∃ δ : ℝ, |δ| ≤ 1 ∧ ∀ θ : ℝ, ‖PB.u a b θ δ‖ ≤ 0.4 ∧
      PB.C a b (-t) θ δ ≤ b^2-a^2+0.01*(a^2+b^2)) :
    ‖PB.psi (2*m) (p t) (-(1/3:ℂ)*Complex.exp (a+b*I))‖ ≤
      100*(2*m:ℝ)*Real.exp ((2*m:ℝ)*(b^2-a^2+0.01*(a^2+b^2)-rate t)) := by
  obtain ⟨δ,hd,hθ⟩ := hf
  apply PB.psi_bound hm ht (hp t ht) hd (by nlinarith [(rate_bounds t).2])
  · intro θ
    change ‖-(1/3:ℂ)*Complex.exp (a+b*I) * PB.phase δ θ‖ ≤ _
    rw [large_id,norm_neg]
    linarith [(hθ θ).1]
  · intro θ
    change _ - Real.log ‖PB.quad t (-(1/3:ℂ)*Complex.exp (a+b*I) * PB.phase δ θ)‖ / 2 ≤ _
    rw [large_id,quad_neg,← rate_neg t]
    unfold rate
    have h := (hθ θ).2
    unfold PB.C at h
    linarith

end MM.MC.Poisson
