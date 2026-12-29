import PBFourier

noncomputable section
open MeasureTheory Complex Filter

namespace PB

def piece (n δ : ℝ) (z : ℂ) (p : ℕ → ℂ) (k : ℕ) (θ : ℝ) : ℂ :=
  p k * (z * phase δ θ)^k * weight n δ θ

lemma piece_int {n : ℝ} (hn : 0 < n) (δ : ℝ) (z : ℂ) (p : ℕ → ℂ) (k : ℕ) :
    (∫ θ : ℝ, piece n δ z p k θ) = (p k * z^k * (heat n k : ℂ)) * (mass n:ℂ) := by
  have he (θ : ℝ) : piece n δ z p k θ = (p k*z^k) * (weight n δ θ * phase δ θ ^ k) := by
    unfold piece
    rw [mul_pow]; ring
  simp_rw [he]
  rw [integral_const_mul,fourier hn]
  ring

lemma piece_norm (n δ : ℝ) (z : ℂ) (p : ℕ → ℂ) (k : ℕ) (θ : ℝ) :
    ‖piece n δ z p k θ‖ =
      (‖p k * (z*phase δ 0)^k‖ * Real.exp (n*δ^2/15)) * Real.exp (-(n/15)*θ^2) := by
  unfold piece
  simp only [norm_mul,norm_pow,phase_norm,weight_norm,mul_assoc]
  rw [← Real.exp_add]
  rw [show n*δ^2/15+-(n/15)*θ^2=n*((δ^2-θ^2)/15) by ring]

lemma piece_integrable {n : ℝ} (hn : 0 < n) (δ : ℝ) (z : ℂ) (p : ℕ → ℂ) (k : ℕ) :
    Integrable (piece n δ z p k) := by
  apply ((integrable_exp_neg_mul_sq (by positivity : 0 < n/15)).const_mul
    (‖p k * (z*phase δ 0)^k‖ * Real.exp (n*δ^2/15))).mono'
  · have hc : Continuous (piece n δ z p k) := by unfold piece weight phase; fun_prop
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall fun θ => le_of_eq (piece_norm n δ z p k θ)

lemma piece_summable (n δ : ℝ) (z : ℂ) (p : ℕ → ℂ)
    (hp : Summable (fun k : ℕ => p k * (z*phase δ 0)^k)) :
    Summable (fun k : ℕ => ∫ θ : ℝ, ‖piece n δ z p k θ‖) := by
  refine ((hp.norm.mul_right (Real.exp (n*δ^2/15))).mul_right (mass n)).congr (fun k => ?_)
  simp_rw [piece_norm]
  rw [integral_const_mul,integral_gaussian]
  rfl

theorem heat_integral {n : ℝ} (hn : 0 < n) {m : ℕ} {t : ℝ} {p : ℕ → ℂ}
    (hp : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => p k * z^k) ((quad t z ^ m)⁻¹))
    {z : ℂ} {δ : ℝ} (hu : ∀ θ : ℝ, ‖z*phase δ θ‖ ≤ 0.5) :
    psi n p z * (mass n : ℂ) =
    (∫ θ : ℝ, (quad t (z*phase δ θ)^m)⁻¹ * weight n δ θ) := by
  have hsum (θ : ℝ) := hp _ (lt_of_le_of_lt (hu θ) (by norm_num : (0.5:ℝ) < 1))
  have hs := hasSum_integral_of_summable_integral_norm (piece_integrable hn δ z p)
    (piece_summable n δ z p (hsum 0).summable)
  have h₁ (θ : ℝ) : ∑' k, piece n δ z p k θ =
      (quad t (z*phase δ θ)^m)⁻¹ * weight n δ θ :=
    ((hsum θ).mul_right (weight n δ θ)).tsum_eq
  have hm := hs.tsum_eq
  simp_rw [h₁,piece_int hn] at hm
  rw [tsum_mul_right] at hm
  exact hm

end PB
