import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.LinearCombination
import PBQuad

noncomputable section
open MeasureTheory Complex

namespace PB

def heat (n : ℝ) (k : ℕ) : ℝ := Real.exp (-(15 * (k:ℝ)^2) / (4*n))
def psi (n : ℝ) (p : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, p k * z^k * ↑(heat n k)

def mass (n : ℝ) := Real.sqrt (Real.pi / (n/15))

def weight (n δ θ : ℝ) := Complex.exp (-(n:ℂ)/15 * ((θ:ℂ)+δ*I)^2)
def phase (δ θ : ℝ) := Complex.exp (-(δ:ℂ)+θ*I)

lemma weight_norm (n δ θ : ℝ) :
    ‖weight n δ θ‖ = Real.exp (n*((δ^2-θ^2)/15)) := by
  rw [weight, norm_exp, show -(n:ℂ)/15 = (((-n/15):ℝ):ℂ) by push_cast; rfl]
  congr 1
  simp only [sq, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

lemma phase_norm (δ θ : ℝ) : ‖phase δ θ‖ = Real.exp (-δ) := by
  simp [phase,norm_exp,mul_re]

lemma mass_pos {n : ℝ} (hn : 0 < n) : 0 < mass n := by
  unfold mass
  positivity

lemma mass_cpow {n : ℝ} (hn : 0 < n) :
    ((Real.pi : ℂ) / -(-(n:ℂ)/15)) ^ ((1:ℂ)/2) = ((mass n : ℝ) : ℂ) := by
  rw [mass,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [neg_div,neg_neg]

lemma fourier_algebra {n : ℂ} (hn : n ≠ 0) (k δ : ℂ) :
    (n/15*δ^2-k*δ) - (I*(k-2*(n/15)*δ))^2/(4*(-n/15)) =
       -(15*k^2)/(4*n) := by
  rw [mul_pow,I_sq]
  field_simp
  ring

lemma fourier {n : ℝ} (hn : 0 < n) (δ : ℝ) (k : ℕ) :
    (∫ θ : ℝ, weight n δ θ * phase δ θ ^ k) =
      (mass n:ℂ) * (heat n k:ℂ) := by
  have h₁ : (-(n:ℂ)/15).re < 0 := by
    rw [show -(n:ℂ)/15 = (((-n/15) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    linarith
  let c := I*((k:ℂ)-2*((n:ℂ)/15)*δ)
  let d := (n:ℂ)/15*(δ:ℂ)^2-k*δ
  have he (θ : ℝ) : weight n δ θ * phase δ θ ^ k =
      Complex.exp (-(n:ℂ)/15*(θ:ℂ)^2+c*θ+d) := by
    unfold weight phase c d
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    linear_combination (-(n:ℂ)/15*(δ:ℂ)^2)*I_sq
  simp_rw [he]
  rw [integral_cexp_quadratic h₁ c d,mass_cpow hn]
  unfold d c heat
  rw [fourier_algebra (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),ofReal_exp]
  push_cast
  rfl

end PB
