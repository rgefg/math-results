import PBHeat

noncomputable section
open MeasureTheory Complex Filter

namespace PB

lemma psi_point {n θ δ b w : ℝ} (hn : 2 ≤ n) (hw : 0.25 ≤ w)
    (hd : |δ| ≤ 1) (hb : -1 ≤ b)
    (he : (δ^2-θ^2)/15-Real.log w/2 ≤ b) :
    n*((δ^2-θ^2)/15-Real.log w/2) ≤ n*b+3+(-(1/30))*θ^2 := by
  rcases le_total (θ^2) 90 with hs|hs
  · linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ n)]
  have hp : 0 < w := by linarith
  have h₁ : w⁻¹ ≤ 4 := by rw [← one_div,div_le_iff₀ hp]; linarith
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  have h₃ : δ^2 ≤ 1 := by nlinarith [sq_abs δ,abs_nonneg δ]
  have h₄ : (δ^2-θ^2)/15-Real.log w/2 ≤ b-θ^2/30 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ n),
    mul_nonneg (by linarith : 0 ≤ n-1) (sq_nonneg θ)]

lemma kernel_bound {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| ≤ 1) {z : ℂ}
    {θ δ b : ℝ} (hd : |δ| ≤ 1) (hb : -1 ≤ b) (hu : ‖z*phase δ θ‖ ≤ 0.5)
    (he : (δ^2 - θ^2)/15 - Real.log ‖quad t (z*phase δ θ)‖/2 ≤ b) :
    ‖(quad t (z*phase δ θ)^m)⁻¹ * weight (2*m) δ θ‖ ≤
      Real.exp (2*m*b+3) * Real.exp (-(1/30)*θ^2) := by
  have hn : (2:ℝ) ≤ 2*m := by exact_mod_cast (show 2 ≤ 2*m by omega)
  have hw : 0.25 ≤ ‖quad t (z*phase δ θ)‖ := by nlinarith [den_lower ht hu]
  have hp : 0 < ‖quad t (z*phase δ θ)‖ := by linarith
  rw [norm_mul, norm_inv, norm_pow,weight_norm]
  rw [show (‖quad t (z*phase δ θ)‖ ^ m)⁻¹ =
      Real.exp (-(m*Real.log ‖quad t (z*phase δ θ)‖)) by
        rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [psi_point hn hw hd hb he]

lemma mass_ratio {n : ℝ} (hn : 2 ≤ n) :
    Real.exp 3 * Real.sqrt (Real.pi/(1/30)) ≤ 100*n*mass n := by
  have h₀ : 0 < n := by linarith
  have h₁ : Real.exp 3 ≤ 27 := by
    have h := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3)
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h 3).trans (by norm_num)
  have h₂ : Real.sqrt (2*n) ≤ n :=
    Real.sqrt_le_iff.mpr ⟨h₀.le,by nlinarith⟩
  have h₃ : Real.sqrt (Real.pi/(1/30)) = Real.sqrt (2*n) * mass n := by
    rw [mass,← Real.sqrt_mul (by positivity : 0 ≤ 2*n)]
    congr 1
    field_simp; ring
  rw [h₃,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mass_pos h₀).le
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans (by linarith)

theorem psi_bound {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| ≤ 1) {p : ℕ → ℂ}
    (hp : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => p k * z^k) ((quad t z ^ m)⁻¹))
    {z : ℂ} {δ b : ℝ} (hd : |δ| ≤ 1) (hb : -1 ≤ b)
    (hu : ∀ θ : ℝ, ‖z * Complex.exp (-(δ:ℂ) + θ*Complex.I)‖ ≤ 0.5)
    (he : ∀ θ : ℝ, (δ^2 - θ^2)/15 -
      Real.log ‖quad t (z * Complex.exp (-(δ:ℂ)+θ*Complex.I))‖/2 ≤ b) :
    ‖psi (2*m) p z‖ ≤ 100*(2*m:ℝ)*Real.exp ((2*m:ℝ)*b) := by
  have hn : (2:ℝ) ≤ 2*m := by exact_mod_cast (show 2 ≤ 2*m by omega)
  have h₀ : (0:ℝ) < 2*m := by positivity
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/30)).const_mul
    (Real.exp ((2*m:ℝ)*b+3))
  have he' := norm_integral_le_of_norm_le hi
    (Eventually.of_forall fun θ => kernel_bound hm ht hd hb (hu θ) (he θ))
  rw [← heat_integral h₀ hp hu,norm_mul,Complex.norm_of_nonneg (mass_pos h₀).le,
      integral_const_mul,integral_gaussian,Real.exp_add] at he'
  apply le_of_mul_le_mul_right _ (mass_pos h₀)
  refine he'.trans ?_
  rw [mul_assoc (Real.exp _) (Real.exp _), mul_comm (100*(2*m:ℝ)),mul_assoc (Real.exp _) (100*(2*m:ℝ))]
  exact mul_le_mul_of_nonneg_left (mass_ratio hn) (Real.exp_pos _).le

#print axioms psi_bound

end PB
