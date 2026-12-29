import DARestrict
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DA
open MC
variable {n : ℕ} {η δ : ℝ} {ι : Type} [Fintype ι] {x : ι → E n}
variable {p q : ι → ℝ} {a m : E n}

lemma small_radius (he : 0<η) (hδ : 1000*η ≤ δ) (n : ℕ) :
    W n η*(1-(√(1/3)+δ)^2) ≤ (n:ℝ)*(1/16) := by
  have hδ₀ : 0<δ := by linarith
  have h1 : (1:ℝ)/2 ≤ √(1/3) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : 1-(√(1/3)+δ)^2 ≤ 2/3-δ := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)]
  rw [W,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3/32+40*η)).trans ?_
  nlinarith

lemma small_error (he : 0<η) (hδ : 1000*η ≤ δ) (hn : 1 ≤ (n:ℝ)*η) :
    exp ((n:ℝ)*(2*η))*exp (-(n:ℝ)*(R-η)) ≤ exp (((n+1:ℕ):ℝ)*(log (2/3)/2+δ)) := by
  have hlog : log (2/3)/2 = -R := by
    rw [show (2:ℝ)/3=(3/2:ℝ)⁻¹ by norm_num,Real.log_inv,R];ring
  rw [←Real.exp_add,Real.exp_le_exp,hlog]
  push_cast
  linarith only [hδ,he,hn,R_upper,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg n)]

theorem lift_caps (he : 0<η) (hδ : 1000*η ≤ δ) (hn : 1 ≤ (n:ℝ)*η) (hw : 0<W n η)
    (hp : Law p) (hq : Law q) (hK : ∀ i, q i ≤ exp ((n:ℝ)*(2*η))*p i)
    {j : ι → ι} (hj : ∀ i, 0<q i → j i=i) (h : ∀ i, here n η a m (x (j i)))
    (hl : Light x p (1/16) (exp (-(n:ℝ)*(R-η)))) :
    Caps (fun i => sky (W n η) (x (j i)-a)) q δ := by
  have hδ₀ : 0<δ := by linarith
  have hu : ∀ i, ‖sky (W n η) (x (j i)-a)‖ = 1 := fun i => sky_norm hw (norm_le he (h i))
  apply DP.caps_of_thin hq hu (by positivity : 0 ≤ √(1/3)+δ) rfl _ (small_error he hδ hn)
  exact DP.push_thin hp hq hK (a:=a) (fun i hi => by rw [hj i hi]) hw (exp_pos _).le
    (small_radius he hδ _) hl
end MM.DA
