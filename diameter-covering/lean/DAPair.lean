import DAExpand
import SOShell
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DA
open MC
variable {n : ℕ} {η : ℝ}
def W (n : ℕ) (η : ℝ) := (n:ℝ)*(3/32+40*η)
def here (n : ℕ) (η : ℝ) (a m x : E n) : Prop :=
  ‖x-a‖^2 ≤ (n:ℝ)*(3/32+η) ∧ (n:ℝ)*(3/32-5*η) < ‖x-m‖^2

lemma norm_le {a m x : E n} (he : 0<η) (h : here n η a m x) : ‖x-a‖^2 ≤ W n η :=
  h.1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

lemma mid_identity (a b x y : E n) :
    2*⟪x-a,y-b⟫ =
      2*‖x-((1/2:ℝ) • (a+b))‖^2+2*‖y-((1/2:ℝ) • (a+b))‖^2
      - ‖x-a‖^2-‖y-b‖^2-‖x-y‖^2 := by
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    norm_add_sq_real,inner_sub_left,inner_sub_right,real_inner_smul_right,inner_add_right]
  rw [real_inner_comm a y]
  ring

lemma sky_pair {a b x y : E n} (he : 0<η) (hw : 0<W n η)
    (hx : here n η a ((1/2:ℝ) • (a+b)) x) (hy : here n η b ((1/2:ℝ) • (a+b)) y)
    (hd : ‖x-y‖^2 ≤ (n:ℝ)/4) :
    -(1/3:ℝ) ≤ ⟪sky (W n η) (x-a),sky (W n η) (y-b)⟫ := by
  apply DP.sky_lower hw (norm_le he hx) (norm_le he hy)
  unfold W
  linarith only [mid_identity a b x y,hx.1,hx.2,hy.1,hy.2,hd,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) he.le]
end MM.DA
