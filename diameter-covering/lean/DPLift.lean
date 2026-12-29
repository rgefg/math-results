import DPCritical
import DPRescale
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 1800000
variable {n : ℕ} {w W η t ε s : ℝ} {x y : E n}

lemma first_lift (hW : 0<W) (hw : (n:ℝ)+1 ≤ 2*(2-w)*W)
    (hx : ‖x‖^2 ≤ W) (hy : ‖y‖^2 ≤ W)
    (hl : ‖x‖^2-‖y‖^2 ≤ 1) (hr : ‖y‖^2-‖x‖^2 ≤ 1)
    (hd : ‖x-y‖^2 ≤ n) : w-1 ≤ ⟪sky W x,sky W y⟫ := by
  have hn : ‖top W x-top W y‖^2 ≤ 2*(2-w)*W := by
    rw [top,top,put_dist]
    linarith [height (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (by linarith) (by linarith)]
  rw [norm_sub_sq_real,top_norm hx,top_norm hy] at hn
  rw [sky,sky,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      ←mul_inv,←sq,Real.sq_sqrt hW.le,inv_mul_eq_div,le_div_iff₀ hW]
  linarith

lemma shell_slack (hs : 0<s) (hu : s≤1/4) (hw : w=s/U s)
    (hw' : w≤2/3) (he : 0<η) (he' : η≤1/10) (heε : 10*η≤ε)
    (ht : t≤η^2/1000) (hn : B s+1 ≤ n*η) :
    let W := (n:ℝ)*(U s+η)
    0<W ∧ W≤n ∧ (n:ℝ)+1≤2*(2-w)*W ∧ W*(w-ε) ≤ n*(s-t) ∧
    exp (n*η+n*η)*exp (-n*(B s-t)) ≤ exp (((n+1:ℕ):ℝ)*(log w/2+ε)) := by
  have hU : 0<U s := by unfold U;positivity
  have hB := B_lo hs hu
  have hw₀ : w*U s=s := by rw [hw,div_mul_cancel₀ _ hU.ne']
  have hB₀ : log w/2 = -B s := by
    rw [hw,show s / U s=(U s / s)⁻¹ by rw [inv_div],Real.log_inv,B]
    ring
  have hn₀ : (0:ℝ)<n := by nlinarith
  have hη : t≤η := by nlinarith
  let W := (n:ℝ)*(U s+η)
  dsimp only
  refine ⟨by positivity,mul_le_of_le_one_right hn₀.le (by unfold U;linarith),?_,?_,?_⟩
  · have he₀ : 2*(2-w)*U s=1 := by unfold U at *; linarith
    have he₁ : (n:ℝ)*(1+η) ≤ 2*(2-w)*(n*(U s+η)) := by
      rw [show 2*(2-w)*(n*(U s+η)) = (n:ℝ)*(2*(2-w)*U s+2*(2-w)*η) by ring,he₀]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hn₀.le
    linarith
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn₀.le
    have : η*(w-ε) ≤ η := mul_le_of_le_one_right he.le (by linarith)
    linarith only [he,this,hη,hw₀,mul_le_mul_of_nonneg_left heε hU.le,
      mul_le_mul_of_nonneg_right (show 1/4≤U s by unfold U;linarith) he.le]
  · rw [←Real.exp_add,Real.exp_le_exp,hB₀]
    push_cast
    linarith only [hB,hn,he,heε,mul_le_mul_of_nonneg_left hη hn₀.le,
      mul_le_mul_of_nonneg_left heε hn₀.le]
#print axioms shell_slack
end MM.DP
