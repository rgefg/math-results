import MCEnergy
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1600000

def R := Real.log (3/2) / 2
theorem R_upper : R ≤ 1/4 := by
  unfold R
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
theorem R_lower : 1/6 ≤ R := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  rw [show (2/3:ℝ) = (3/2)⁻¹ by norm_num,Real.log_inv] at hl
  unfold R
  norm_num at hl
  linarith

namespace Curve
variable {v I : ℕ → ℝ} {d t : ℝ}
variable (h : Curve v I d t)
include h
lemma energy' (k : ℕ) : 2*v k + 4*S v d k ≤ 1 + 8*t := by
  have h₁ : 1 ≤ 4*(1-t)^2 := by nlinarith [h.small]
  have h₂ : S v d k ≤ 1 := by
    linarith [h.energy k,mul_le_mul_of_nonneg_right h₁ (h.sn k),h.pos k]
  nlinarith only [h.energy k,mul_le_mul_of_nonneg_left h₂ h.tp.le,
    mul_nonneg (sq_nonneg t) (h.sn k)]
lemma gap_early {k j : ℕ} (hj : j ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (he : v k * exp (J v d k) + a ≤ v j) (hv : 1/4 ≤ v j) :
    v k * exp (J v d k) - v k + (j:ℝ)*d*(a/4) ≤ S v d k := by
  refine le_trans ?_ (h.gap_sum k)
  apply add_le_add le_rfl
  have hm (i : ℕ) (hi : i < j) : a/4 ≤ v i * (v i-v k*exp (J v d k-J v d i)) := by
    have h₁ := h.dec hi.le
    have h₂ := h.Ebound (hi.le.trans hj)
    have h₃ : a ≤ v i-v k*exp (J v d k-J v d i) := by linarith
    linarith only [mul_le_mul (show 1/4 ≤ v i by linarith) h₃ ha (h.pos i)]
  have hl := Finset.sum_le_sum (s:=Finset.range j) (fun i hi => hm i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hl
  have hle := hl.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj) fun i hi _ => mul_nonneg (h.pos i)
      (sub_nonneg.mpr (h.backwards (Finset.mem_range.mp hi).le)))
  linarith only [mul_le_mul_of_nonneg_left hle h.dp.le]
lemma close {k : ℕ} (hv : 1/4-2*t ≤ v k) (hj : 2*R-14*t ≤ J v d k) :
    v k * exp (J v d k) ≤ 3/8 + 21*t ∧
    S v d k - (v k * exp (J v d k) - v k) ≤ 10*t := by
  have hexp : 3/2 - 21*t ≤ exp (J v d k) := by
    refine le_trans ?_ (exp_le_exp.mpr hj)
    rw [R,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),sub_eq_add_neg _ (14*t),Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ)<3/2)]
    linarith [Real.add_one_le_exp (-(14*t))]
  have h₁ : 1/8 - 7*t ≤ v k * exp (J v d k) - v k := by
    nlinarith only [h.tp, mul_le_mul hv
      (show 1/2-21*t ≤ exp (J v d k)-1 by linarith only [hexp])
      (show 0≤1/2-21*t by linarith [h.small]) (h.pos k),sq_nonneg t]
  constructor
  · linarith only [h.energy' k,h.gap_plain k,h₁,h.tp]
  · linarith only [h.energy' k,hv,h₁]

lemma critical {j k : ℕ} {a : ℝ} (ha : 0 < a) (ht : a^2=t) (hj : j*d=a)
    (hv : 1/4-2*t ≤ v k) (hk : 2*R-14*t ≤ J v d k) :
    v j ≤ 3/8 + 64*a := by
  have hjk : j ≤ k := by
    by_contra! hh
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh.le) h.dp.le
    nlinarith [h.Jtop k,h.small,R_lower]
  obtain ⟨hu,hd⟩ := h.close hv hk
  by_contra! hh
  have ha' : a ≤ 1 := by nlinarith [h.small]
  have he : v k * exp (J v d k) + 41*a ≤ v j := by nlinarith
  have hg := h.gap_early hjk (by linarith : 0 ≤ 41*a) he (by linarith)
  rw [hj] at hg
  nlinarith [h.tp]

lemma I_bound (j : ℕ) : I j ≤ (j:ℝ)*d := by
  have h₀ : 1 ≤ 2*(1-t) := by linarith [h.small]
  have hn := h.dp
  by_cases hi : 0 ≤ I j
  · linarith [mul_le_mul_of_nonneg_left h₀ hi,h.Jtop j,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hn.le,h.Jinfo j]
  · exact (le_of_not_ge hi).trans (by positivity)

lemma step_critical {j k l : ℕ} {a : ℝ} (ha : 0 < a) (ht : a^2=t)
    (hj : j*d=a) (hl : (l:ℝ)*d=t)
    (hv : 1/4-2*t ≤ v k) (hk : R-6*t ≤ I (k+l)) :
    v j ≤ 3/8 + 64*a := by
  apply h.critical ha ht hj hv
  have he := h.Jinc k l
  rw [hl] at he
  nlinarith only [h.tp,he,h.Jinfo (k+l),sq_nonneg t,
    mul_le_mul_of_nonneg_right R_upper h.tp.le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*(1-t) by linarith [h.small])]
#print axioms step_critical
end Curve
end MM.MC
