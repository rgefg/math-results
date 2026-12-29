import DPCurve
open Real Filter
noncomputable section
namespace MM.DP
set_option maxHeartbeats 1600000

lemma tune {w δ : ℝ} (hw : 0<w) (hw' : w≤2/3) (hd : 0<δ) :
    ∃ t β : ℝ, 0<t ∧ t<1 ∧ 0<β ∧ w<1-t^2 ∧ 1-t^2<2*w ∧
      (2/3:ℝ)*(1-t^2)+2*t*β ≤ w ∧
      log w/2-log (1-t^2)/2+β ≤ log (2/3)/2+δ/2 ∧
      (1-t^2)*(1-(√(1/3:ℝ)+δ)^2) ≤ w-β := by
  let j := 3*w/2
  have hj : 0<j := by unfold j; positivity
  have hl : max w (j*exp (-δ/2)) < j := by
    apply max_lt
    · unfold j;linarith
    · exact mul_lt_of_lt_one_right hj (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨v,hv,hv'⟩ := exists_between hl
  have hv₀ : w<v := (le_max_left _ _).trans_lt hv
  have hv₁ : 0<v := hw.trans hv₀
  have hv₂ : v<1 := by unfold j at hv'; linarith
  let t := √(1-v)
  have ht : 0<t := Real.sqrt_pos.mpr (by linarith)
  have ht₂ : 1-t^2=v := by unfold t; rw [Real.sq_sqrt (by linarith)]; ring
  have ht' : t<1 := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < j * exp (-δ/2))
    ((le_max_right _ _).trans hv.le)
  rw [Real.log_mul hj.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hjlog : log j = log w - log (2/3) := by
    rw [show j = w/(2/3) by unfold j; ring,Real.log_div hw.ne' (by norm_num)]
  let β := min (δ/4) ((w-2/3*v)/2)
  have hβ : 0<β := by
    apply lt_min (by positivity)
    unfold j at hv';linarith
  have hb : β≤δ/4 := min_le_left _ _
  have hb' : β≤(w-2/3*v)/2 := min_le_right _ _
  refine ⟨t,β,ht,ht',hβ,?_,?_,?_,?_,?_⟩ <;> rw [ht₂]
  · exact hv₀
  · unfold j at hv';linarith
  · nlinarith [mul_le_mul_of_nonneg_right ht'.le hβ.le]
  · linarith
  · have hsq : 1-(√(1/3:ℝ)+δ)^2 ≤ 2/3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤1/3),Real.sqrt_nonneg (1/3:ℝ)]
    linarith only [hβ,hb',mul_le_mul_of_nonneg_left hsq hv₁.le]

lemma rate_pay {w v β δ ε n : ℝ}
    (hl : log w/2-log v/2+β ≤ log (2/3)/2+δ/2) (hd : 0<δ)
    (he : ε ≤ δ/4) (hn : 1≤n*(δ/4)) :
    exp (-(n*(log v/2-β))) * exp (n*(log w/2+ε)) ≤
      exp ((n+1)*(log (2/3)/2+δ)) := by
  have hn₀ : 0≤n := by nlinarith
  have hq : -1 ≤ log (2/3)/2 := by
    rw [show (2/3:ℝ)=(3/2)⁻¹ by norm_num,Real.log_inv]
    have := MC.R_upper
    unfold MC.R at this
    linarith
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hn₀,mul_le_mul_of_nonneg_left he hn₀,hn,hq,hd]
#print axioms tune
end MM.DP
