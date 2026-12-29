import VASlices
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP

theorem cap_upper : CapUpper := by
  intro t w a ht ht' hw hw' hu ha
  have hv : 0 < 1-t^2 := hw.trans hw'
  obtain ⟨d,δ,hd,hδ,hδ',hd',hρ,hdw⟩ := VA.params hv hw hw' hu ha
  obtain ⟨K,hK,hk⟩ := C.lower hd.le (Real.exp_pos _) hρ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [MC.linear K (show 0 < a/2 by positivity)] with n hn
  intro ι _ x p hp hx hb g hg
  have h1 : K ≤ exp (n*(a/2)) := by linarith [Real.add_one_le_exp (n*(a/2))]
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((n:ℝ)*(log w/2-log (1-t^2)/2-a/4)))
  refine (VA.slice_avg hp hx ht hv hg hd hd' hdw hb hK hk).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

#print axioms cap_upper
end MM.DP
