import DASlice
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.SO
open MC

theorem expand_two (s ε : ℝ) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → ∀ A r : ℝ, s ≤ r → r ≤ 2*s →
      Light x p s (exp (-(n:ℝ)*A)) → Light x p r (exp (-(n:ℝ)*(A-log (r/s)/2-ε))) := by
  have hη : 0 < 1-exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨K,hK,hk⟩ := DA.uniform_lower (show 0 < (1-exp (-ε))/2 by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),MC.linear K (show 0 < ε/2 by positivity)] with n hn hn'
  intro ι _ x p hp A r hr hr' hb g
  rcases hr.eq_or_lt with h|h
  · subst r
    refine (hb g).trans (Real.exp_le_exp.mpr ?_)
    rw [div_self hs.ne',log_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hr₀ : 0 < r := hs.trans h
  have h1 : 0 < 1-s/r := sub_pos.mpr ((div_lt_one hr₀).mpr h)
  have h2 : (1:ℝ)/2 ≤ s/r := (le_div_iff₀ hr₀).mpr (by linarith)
  let d := √(1-s/r)
  let b := -(log (r/s)/2)-ε/2
  have hd : 0 < d := Real.sqrt_pos.mpr h1
  have hd2 : d^2 = 1-s/r := Real.sq_sqrt h1.le
  have hd' : d^2 ≤ 1/2 := by linarith
  have hw : (1-d^2)*r ≤ s := by rw [hd2,sub_sub_cancel,div_mul_cancel₀ _ hr₀.ne']
  have hρ : exp b ^ 2 = s/r*exp (-ε) := by
    rw [sq,← Real.exp_add,show b+b= -log (r/s)+ -ε by unfold b; ring,Real.exp_add,
      Real.exp_neg,Real.exp_log (by positivity),inv_div]
  have hm : d^2 + exp b ^ 2 + (1-exp (-ε))/2 ≤ 1 := by
    rw [hρ,hd2]
    linarith [mul_le_mul_of_nonneg_right h2 hη.le]
  have ht := DA.ball_avg hp hn hr₀ hd hd' hw hb hK (hk hd.le (exp_pos b) hm) g
  have hK' : K ≤ exp (n*(ε/2)) := by linarith [Real.add_one_le_exp (n*(ε/2))]
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((n:ℝ)*b))
  refine ht.trans ((mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  congr 1
  unfold b
  ring

theorem expand : Expand := by
  intro s ε hs he
  filter_upwards [expand_two s ε hs he] with n hn
  intro ι _ x p hp A r hr hr'
  exact hn x p hp A r hr (by linarith)

#print axioms expand
end MM.SO
