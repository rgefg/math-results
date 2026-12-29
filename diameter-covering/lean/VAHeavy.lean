import VABound
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP

theorem heavy (h : SmallVolume) : HeavyOpposites := by
  intro t δ ht ht' hδ
  have h1 : 0 < min δ 1 := lt_min hδ one_pos
  have h2 : (min δ 1)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ h1.le (min_le_right δ 1) 2
  have hd : 0 < 4-(min δ 1)^2 := by linarith
  obtain ⟨a,ha,hV⟩ := h _ (Real.sqrt_pos.mpr hd) ((Real.sqrt_lt hd.le (by norm_num :
    (0:ℝ) ≤ 2)).mpr (by nlinarith [sq_pos_of_pos h1]))
  let α := min a δ/4
  have hα : 0 < α := by unfold α;positivity
  have hA : 4*α ≤ a := by unfold α;linarith [min_le_left a δ]
  have hD : 4*α ≤ δ := by unfold α;linarith [min_le_right a δ]
  let F := log (1-t^2)/2
  have hr : t^2 + exp (F-α)^2 < 1 := by
    rw [sq (exp _),← Real.exp_add,← lt_sub_iff_add_lt']
    exact (Real.exp_lt_exp.mpr (show F-α+(F-α) < log (1-t^2) by unfold F;linarith)).trans_eq
      (Real.exp_log (by nlinarith : 0 < 1-t^2))
  obtain ⟨K,hK,hk⟩ := C.lower ht.le (Real.exp_pos _) hr
  refine ⟨α,hα,?_⟩
  filter_upwards [hV,MC.linear (2*K) hα] with n hn hn'
  intro ι _ x p hp hx hm
  by_contra hh
  have hx' : ∀ g y : E n, ‖g‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g+y‖ < δ →
      exp (n*(F-δ)) < mass x p t g → exp (n*(F-δ)) < mass x p t y → False :=
    fun g y hg hy hgy hmg hmy => hh ⟨g,y,hg,hy,hgy,hmg,hmy⟩
  have hb := hn _ (VA.diam_hot hx' hδ)
  have hs := VA.estimate hp hx (Real.exp_pos _).le (Real.exp_pos _).le hm hb hK hk
  exact (VA.impossible (F:=F) hα hD hA hn' hK).not_le hs

#print axioms heavy
end MM.DP
