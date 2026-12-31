import SpCLimit
open MeasureTheory Filter Real Topology
open scoped RealInnerProductSpace
noncomputable section
namespace SL

lemma cap_upper (t : ℝ) (ht : 0<t) (ht1 : t<1) (r : ℝ) (hr : √(1-t^2)<r) :
    ∃ C : ℝ, 0<C ∧ ∀ n, 0<n → ∀ e : E n, ‖e‖=1 →
      volume.real (Sector t {e}) ≤ C * (r^n * ballVol n) := by
  have hr0 : 0 < r := (sqrt_nonneg _).trans_lt hr
  have hd : 0 < r^2-(1-t^2) := sub_pos.mpr ((Real.sqrt_lt' hr0).mp hr)
  obtain ⟨s, hs, hc⟩ := cap_grid _ (sqrt_pos_of_pos hd)
  refine ⟨s.card, by positivity, ?_⟩
  intro n hn e he
  rw [← cap_ball_volume _ hn _ hr0.le]
  refine cap_shift measure_ball_lt_top.ne s (fun y => (-y) • e) ?_
  intro x hx
  have hu := hx.1
  have hz := hx.2 e rfl
  have hi : |⟪x,e⟫| ≤ 1 := (abs_real_inner_le_norm x e).trans (by rwa [he, mul_one])
  obtain ⟨y, hy, hxy⟩ := hc _ hi
  refine ⟨y,hy,?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : (⟪x,e⟫ - y)^2 < r^2 - (1-t^2) := by
    rw [← sq_abs]
    exact (Real.lt_sqrt (abs_nonneg _)).mp hxy
  have hzi : (t*‖x‖)^2 ≤ ⟪x,e⟫^2 := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow] at hzi
  have hsq' : ‖x‖^2 - ⟪x,e⟫^2 ≤ 1-t^2 := by
    have h1 : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
    have h2 : t^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  apply lt_of_pow_lt_pow_left₀ 2 hr0.le
  rw [cap_shift_eq e x he, ← sub_eq_add_neg]
  linarith

lemma cap_lower (t : ℝ) (ht : 0<t) (r : ℝ) (hr0 : 0<r) (hr : r<√(1-t^2)) :
    ∃ C : ℝ, 0<C ∧ ∀ n, 0<n → ∀ e : E n, ‖e‖=1 →
      r^n * ballVol n ≤ C * volume.real (Sector t {e}) := by
  have hrt : r^2 < 1-t^2 := (Real.lt_sqrt hr0.le).mp hr
  let q := √(1-r^2)
  have hq : t < q := (Real.lt_sqrt ht.le).mpr (by linarith)
  have hqs : q^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  obtain ⟨s,hs,hc⟩ := cap_grid ((q-t)/2) (by linarith)
  refine ⟨s.card, by positivity, ?_⟩
  intro n hn e he
  rw [← cap_ball_volume _ hn _ hr0.le]
  have hb : volume (Sector t {e}) ≠ ⊤ := by
    have hu : Sector t {e} ⊆ Metric.closedBall (0:E n) 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.1
    exact ((measure_mono hu).trans_lt measure_closedBall_lt_top).ne
  refine cap_shift hb s (fun y => ((q+t)/2-y) • e) ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hr1 : r < 1 := by nlinarith
  have hi : |⟪x,e⟫| ≤ 1 := (abs_real_inner_le_norm x e).trans (by rw [he,mul_one]; linarith)
  obtain ⟨y,hy,hxy⟩ := hc _ hi
  let w := (q+t)/2-y
  have hxy' := abs_lt.mp hxy
  have ht' : t < ⟪x,e⟫+w := by unfold w; linarith
  have hq' : ⟪x,e⟫+w < q := by unfold w; linarith
  have hz : ‖x+w • e‖ ≤ 1 := by
    have hsq : (⟪x,e⟫+w)^2 ≤ q^2 := pow_le_pow_left₀ (ht.trans ht').le hq'.le 2
    have hsx : ‖x‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
    have hu := cap_shift_eq e x he w
    nlinarith [sq_nonneg ⟪x,e⟫]
  refine ⟨y,hy,hz,?_⟩
  intro z hze
  have hzeq : z = e := hze
  subst z
  change t * ‖x+w • e‖ ≤ ⟪x+w • e,e⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  exact (mul_le_of_le_one_right ht.le hz).trans ht'.le

theorem capLimit (t : ℝ) (ht : 0<t) (ht1 : t<1) (e : ∀ n, E n)
    (he : ∀ n, 0<n → ‖e n‖=1) :
    Tendsto (fun n : ℕ => (volume.real (Sector t {e n}) / ballVol n) ^ (1/(n:ℝ)))
      atTop (𝓝 √(1-t^2)) := by
  have h0 : 0 < √(1-t^2) := sqrt_pos_of_pos (by nlinarith)
  have hpow (C : ℝ) (hC : 0<C) :
      Tendsto (fun n : ℕ => C ^ (1 / (n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl hC.ne')
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, h1, hr⟩ := exists_between (max_lt ha h0)
    obtain ⟨ar, hr0⟩ := max_lt_iff.mp h1
    obtain ⟨C, hC, h⟩ := cap_lower t ht r hr0 hr
    have hu := (hpow C hC).mul (tendsto_const_nhds (x := a))
    rw [one_mul] at hu
    filter_upwards [hu.eventually (gt_mem_nhds ar), eventually_gt_atTop 0] with n hl hn
    have hi : r^n ≤ C * (volume.real (Sector t {e n}) / ballVol n) := by
      rw [← mul_div_assoc, le_div_iff₀ (ballVol_pos n hn)]
      exact h n hn (e n) (he n hn)
    have hb : 0 ≤ volume.real (Sector t {e n}) / ballVol n :=
      div_nonneg measureReal_nonneg (ballVol_pos n hn).le
    have hj := Real.rpow_le_rpow (by positivity) hi (show (0:ℝ) ≤ 1/(n:ℝ) by positivity)
    rw [Real.mul_rpow hC.le hb, one_div, Real.pow_rpow_inv_natCast hr0.le hn.ne',
      ← one_div] at hj
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hl hj) (Real.rpow_nonneg hC.le _)
  · intro a ha
    obtain ⟨r, hr, ra⟩ := exists_between ha
    have hr0 := h0.trans hr
    obtain ⟨C, hC, h⟩ := cap_upper t ht ht1 r hr
    have hu := (hpow C hC).mul (tendsto_const_nhds (x := r))
    rw [one_mul] at hu
    filter_upwards [hu.eventually (gt_mem_nhds ra), eventually_gt_atTop 0] with n hl hn
    have hi : volume.real (Sector t {e n}) / ballVol n ≤ C * r^n := by
      rw [div_le_iff₀ (ballVol_pos n hn), mul_assoc]
      exact h n hn (e n) (he n hn)
    have hb : 0 ≤ volume.real (Sector t {e n}) / ballVol n :=
      div_nonneg measureReal_nonneg (ballVol_pos n hn).le
    have hj := Real.rpow_le_rpow hb hi (show (0:ℝ) ≤ 1/(n:ℝ) by positivity)
    rw [Real.mul_rpow hC.le (by positivity), one_div,
      Real.pow_rpow_inv_natCast hr0.le hn.ne', ← one_div] at hj
    exact lt_of_le_of_lt hj hl
#print axioms SL.capLimit
end SL
