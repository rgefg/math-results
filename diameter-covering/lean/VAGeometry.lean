import DPUpper
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP.VA
variable {n : ℕ} {t w a d v δ : ℝ}

theorem params (hv : 0 < v) (hw : 0 < w) (hw' : w < v) (hu : v < 2*w) (ha : 0<a) :
    ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧ δ ≤ a/4 ∧ d^2 ≤ 1/2 ∧
      d^2 + exp (log w/2-log v/2-a/4)^2 < 1 ∧ (1-d^2)*v ≤ w-δ := by
  let b := exp (log w/2-log v/2-a/4)
  have h1 : b^2 < w/v := by
    rw [show b^2 = exp (log w-log v-a/2) by unfold b;rw [sq,←Real.exp_add];congr 1;ring]
    exact (Real.exp_lt_exp.mpr (show log w-log v-a/2 < log w-log v by linarith)).trans_eq
      (by rw [exp_sub,exp_log hw,exp_log hv])
  have h2 : (1:ℝ)/2 < w/v := (lt_div_iff₀ hv).mpr (by linarith)
  obtain ⟨u,hu₀,hu₁⟩ := exists_between (max_lt h1 h2)
  have hu₂ : 0 < 1-u := sub_pos.mpr (hu₁.trans ((div_lt_one hv).mpr hw'))
  refine ⟨√(1-u),min (a/4) (w-u*v),sqrt_pos.mpr hu₂,
    lt_min (by positivity) (sub_pos.mpr ((lt_div_iff₀ hv).mp hu₁)),min_le_left _ _,?_⟩
  obtain ⟨h3,h4⟩ := max_lt_iff.mp hu₀
  rw [sq_sqrt hu₂.le]
  exact ⟨by linarith,show 1-u+b^2<1 by linarith,
    by linarith [min_le_right (a/4) (w-u*v)]⟩

theorem gap {g x : E n} (ht : 0 < t) (hx : ‖x‖ = 1)
    (hg : ‖g‖ ≤ 1) (h : t < ⟪x,g⟫) :
    ‖x-t • g‖^2 ≤ 1-t^2 := by
  rw [norm_sub_sq_real,hx,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith [mul_lt_mul_of_pos_left h ht,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hg 2) (sq_nonneg t)]

theorem catch_point {y u z : E n} (hv : 0 < v) (hd : 0 < d) (hd' : d^2 ≤ 1/2)
    (hy : ‖y‖^2 ≤ v) (hu : y = ‖y‖ • u) (hz : z ∈ C.slice u d) :
    ‖y - (d*√v) • z‖^2 ≤ (1-d^2)*v := by
  have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz.1
  have h1 : ‖y‖*d ≤ ⟪y,z⟫ := by
    conv_rhs => rw [hu,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_of_lt hz.2) (norm_nonneg _)
  have hr := Real.le_sqrt_of_sq_le hy
  have h2 : 0 ≤ (√v - ‖y‖) * ((1-2*d^2)*√v + ‖y‖) :=
    mul_nonneg (sub_nonneg.mpr hr)
      (add_nonneg (mul_nonneg (by linarith) (sqrt_nonneg _)) (norm_nonneg _))
  have h3 : d^2*v*‖z‖^2 ≤ d^2*v := mul_le_of_le_one_right (by positivity)
    (by simpa using pow_le_pow_left₀ (norm_nonneg z) hn 2)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,
    sq_sqrt hv.le]
  have hs := Real.sq_sqrt hv.le
  linear_combination h2 + 2*d*√v*h1 + h3 + (1-2*d^2)*hs
end MM.DP.VA
