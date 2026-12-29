import VAMass
noncomputable section
open Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace
namespace MM.DP.VA
variable {n : ℕ} {ι : Type} [Fintype ι] {x : ι → E n} {p : ι → ℝ} {t U L b K a : ℝ}

theorem diam_hot {δ : ℝ} (h : ∀ g h : E n, ‖g‖ ≤ 1 → ‖h‖ ≤ 1 →
    ‖g+h‖ < δ → L < mass x p t g → L < mass x p t h → False) (hd : 0 < δ) :
    ∀ g ∈ hot x p t L, ∀ h ∈ hot x p t L, dist g h ≤ √(4-(min δ 1)^2) := by
  rintro g ⟨hg,hg'⟩ y ⟨hy,hy'⟩
  rw [mem_closedBall,dist_zero_right] at hg hy
  have h1 : min δ 1 ≤ ‖g+y‖ := (min_le_left _ _).trans
    (le_of_not_gt fun hh => h _ _ hg hy hh hg' hy')
  have h2 := pow_le_pow_left₀ (show (0:ℝ) ≤ min δ 1 from le_min hd.le zero_le_one) h1 2
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [norm_add_sq_real] at h2
  rw [norm_sub_sq_real]
  linarith [pow_le_pow_left₀ (norm_nonneg g) hg 2,pow_le_pow_left₀ (norm_nonneg y) hy 2]

theorem estimate (hp : Law p) (hx : ∀ i, ‖x i‖ = 1) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hm : ∀ g, ‖g‖ ≤ 1 → mass x p t g ≤ U)
    (hV : volume.real (hot x p t L) ≤ exp (-(n:ℝ)*a)*C.vol n) (hK : 0 ≤ K)
    (hk : ∀ v : E n, ‖v‖ = 1 → exp b^n * C.vol n ≤ K * volume.real (C.slice v t)) :
    exp (n*b) ≤ K*(L + exp (-(n:ℝ)*a)*U) := by
  apply le_of_mul_le_mul_right _ (C.vol_pos n)
  calc
    _ = ∑ i, (exp b^n * C.vol n) * p i := by rw [←Finset.mul_sum,hp.total,mul_one,exp_nat_mul]
    _ ≤ K * ∑ i, volume.real (C.slice (x i) t) * p i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hk _ (hx i)) (hp.nonneg i)
    _ ≤ K * (C.vol n * L + (exp (-(n:ℝ)*a)*C.vol n)*U) :=
      mul_le_mul_of_nonneg_left ((upper hL hm).trans
        (add_le_add_left (mul_le_mul_of_nonneg_right hV hU) _)) hK
    _ = _ := by ring

theorem impossible {δ α F : ℝ} (hα : 0 < α) (hd : 4*α ≤ δ)
    (ha : 4*α ≤ a) (hn : 2*K ≤ n*α) (hK : 0 ≤ K) :
    K*(exp (n*(F-δ)) + exp (-(n:ℝ)*a)*exp (n*(F+α))) < exp (n*(F-α)) := by
  have h1 : exp (n*(F-δ)) ≤ exp (n*(F-2*α)) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h2 : exp (-(n:ℝ)*a)*exp (n*(F+α)) ≤ exp (n*(F-2*α)) := by
    rw [←exp_add,exp_le_exp]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h3 : 2*K < exp (n*α) := by linarith [Real.add_one_le_exp (n*α)]
  calc
    _ ≤ K*(exp (n*(F-2*α))+exp (n*(F-2*α))) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
    _ = (2*K)*exp (n*(F-2*α)) := by ring
    _ < exp (n*α)*exp (n*(F-2*α)) := mul_lt_mul_of_pos_right h3 (exp_pos _)
    _ = _ := by rw [←exp_add];congr 1;ring
end MM.DP.VA
