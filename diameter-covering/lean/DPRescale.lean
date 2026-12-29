import DPInterfaces
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] {n : ℕ} {W r h R M K : ℝ}
variable {x : ι → E n} {p q : ι → ℝ}

def Thin (x : ι → E n) (p : ι → ℝ) (r M : ℝ) :=
  ∀ z : E n, (∑ i, if ‖x i-z‖^2 ≤ r then p i else 0) ≤ M

lemma thin_mono (hp : Law p) (hl : Thin x p r M) (hr : R ≤ r) (hm : M ≤ K) : Thin x p R K := by
  intro z
  refine le_trans ?_ ((hl z).trans hm)
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | rfl | exact hp.nonneg _ | linarith

lemma sky_dist (hw : 0<W) (x : E n) (z : E (n+1)) :
    ‖x-tail (√W • z)‖^2 ≤ W*‖sky W x - z‖^2 := by
  have ht := tail_norm (√W • (sky W x - z))
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hw.le,smul_sub,
    show √W • sky W x = top W x by
      rw [sky,smul_smul,mul_inv_cancel₀ (by positivity),one_smul],
    tail_sub,show tail (top W x) = x from tail_put _ _] at ht
  exact ht

lemma push_thin (hp : Law p) (hq : Law q) (hM : ∀ i, q i ≤ K*p i)
    {a : E n} {y : ι → E (n+1)} (hy : ∀ i, 0<q i → y i = sky W (x i-a))
    (hw : 0<W) (hk : 0≤K) (hr : W*R ≤ r) (hl : Thin x p r M) :
    Thin y q R (K*M) := by
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl (a+tail (√W • z))) hk)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi hj hj
  · exact hM i
  · rcases (hq.nonneg i).eq_or_lt with h₀|h₀
    · rw [←h₀,mul_zero]
    rw [hy i h₀] at hi
    have hd := (sky_dist hw (x i-a) z).trans ((mul_le_mul_of_nonneg_left hi hw.le).trans hr)
    rw [sub_sub] at hd
    exact (hj hd).elim
  · exact mul_nonneg hk (hp.nonneg _)
  · simp

lemma caps_of_thin {δ : ℝ} (hq : Law q) (hx : ∀ i, ‖x i‖=1)
    (hr : 0≤h) (he : h=√(1/3)+δ) (hl : Thin x q (1-h^2) M)
    (hm : M ≤ exp (n*(log (2/3)/2+δ))) :
    Caps x q δ := by
  intro z hz
  refine le_trans ?_ ((hl (h • z)).trans hm)
  apply Finset.sum_le_sum
  intro i _
  rw [←he]
  split_ifs with hi hj hj
  · rfl
  · apply (hj ?_).elim
    rw [norm_sub_sq_real,hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hz,
      real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hi hr]
  · exact hq.nonneg _
  · rfl
#print axioms push_thin
end MM.DP
