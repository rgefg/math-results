import DPRescale
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] {n : ℕ} {v t w β : ℝ}
variable {x y g h : E n}

lemma sky_lower (hv : 0<v) (hx : ‖x‖^2≤v) (hy : ‖y‖^2≤v)
    (hl : -(1/3:ℝ)*v ≤ ⟪x,y⟫) : -(1/3:ℝ) ≤ ⟪sky v x, sky v y⟫ := by
  have hd := put_dist (√(v-‖x‖^2)) (√(v-‖y‖^2)) x y
  change ‖top v x-top v y‖^2 = _ at hd
  rw [norm_sub_sq_real,top_norm hx,top_norm hy,norm_sub_sq_real] at hd
  have hm : 0 ≤ √(v-‖x‖^2)*√(v-‖y‖^2) := by positivity
  rw [sky,sky,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      ←mul_inv,←sq,Real.sq_sqrt hv.le,inv_mul_eq_div,le_div_iff₀ hv]
  nlinarith only [hm,hd,hl,Real.sq_sqrt (sub_nonneg.mpr hx),Real.sq_sqrt (sub_nonneg.mpr hy)]

lemma residue (hx : ‖x‖=1) (hg : ‖g‖ ≤ 1) (ht : 0<t)
    (hxg : t<⟪x,g⟫) : ‖x-t • g‖^2 ≤ 1-t^2 := by
  rw [norm_sub_sq_real,hx,norm_smul,Real.norm_eq_abs,abs_of_pos ht,real_inner_smul_right]
  have hm : t*‖g‖ ≤ t := mul_le_of_le_one_right ht.le hg
  nlinarith only [pow_le_pow_left₀ (by positivity) hm 2,mul_le_mul_of_nonneg_left hxg.le ht.le]

lemma opposite_pair (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hgh : ‖g+h‖ < β)
    (ht : 0<t) (hv : 0<1-t^2) (hxg : t<⟪x,g⟫) (hyh : t<⟪y,h⟫)
    (hd : w-1 ≤ ⟪x,y⟫)
    (hs : (2/3:ℝ)*(1-t^2)+2*t*β ≤ w) :
    -(1/3:ℝ) ≤ ⟪sky (1-t^2) (x-t • g),sky (1-t^2) (y-t • h)⟫ := by
  apply sky_lower hv (residue hx hg ht hxg) (residue hy hh ht hyh)
  have h₁ := (abs_le.mp (abs_real_inner_le_norm x (g+h))).2
  rw [hx,one_mul,inner_add_right] at h₁
  have h₂ := (abs_le.mp (abs_real_inner_le_norm y (g+h))).2
  rw [hy,one_mul,inner_add_right,real_inner_comm g y] at h₂
  have h₃ := (abs_le.mp (abs_real_inner_le_norm g h)).1
  have h₄ : -1 ≤ ⟪g,h⟫ := by
    linarith [mul_le_mul hg hh (norm_nonneg h) zero_le_one]
  rw [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right]
  linarith only [hs,hd,mul_le_mul_of_nonneg_left h₄ (sq_nonneg t),
    mul_le_mul_of_nonneg_left (show ⟪x,h⟫≤β-t by linarith) ht.le,
    mul_le_mul_of_nonneg_left (show ⟪g,y⟫≤β-t by linarith) ht.le]

theorem restrict {x : ι → E n} {p : ι → ℝ} {L : ℝ} (hp : Law p)
    (hm : exp (-L) < mass x p t g) :
    ∃ (q : ι → ℝ) (j : ι → ι), Law q ∧ (∀ i, q i ≤ exp L*p i) ∧
      (∀ i, 0<q i → j i=i) ∧ ∀ i, t<⟪x (j i),g⟫ := by
  let W := fun i => if t<⟪x i,g⟫ then p i else 0
  let M := ∑ i,W i
  have hm' : exp (-L)<M := hm
  have hM := (exp_pos _).trans hm'
  let q := fun i => W i/M
  have hq : Law q := by
    constructor
    · intro i
      refine div_nonneg ?_ hM.le
      unfold W
      split_ifs
      · exact hp.nonneg _
      · exact le_rfl
    · unfold q
      rw [←Finset.sum_div]
      exact div_self hM.ne'
  have hh (i : ι) (h : 0<q i) : t<⟪x i,g⟫ := by
    by_contra h'
    simp only [q,W,if_neg h',zero_div,lt_self_iff_false] at h
  obtain ⟨k,hk⟩ := hq.some_pos
  let j := fun i => if 0<q i then i else k
  refine ⟨q,j,hq,?_,fun _ h => if_pos h,fun i => hh _ ?_⟩
  · intro i
    rcases (hq.nonneg i).eq_or_lt with h|h
    · rw [←h]; exact mul_nonneg (exp_pos _).le (hp.nonneg i)
    change W i / M ≤ _
    rw [show W i=p i from if_pos (hh i h),div_le_iff₀ hM]
    have h₁ := mul_le_mul_of_nonneg_left hm'.le (exp_pos L).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ (hp.nonneg i)]
  · unfold j
    split_ifs <;> assumption
#print axioms opposite_pair
end MM.DP
