import SOCouple
noncomputable section
open Real
namespace MM.SO
open MC MC.Curve
set_option maxHeartbeats 1200000
variable {v w I H : ℕ → ℝ} {d t Q : ℝ} {k i : ℕ}
variable (h : Curve v I d t) (g : Curve w H d t)

def D (v w : ℕ → ℝ) (d : ℝ) (i : ℕ) := max (J v d i) (J w d i)
lemma D_comm (v w : ℕ → ℝ) (d : ℝ) : D v w d = D w v d := by
  ext i
  exact max_comm _ _

include h g
lemma step_one (hh : D v w d (i+1) = J v d (i+1)) (hi : i ≤ k)
    (hw : Q ≤ w k*exp (J w d k)) (hq : 0 ≤ Q) :
    Q*exp (-D v w d i) - Q*exp (-D v w d (i+1)) ≤ d*(v i*w i) := by
  have he : Q * exp (-D v w d i) ≤ w i := by
    refine le_trans ?_ (g.backwards hi)
    rw [sub_eq_add_neg,exp_add,←mul_assoc]
    exact mul_le_mul hw (exp_le_exp.mpr (neg_le_neg (le_max_right _ _))) (exp_pos _).le
      (mul_nonneg (g.pos _) (exp_pos _).le)
  have hj : D v w d (i+1) ≤ D v w d i + d*v i := by
    rw [hh,J,Finset.sum_range_succ,mul_add]
    exact add_le_add_right (le_max_left (J v d i) (J w d i)) _
  have hl : Q*exp (-D v w d i) * (-(d*v i)+1) ≤ Q*exp (-D v w d (i+1)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)) ?_
    rw [mul_assoc,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hj])) hq
  nlinarith only [hl,mul_le_mul_of_nonneg_left he (mul_nonneg h.dp.le (h.pos i))]

lemma mixed_sum (hv : Q ≤ v k*exp (J v d k)) (hw : Q ≤ w k*exp (J w d k))
    (hq : 0 ≤ Q) : Q - Q*exp (-D v w d k) ≤ M v w d k := by
  have hst (i : ℕ) (hi : i ∈ Finset.range k) :
      Q*exp (-D v w d i) - Q*exp (-D v w d (i+1)) ≤ d*(v i*w i) := by
    have hi' := (Finset.mem_range.mp hi).le
    rcases le_total (J w d (i+1)) (J v d (i+1)) with h₁|h₁
    · exact step_one h g (max_eq_left h₁) hi' hw hq
    · rw [D_comm v w d,mul_comm (v i)]
      exact step_one g h (max_eq_left h₁) hi' hv hq
  have he := Finset.sum_le_sum hst
  rw [Finset.sum_range_sub' (fun i => Q*exp (-D v w d i)),←Finset.mul_sum,
    show D v w d 0=0 by simp [D,J],neg_zero,exp_zero,mul_one] at he
  exact he

omit h g in
lemma slack {X Z : ℝ} (hx : 0 ≤ X) (hZ : 0 ≤ Z) (ht₀ : 0<t) (ht₁ : t ≤ 1/1000)
    (hb : X + (1-t)^2*Z ≤ 1/4) : X + Z ≤ 1/4+2*t := by
  have ht : 1/4 ≤ (1-t)^2 := by nlinarith
  have hz : Z ≤ 1 := by linarith [mul_le_mul_of_nonneg_right ht hZ]
  linarith only [hb,mul_nonneg (sq_nonneg t) hZ,mul_le_mul_of_nonneg_left hz ht₀.le]

lemma joint_simple (hj : Joint v w d t) (k : ℕ) :
    v k + w k + (S v d k + S w d k + 2*M v w d k) ≤ 1/4 + 2*t := by
  let Z := S v d k + S w d k + 2*M v w d k
  have hZ : 0 ≤ Z := by
    have hm : 0 ≤ M v w d k := mul_nonneg h.dp.le (Finset.sum_nonneg
      (fun i _ => mul_nonneg (h.pos i) (g.pos i)))
    exact add_nonneg (add_nonneg (h.sn k) (g.sn k)) (by positivity)
  exact slack (add_nonneg (h.pos _) (g.pos _)) hZ h.tp h.small (hj k)

def T (t : ℝ) := 2*R-40*t
def F (t : ℝ) := exp (2*R-41*t)/16
omit h g in
lemma F_lower (t : ℝ) (ht : 0 ≤ t) : 3/32-4*t ≤ F t := by
  rw [F,R,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),sub_eq_add_neg _ (41*t),exp_add,
      Real.exp_log (by norm_num : (0:ℝ)<3/2)]
  linarith [Real.add_one_le_exp (-(41*t))]

lemma rigid_bound (hj : Joint v w d t) (hk : T t-t/2 ≤ D v w d k)
    (hv : F t ≤ v k*exp (J v d k)) (hw : F t ≤ w k*exp (J w d k)) :
    v k + S v d k ≤ 3/32+14*t ∧ w k + S w d k ≤ 3/32+14*t := by
  have hf : F t*exp (-D v w d k) ≤ 1/16 := by
    rw [F,div_mul_eq_mul_div,←exp_add]
    unfold T at hk
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [h.tp])) (by norm_num)
  have hf' : 0≤F t := by unfold F;positivity
  have he := mixed_sum h g hv hw hf'
  have hh := joint_simple h g hj k
  constructor <;> linarith [F_lower t h.tp.le, h.gap_plain k,g.gap_plain k]

#print axioms rigid_bound
end MM.SO
