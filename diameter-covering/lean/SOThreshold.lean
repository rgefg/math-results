import SOSum
import SOGrid
noncomputable section
open Real
namespace MM.SO
open MC MC.Curve 
set_option maxHeartbeats 1200000
variable {v w I H : ℕ → ℝ} {d t Q : ℝ} {N l k i : ℕ}

lemma threshold {Z : ℕ → ℝ} (h₀ : Z 0 = 0) (hp : 0<Q)
    (hi : ∀ r : ℕ, Z ((r+1)*l) ≤ Z (r*l)+t/2) (hn : Q < Z (N*l)) :
    ∃ r ≤ N, Q-t/2 ≤ Z (r*l) ∧ Z (r*l) ≤ Q := by
  have hx : ∃ r : ℕ, Q < Z (r*l) := ⟨N,hn⟩
  classical
  obtain ⟨r,hr,h,hmin⟩ : ∃ r : ℕ, r ≤ N ∧ Q < Z (r*l) ∧
      (∀ z : ℕ, z < r → ¬ Q < Z (z*l)) :=
    ⟨Nat.find hx,Nat.find_min' hx hn,Nat.find_spec hx,fun z hz => Nat.find_min hx hz⟩
  cases r with
  | zero => rw [zero_mul,h₀] at h;linarith
  | succ r =>
    refine ⟨r,by omega,?_,le_of_not_gt (hmin r (Nat.lt_succ_self r))⟩
    linarith [hi r]

lemma Jmin (h : Curve v I d t) (k : ℕ) : (k:ℝ)*d*v k ≤ J v d k := by
  have he := Finset.sum_le_sum (s:=Finset.range k) (fun i hi => h.dec (Finset.mem_range.mp hi).le)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at he
  rw [J]
  linarith only [mul_le_mul_of_nonneg_left he h.dp.le]

lemma before (h : Curve v I d t) {s A : ℝ}
    (ha : A ≤ 1)
    (hc : v k ≤ s-3*t*s → A-5*t ≤ I k)
    (hj : J v d k ≤ 2*A-15*t) : s-3*t*s < v k := by
  by_contra! hv
  have he := mul_le_mul_of_nonneg_right (hc hv) (show 0≤2*(1-t) by linarith [h.small])
  nlinarith only [he,h.Jinfo k,hj,mul_le_mul_of_nonneg_left ha h.tp.le,sq_nonneg t,h.tp]

lemma at_T (h : Curve v I d t)
    (hc : ∀ s : ℝ, 1/16 ≤ s → s ≤ 7*(1/16)/4 → v k ≤ s-3*t*s →
      R-t-log (s/(1/16))/2-t-5*t ≤ I k)
    (hj : J v d k ≤ T t) :
    (1/16 < v k) ∧ F t ≤ v k*exp (J v d k) := by
  let a := 2*R-32*t-J v d k
  let s := exp a / 16
  have ha : 8*t ≤ a := by unfold a;unfold T at hj;linarith
  have ha₁ : a ≤ log (3/2) := by unfold a R;linarith [h.Jn k,h.tp]
  have hs : 1/16 + t/2 ≤ s := by
    unfold s
    linarith [Real.add_one_le_exp a]
  have hs₁ : s ≤ 3/32 := by
    have he := Real.exp_le_exp.mpr ha₁
    rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at he
    unfold s
    linarith
  have he := hc s (by linarith [h.tp]) (by linarith)
  rw [show s / (1/16) = exp a by unfold s;ring,Real.log_exp] at he
  have hv := before (s:=s) (A:=R-t-a/2-t) h (by unfold a at *;linarith [R_upper,h.tp]) he
    (by unfold a;linarith [h.tp])
  constructor
  · nlinarith only [hs,h.tp,mul_le_mul_of_nonneg_left hs₁ h.tp.le,hv]
  · have hx : exp (-9*t) ≤ 1-3*t := by
      rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (9*t))
        (show 0 ≤ 1-3*t by linarith [h.small])
      nlinarith only [hh,h.tp,mul_le_mul_of_nonneg_left h.small h.tp.le]
    have hx₁ : s*exp (-9*t) ≤ v k := by
      linarith only [mul_le_mul_of_nonneg_left hx (show 0≤s by linarith [h.tp]),hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx₁ (exp_pos _).le)
    rw [F,show s=exp a/16 from rfl,div_mul_eq_mul_div,div_mul_eq_mul_div,←exp_add,←exp_add]
    exact le_of_eq (by unfold a;ring_nf)

lemma meet (h : Curve v I d t) (g : Curve w H d t)
    (hl : (l:ℝ)*d=t) (hn : 16 ≤ (N:ℝ)*t)
    (hv : ∀ r ≤ N, J v d (r*l) ≤ T t → 1/16 < v (r*l) ∧ F t ≤ v (r*l)*exp (J v d (r*l)))
    (hw : ∀ r ≤ N, J w d (r*l) ≤ T t → 1/16 < w (r*l) ∧ F t ≤ w (r*l)*exp (J w d (r*l)))
    (hj : Joint v w d t) :
    ∃ k : ℕ, 1/5 ≤ (k:ℝ)*d ∧
      F t ≤ v k*exp (J v d k) ∧ F t ≤ w k*exp (J w d k) ∧
      v k + S v d k ≤ 3/32+14*t ∧ w k + S w d k ≤ 3/32+14*t := by
  have hT : 0 < T t := by unfold T;linarith [R_lower,h.small]
  have hi (r : ℕ) : D v w d ((r+1)*l) ≤ D v w d (r*l)+t/2 := by
    rw [Nat.succ_mul,D,D,←hl]
    exact max_le ((h.Jinc _ _).trans (add_le_add_right (le_max_left _ _) _))
      ((g.Jinc _ _).trans (add_le_add_right (le_max_right _ _) _))
  have hN : T t < D v w d (N*l) := by
    by_contra! hh
    have h₁ := (max_le_iff.mp hh).1
    have h₂ := (hv N le_rfl h₁).1
    have h₃ := Jmin h (N*l)
    rw [Nat.cast_mul,mul_assoc (N:ℝ),hl] at h₃
    unfold T at h₁
    nlinarith [h.tp,R_upper]
  obtain ⟨r,hr,hlo,hhi⟩ := threshold (show D v w d 0 = 0 by simp [D,J]) hT hi hN
  have hv' := (hv r hr (max_le_iff.mp hhi).1).2
  have hw' := (hw r hr (max_le_iff.mp hhi).2).2
  refine ⟨r*l,?_,hv',hw',rigid_bound h g hj hlo hv' hw'⟩
  have he := hlo.trans (max_le (h.Jtop _) (g.Jtop _))
  unfold T at he
  linarith [R_lower,h.small]

#print axioms meet
end MM.SO
