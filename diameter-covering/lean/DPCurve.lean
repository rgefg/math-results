import MCFinite
open Real Filter Topology
noncomputable section
namespace MM.DP
open MC MC.Curve
set_option maxHeartbeats 1600000
def U (s : ℝ) := 1/4+s/2
def B (s : ℝ) := log (U s/s)/2
lemma B_lo {s : ℝ} (hs : 0<s) (hu : s ≤ 1/4) : 1/6 ≤ B s := by
  refine R_lower.trans (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num : (0:ℝ)<3/2) ?_) (by norm_num))
  rw [le_div_iff₀ hs,U]
  linarith

def floorJ (A t : ℝ) := (A-5*t)*(2*(1-t))-t/2
def pay (s A t : ℝ) := (s-2*t)*(exp (floorJ A t)-1)
lemma pay_at {s : ℝ} (hs : 0<s) : pay s (B s) 0 = U s - s := by
  rw [pay,floorJ, B]
  have hu : 0<U s /s := by unfold U;positivity
  rw [show (log (U s / s)/2-5*0)*(2*(1-0))-0/2=log (U s/s) by ring,
    Real.exp_log hu]
  field_simp

lemma pay_cont (s : ℝ) : Continuous (fun z : ℝ × ℝ => pay s z.1 z.2) := by
  unfold pay floorJ
  fun_prop

variable {v I : ℕ → ℝ} {d t s A : ℝ} {N l j k : ℕ}
variable (h : Curve v I d t)
include h
lemma cross_time (hl : (l:ℝ)*d=t) (hs : 0<s) (hs' : t ≤ s/4)
    (hn : 8 ≤ (N:ℝ)*t*s^2) :
    v (N*l) ≤ s-2*t := by
  have he : ((N*l:ℕ):ℝ)*d = N*t := by rw [Nat.cast_mul,mul_assoc,hl]
  by_contra! hh
  have hv (i : ℕ) (hi : i ∈ Finset.range (N*l)) : (s/2)^2 ≤ v i^2 :=
    pow_le_pow_left₀ (by positivity)
      ((show s/2 ≤ v (N*l) by linarith).trans (h.dec (Finset.mem_range.mp hi).le)) 2
  have ht := Finset.sum_le_sum hv
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at ht
  have hS : (N:ℝ)*t*(s/2)^2 ≤ S v d (N*l) := by
    rw [S,←he,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht h.dp.le
  linarith [h.energy' (N*l),h.small,h.pos (N*l)]

lemma near (hl : (l:ℝ)*d=t) (hs : 0<s) (hs' : t ≤ s/4)
    (hn : 8 ≤ (N:ℝ)*t*s^2) (ha : 1/7 ≤ A)
    (hc : ∀ r ≤ N, v (r*l) ≤ s-2*t → A-5*t ≤ I (r*l)) :
    ∃ k : ℕ, s-2*t ≤ v k ∧ 1/5 ≤ J v d k ∧ pay s A t ≤ v k * exp (J v d k) - v k := by
  have hx : ∃ r : ℕ, r ≤ N ∧ v (r*l) ≤ s-2*t := ⟨N,le_rfl,cross_time h hl hs hs' hn⟩
  classical
  obtain ⟨r,⟨hr,hv⟩,hmin⟩ : ∃ r : ℕ, (r ≤ N ∧ v (r*l) ≤ s-2*t) ∧
      (∀ z : ℕ, z < r → ¬(z ≤ N ∧ v (z*l) ≤ s-2*t)) :=
    ⟨Nat.find hx,Nat.find_spec hx,fun z hz => Nat.find_min hx hz⟩
  have hi := hc r hr hv
  cases r with
  | zero =>
    rw [zero_mul,h.zero] at hi
    linarith [h.small]
  | succ r =>
    have hv' : s-2*t ≤ v (r*l) := le_of_not_ge fun hh =>
      hmin r (Nat.lt_succ_self r) ⟨by omega,hh⟩
    rw [Nat.succ_mul] at hi
    have hj := h.Jinc (r*l) l
    rw [hl] at hj
    have hJ : floorJ A t ≤ J v d (r*l) := by
      unfold floorJ
      linarith only [hj,h.Jinfo (r*l+l),
        mul_le_mul_of_nonneg_right hi (show 0≤2*(1-t) by linarith [h.small])]
    have hJ' : 1/5 ≤ floorJ A t := by
      unfold floorJ
      nlinarith only [h.small,sq_nonneg t,
        mul_le_mul_of_nonneg_right ha (show 0≤2*(1-t) by linarith [h.small])]
    refine ⟨r*l,hv',hJ'.trans hJ,?_⟩
    rw [pay,show v (r*l) * exp (J v d (r*l)) - v (r*l) = v (r*l)*(exp (J v d (r*l))-1) by ring]
    exact mul_le_mul hv' (sub_le_sub_right (exp_le_exp.mpr hJ) _)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) (h.pos _)

lemma weak (hl : (l:ℝ)*d=t) (hs : 0<s) (hs' : t ≤ s/4)
    (hn : 8 ≤ (N:ℝ)*t*s^2) (ha : 1/7 ≤ A)
    (hc : ∀ r ≤ N, v (r*l) ≤ s-2*t → A-5*t ≤ I (r*l)) :
    pay s A t ≤ U s - s + 3*t := by
  obtain ⟨k,hv,_,hp⟩ := near h hl hs hs' hn ha hc
  unfold U
  linarith [h.energy' k,h.gap_plain k]
end MM.DP
