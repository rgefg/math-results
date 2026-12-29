import SOScalar
import SOThreshold
open Real Filter
noncomputable section
namespace MM.SO
open MC MC.Curve
set_option maxHeartbeats 1100000
variable {v I : ℕ → ℝ} {d t A V B : ℝ} {N l : ℕ}

def goalJ (A t : ℝ) := (A-7*t)*(2*(1-t))
def floorV (V t : ℝ) := V - 3*t*V

lemma scalar_grid (h : Curve v I d t) (hl : (l:ℝ)*d=t)
    (hp : 0 < goalJ A t) (hn : goalJ A t < (N:ℝ)*t*floorV V t)
    (hb : B < 4*(1-t)^2*(floorV V t * (exp (goalJ A t - t/2) - 1)))
    (hc : ∀ r ≤ N, v (r*l) ≤ V-3*t*V → A-t-5*t ≤ I (r*l)) :
    ∃ r ≤ N, I (r*l) ≤ A ∧ B < 4*(1-t)^2*S v d (r*l) := by
  have ht : 0 < 2*(1-t) := by linarith [h.small]
  have hu (r : ℕ) (hr : r ≤ N) (hj : J v d (r*l) ≤ goalJ A t) :
      I (r*l) ≤ A-7*t ∧ floorV V t < v (r*l) := by
    have hi := le_of_mul_le_mul_right ((h.Jinfo _).trans hj) ht
    refine ⟨hi,lt_of_not_ge fun hv => ?_⟩
    linarith only [hc r hr hv,h.tp,hi]
  have hi (r : ℕ) : J v d ((r+1)*l) ≤ J v d (r*l)+t/2 := by
    rw [Nat.succ_mul,←hl]
    exact h.Jinc _ _
  have hN : goalJ A t < J v d (N*l) := by
    by_contra! hj
    have hv := (hu N le_rfl hj).2
    have hm := Jmin h (N*l)
    rw [Nat.cast_mul,mul_assoc (N:ℝ),hl] at hm
    exact not_le_of_gt hn ((mul_le_mul_of_nonneg_left hv.le
      (mul_nonneg (Nat.cast_nonneg N) h.tp.le)).trans (hm.trans hj))
  obtain ⟨r,hr,hlo,hhi⟩ := threshold (show J v d 0 = 0 by simp [J]) hp hi hN
  obtain ⟨hI,hv⟩ := hu r hr hhi
  refine ⟨r,hr,by linarith only [hI,h.tp],lt_of_lt_of_le hb ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : 0 ≤ exp (J v d (r*l)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (h.Jn _))
  have hpv : 0 ≤ floorV V t := by
    by_contra! hv'
    linarith only [hp,hn,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg N) h.tp.le) hv'.le]
  calc
    _ ≤ floorV V t * (exp (J v d (r*l)) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hlo) 1) hpv
    _ ≤ v (r*l) * (exp (J v d (r*l)) - 1) := mul_le_mul_of_nonneg_right hv.le he
    _ ≤ _ := by rw [mul_sub,mul_one]; exact h.gap_plain _

theorem scalar : Scalar := by
  intro s L C hs _ _ _ hCL hgain
  let V := exp (2*C)*s
  let A := L-C
  let δ := min 1 (exp (2*L)*s - (1/4+(exp (2*C)-1)*s))
  have hd : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hgain)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  let lhs := fun t : ℝ => 1-4*s+2*δ+4*(40/δ)*t
  let rhs := fun t : ℝ => 4*(1-t)^2*(floorV V t * (exp (goalJ A t - t/2) - 1))
  have h₁ : lhs 0 < rhs 0 := by
    have hh : exp (2*C) * exp ((L-C)*2) = exp (2*L) := by
      rw [←Real.exp_add];congr 1;ring
    have hh' := congrArg (fun y : ℝ => y*s) hh
    have hδ : δ ≤ exp (2*L)*s - (1/4+(exp (2*C)-1)*s) := min_le_right _ _
    unfold lhs rhs floorV goalJ A V
    simp only [mul_zero,zero_mul,sub_zero,add_zero,mul_one,zero_div] at *
    linarith only [hh',hδ,hgain]
  have h₂ : 0 < goalJ A 0 := by unfold goalJ A; nlinarith
  have h₃ : 0 < floorV V 0 := by simp only [floorV,mul_zero,zero_mul,sub_zero];exact mul_pos (exp_pos _) hs
  have hseq := tendsto_one_div_atTop_nhds_zero_nat
  have hga : ContinuousAt (goalJ A) 0 := by unfold goalJ; fun_prop
  have hfl : ContinuousAt (floorV V) 0 := by unfold floorV; fun_prop
  have hlo : ContinuousAt lhs 0 := by unfold lhs; fun_prop
  have hhi : ContinuousAt rhs 0 := by unfold rhs floorV goalJ; fun_prop
  filter_upwards [hseq.eventually (hlo.eventually_lt hhi h₁),
    hseq.eventually (hga.eventually_const_lt h₂),hseq.eventually (hfl.eventually_const_lt h₃),
    eventually_gt_atTop 0] with m hbound hgoal hfloor hm
  let t := 1/(m:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have htv := mul_pos ht hfloor
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m:ℝ) (goalJ A t / (t*floorV V t)))
  have hmN : m ≤ N := by exact_mod_cast (max_lt_iff.mp hN).1.le
  have hn := (div_lt_iff₀ htv).mp (max_lt_iff.mp hN).2
  rw [← mul_assoc] at hn
  refine ⟨N,hmN,?_⟩
  intro v I d l h hl hc
  exact scalar_grid h hl hgoal hn hbound hc

#print axioms scalar
end MM.SO
