import DPLift
import DPSphere
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 2200000

theorem hard (hc : Cross) (hu : CapUpper) (ho : HeavyOpposites) {s : ℝ}
    (hs : 0<s) (hs' : s≤1/4) :
    ∃ t : ℝ, 0<t ∧ t≤s/4 ∧ ∀ᶠ n : ℕ in atTop, Hard (s-t) (B s-t) n := by
  let w := s/U s
  have hU : 0<U s := by unfold U;positivity
  have hw : 0<w := by unfold w; positivity
  have hw' : w≤2/3 := by unfold w; rw [div_le_iff₀ hU,U];linarith
  obtain ⟨ε,hε,hsphere⟩ := sphere hc hu ho hw hw'
  let η := min (1/10) (ε/10)
  have he : 0<η := lt_min (by norm_num) (by positivity)
  have he' : η≤1/10 := min_le_left _ _
  have heε : 10*η≤ε := by unfold η;linarith [min_le_right (1/10) (ε/10)]
  obtain ⟨t,ht,hts,hte,hshell⟩ := shell hs hs' he he'
  refine ⟨t,ht,hts,?_⟩
  have hsuc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [hshell,linear (B s+1) he,hsuc.eventually hsphere,
    poly_exp (show (0:ℝ)<2 by norm_num) he 1,eventually_ge_atTop (1:ℕ)]
      with n hfin hn hblock hpoly h₁
  intro ι inst x p hp hx hd hl
  have hl' := hfin x p hp hx hd hl
  unfold Light at hl'
  push_neg at hl'
  obtain ⟨a,ha⟩ := hl'
  have hn' : ((n+1:ℕ):ℝ) ≤ exp (n*η) := by
    rw [pow_one] at hpoly
    push_cast
    linarith [show (1:ℝ) ≤ n by exact_mod_cast h₁]
  let W := n*(U s+η)
  obtain ⟨hW,hW₁,hW₂,hW₃,hW₄⟩ := shell_slack hs hs' rfl hw' he he' heε hte hn
  rw [neg_mul] at ha
  obtain ⟨q,j,hq,hqp,hj,hxj,hnear⟩ := resize hp ha hW₁ hn'
  let y := fun i => sky W (x (j i)-a)
  have hy (i : ι) : ‖y i‖=1 := sky_norm hW (hxj i)
  apply hblock y q hq hy
  · intro i l
    apply first_lift hW hW₂ (hxj i) (hxj l) (hnear i l) (hnear l i)
    rw [sub_sub_sub_cancel_right]
    exact hd _ _
  · have hy' (i : ι) (hi : 0<q i) : y i=sky W (x i-a) := by unfold y;rw [hj i hi]
    exact thin_mono hq (push_thin hp hq hqp hy' hW (exp_pos _).le hW₃ hl) le_rfl hW₄
#print axioms hard
end MM.DP
