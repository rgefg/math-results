import DPRigid
import DPGrid
import MCSphere
open Real Filter Topology
noncomputable section
namespace MM.DP
open MC MC.Curve
set_option maxHeartbeats 1800000
variable {s A t η : ℝ} {m : ℕ}

theorem cost_test (hs : 0<s) (hs' : s ≤ 1/4)
    (hm : 1000 ≤ m) (ht : t=1/m) (ht' : t ≤ s/4) (ha : 1/7 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      Light x p (s-t) (exp (-n*A)) →
      pay s A t ≤ U s - s + 3*t ∧
      ∀ η : ℝ, 0<η → η≤1/10 → t ≤ η^2/1000 → U s-s-η^2/1000 ≤ pay s A t →
      ¬ Light x p (U s+η) (exp (-n*η)) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast (show (0:ℕ)<m by omega)
  have ht₀ : 0<t := ht.symm ▸ (show 0<1/(m:ℝ) by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m:ℝ) (8/(t*s^2)))
  have hmN : m ≤ N := by exact_mod_cast (le_max_left _ _).trans hN.le
  have hn : 8 ≤ (N:ℝ)*t*s^2 := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hN.le)
  have hn' : 1 ≤ (N:ℝ)*t := by
    rw [ht,←mul_div_assoc,le_div_iff₀ hm',one_mul,mul_one]
    exact_mod_cast hmN
  filter_upwards [make_grid hm hmN] with n hg
  intro ι inst x p hp hx hd hlight
  obtain ⟨v,I,d,l,h,hl,hmark⟩ := hg x p hp hx hd
  rw [←ht] at h hl hmark
  have hc : ∀ r ≤ N, v (r*l) ≤ s-2*t → A-5*t ≤ I (r*l) := by
    intro r hr hv
    exact hmark r hr _ _ (by linarith : 0<s-t) hlight (by nlinarith)
  refine ⟨weak h hl hs ht' hn ha hc,?_⟩
  intro η he he' he₀ hpay hbad
  apply rigidity h hs ht' hl hn hn' ha he he' he₀ hpay hc
  intro r hr hv
  apply hmark r hr _ _ (by unfold U;positivity) hbad
  unfold U at *
  have htη : t≤η/10 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1/4+s/2+η≤1 by linarith) ht₀.le]

theorem weak_hard (hs : 0<s) (hs' : s ≤ 1/4) (ha : B s < A) :
    ∀ᶠ n : ℕ in atTop, Hard s A n := by
  have hp₀ : U s-s < pay s A 0 := by
    rw [←pay_at hs,pay,pay]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    apply sub_lt_sub_right
    rw [Real.exp_lt_exp,floorJ,floorJ]
    linarith
  have ht := tendsto_one_div_atTop_nhds_zero_nat
  have hp : Tendsto (fun m : ℕ => pay s A (1/(m:ℝ))) atTop (𝓝 (pay s A 0)) :=
    (pay_cont s).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)
  have hq : Tendsto (fun m : ℕ => U s-s+3*(1/(m:ℝ))) atTop (𝓝 (U s-s+3*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ht)
  have hi := hq.eventually_lt hp (by linarith)
  obtain ⟨m,hm,hsl,hpay⟩ := ((eventually_ge_atTop (1000:ℕ)).and
    ((ht.eventually_lt_const (by positivity : 0<s/4)).and hi)).exists
  filter_upwards [cost_test hs hs' hm rfl hsl.le (by linarith [B_lo hs hs'] : 1/7≤A)] with n hc
  intro ι inst x p hx hn hd hbad
  apply (not_le.mpr hpay)
  apply (hc _ _ hx hn hd ?_).1
  intro c
  refine le_trans ?_ (hbad c)
  apply Finset.sum_le_sum
  intro i _
  have hle : (n:ℝ)*(s-1/m) ≤ n*s := by
    gcongr
    exact sub_le_self _ (by positivity)
  split_ifs <;> first | rfl | exact hx.nonneg _ | linarith

theorem shell (hs : 0<s) (hs' : s ≤ 1/4) (he : 0<η) (he' : η ≤ 1/10) :
    ∃ t : ℝ, 0<t ∧ t ≤ s/4 ∧ t ≤ η^2/1000 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      Light x p (s-t) (exp (-n*(B s-t))) →
      ¬ Light x p (U s+η) (exp (-n*η)) := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat
  have hp : Tendsto (fun m : ℕ => pay s (B s-1/(m:ℝ)) (1/(m:ℝ))) atTop
      (𝓝 (pay s (B s-0) 0)) :=
    (pay_cont s).continuousAt.tendsto.comp ((tendsto_const_nhds.sub ht).prodMk_nhds ht)
  rw [sub_zero,pay_at hs] at hp
  have hi := hp.eventually_const_lt (show U s-s-η^2/1000<U s-s by
    exact sub_lt_self _ (by positivity))
  obtain ⟨m,hm,hsl,he₀,hpay⟩ := ((eventually_ge_atTop (1000:ℕ)).and
    ((ht.eventually_lt_const (by positivity : 0<s/4)).and
      ((ht.eventually_lt_const (by positivity : 0<η^2/1000)).and hi))).exists
  have hm' : (0:ℝ)<m := by exact_mod_cast (show (0:ℕ)<m by omega)
  have hA : 1/7 ≤ B s-1/m := by nlinarith [B_lo hs hs']
  refine ⟨1/m,by positivity,hsl.le,he₀.le,?_⟩
  filter_upwards [cost_test hs hs' hm rfl hsl.le hA] with n hc
  intro ι inst x p hx hn hd hbad
  exact (hc _ _ hx hn hd hbad).2 η he he' he₀.le hpay.le
#print axioms shell
#print axioms weak_hard
end MM.DP
