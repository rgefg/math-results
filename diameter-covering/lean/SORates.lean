import SOTerminal
import SOMix
import SOScalar
import SOEndpoints
open Real Filter
noncomputable section
namespace MM.SO
open MC MC.Curve
set_option maxHeartbeats 2200000

theorem rates (he : Expand) (hm : Mixed) (hb : Budget) (hsc : Scalar) : Rates := by
  obtain ⟨c,hc,hc',hm⟩ := hm
  obtain ⟨C,hcC,hC⟩ := exists_between hc'
  have hC' := hc.trans hcC
  refine ⟨C,hC',hC,?_⟩
  intro s L hs hs' hL hgain
  obtain ⟨δ,hd,hd',hsc⟩ := hsc s L C hs hs' hC' hC hL hgain
  obtain ⟨m,hm',ht,N,hmN,hsc⟩ := ((eventually_ge_atTop (1000:ℕ)).and
    ((tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const
      (show 0<(C-c)/10 by linarith)).and hsc)).exists
  let t : ℝ := 1/m
  have hm₁ : (0:ℝ)<m := by exact_mod_cast (show (0:ℕ)<m by omega)
  have ht₁ : 0<t := by unfold t;positivity
  change t < (C-c)/10 at ht
  have hgap : 0<C-c-5*t := by linarith
  have hlow : s ≤ exp (2*C)*s :=
    le_mul_of_one_le_left hs.le (Real.one_le_exp_iff.mpr (by linarith))
  have hhigh : exp (2*C)*s ≤ 7*s/4 := by
    have hc₂ : 2*C ≤ log (3/2) := by unfold R at hC;linarith
    have hu := exp_le_exp.mpr hc₂
    rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at hu
    linarith only [hs,mul_le_mul_of_nonneg_right hu hs.le]
  filter_upwards [make_run hm' hmN,hm,he s t hs ht₁,linear (log (10/δ)) hgap]
    with n hg hmix hvol hcharge
  intro ι inst x p hp hx hdia hbad
  obtain ⟨q,hq⟩ := hg x p hp hx hdia
  have hn := hq.setup.npos
  have ha := hvol x p hp L (exp (2*C)*s) hlow hhigh hbad
  rw [mul_div_cancel_right₀ _ hs.ne',Real.log_exp,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at ha
  obtain ⟨r,hr,hI,hS⟩ := hsc _ _ _ _ hq.curve hq.stride
    (fun r hr => hq.test r hr _ _ (by positivity) ha)
  let K := exp ((n:ℝ)*(L-C+5*t))
  have hk : exp (info x q (t/n) (r*(m*n^3))+5*n*t) ≤ K := by
    change info x q (t/n) (r*(m*n^3))/n ≤ L-C at hI
    rw [div_le_iff₀ hn] at hI
    exact Real.exp_le_exp.mpr (by linarith only [hI])
  have hm₀ : 10/δ*K*exp (-(n:ℝ)*L) ≤ exp (-(n:ℝ)*c) := by
    unfold K
    rw [←exp_log (by positivity : 0<10/δ),←exp_add,←exp_add,exp_le_exp]
    linarith only [hcharge]
  have hu := hb hq.setup ht₁ (by linarith [hq.curve.small] : t ≤ 1/2) hp
    (hq.grid r hr) hq.big (hq.cost r hr) hk (by positivity : 0 ≤ 40/δ)
    (terminal hmix hp hx hdia (show 0<K from exp_pos _) hn hd hd' hs hs' hbad hm₀)
  exact (not_le.mpr hS) hu

#print axioms rates
end MM.SO
