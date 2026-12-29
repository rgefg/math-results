import DACaps
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.SO
open MC DA

theorem shell : Shell := by
  obtain ⟨δ,hδ,hc⟩ := DP.cross
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  let η := min δ 1 / 1000
  have he : 0<η := by unfold η; positivity
  have hu : η≤1/1000 := by unfold η; linarith [min_le_right δ 1]
  have hε : 1000*η ≤ δ := by unfold η; linarith [min_le_left δ 1]
  refine ⟨η,he,hu,?_⟩
  filter_upwards [eventually_ge_atTop N,linear 1 he,
    expand _ _ (by norm_num : (0:ℝ)<1/16) he] with n hn hn' hb
  intro ι _ x y p q hp hq hd hpx hqy hx hy
  have hw : 0<W n η := by unfold W; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hi (u : ι → E n) (f : ι → ℝ) (hf : Law f)
      (hl : Light u f (1/16) (exp (-(n:ℝ)*(R-η)))) :
      Light u f (3/32-5*η) (exp (-(n:ℝ)*(2*η))) := by
    have ht := hb u f hf _ (3/32-5*η) (by linarith) (by linarith) hl
    exact fun z => (ht z).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (middle_rate he hu) (neg_nonpos.mpr (Nat.cast_nonneg _))))
  unfold Light at hx hy
  obtain ⟨a,ha⟩ := not_forall.mp hx
  obtain ⟨b,hb'⟩ := not_forall.mp hy
  let m := (1/2:ℝ) • (a+b)
  obtain ⟨p',j,hp',hK,hj,h₁⟩ := DA.restrict hp m hn' (hi x p hp hpx) (lt_of_not_ge ha)
  obtain ⟨q',k,hq',hL,hk,h₂⟩ := DA.restrict hq m hn' (hi y q hq hqy) (lt_of_not_ge hb')
  have hY := lift_caps he hε hn' hw hp hp' hK hj h₁ hpx
  have hZ := lift_caps he hε hn' hw hq hq' hL hk h₂ hqy
  exact hN (n+1) (by omega) _ _ _ _ hp' hq'
    (fun i => sky_norm hw (norm_le he (h₁ i)))
    (fun i => sky_norm hw (norm_le he (h₂ i)))
    (fun i l => sky_pair he hw (h₁ i) (h₂ l) (hd _ _)) hY hZ

#print axioms shell
end MM.SO
