import DPBTransfer

noncomputable section
open Filter MM.MC MM.MC.Poisson
open scoped RealInnerProductSpace

namespace MM.DP

theorem cross : Cross := by
  obtain ⟨r,hr,hr',hlarge⟩ := PB.large_bound
  obtain ⟨ε,hε,hbad⟩ := PB.barrier hr hr'
  let α := min (ε/2) (0.005*r^2)
  have hα : 0 < α := by unfold α; positivity
  have hα₁ : 2*α ≤ ε := by unfold α; linarith [min_le_left (ε/2) (0.005*r^2)]
  have hα₂ : 2*α ≤ 0.01*r^2 := by unfold α; linarith [min_le_right (ε/2) (0.005*r^2)]
  obtain ⟨δ,hδ,hpairs⟩ := caps_to_pairs α hα
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hpairs,poly_exp (by positivity : 0 < 300*Real.exp 2) hα 1,
    eventually_ge_atTop (1:ℕ)] with n hcap hpoly hn
  intro ι κ inst₁ inst₂ x y q s hq hs hx hy hdiam hcx hcy
  rw [pow_one] at hpoly
  have hxx : Pairs x q α := fun j => hcap x q hq hx hcx _ (hx j)
  have hyy : Pairs y s α := fun j => hcap y s hs hy hcy _ (hy j)
  have hxy : Mixed.Test x q y α := fun j => hcap x q hq hx hcx _ (hy j)
  obtain ⟨m,hm₁,hm₂,p,hp,hp₀,hpos⟩ := GC.gegen GC.generating n hn
  have hm : 0 < m := by omega
  have hn' : (0:ℝ) < 2*m := by positivity
  apply hbad (2*m) hn' (Mixed.F m p x q y s) (Mixed.diff hm hp hx hy) (Mixed.zero hq hs hp₀)
  · intro z hz
    have hu := aggregate hq hxx hα.le hn hm₁ hm₂ hpoly
      (A := 0) (fun i j => small_point hm hp (abs_ip hx i j))
    have hv := aggregate hs hyy hα.le hn hm₁ hm₂ hpoly
      (A := 0) (fun i j => small_point hm hp (abs_ip hy i j))
    refine (Mixed.disk hm hp hpos hx hy q s hz hu hv).trans ?_
    rw [zero_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hα₁ hn'.le)
  · intro a b ha heq
    have ha' : a ≤ r := by nlinarith [sq_nonneg b]
    have hb : |b| ≤ r := by nlinarith [sq_nonneg a, sq_abs b]
    have ht (i : ι) (j : κ) := Mixed.ip hx hy i j
    have hlim (i : ι) (j : κ) :=
      hlarge a b (-⟪x i,y j⟫) ha ha' hb (by rw [abs_neg]; exact ht i j) (by linarith [hdiam i j])
    have hc := Mixed.aggregate hq hs hxy hα.le hn hm₁ hm₂ hpoly
      (A := b^2-a^2+0.01*(a^2+b^2))
      (fun i j => large_point hm hp (ht i j) ha (ha'.trans hr') (hlim i j))
    refine hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn'.le))
    linarith

#print axioms cross
#print Cross

end MM.DP
