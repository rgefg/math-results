import PBTransfer
import PBBarrier

noncomputable section
open Filter
open scoped RealInnerProductSpace

namespace MM.MC

open Poisson in
theorem spherical (h : Gegen) : Block := by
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
  intro ι inst x q hq hx hdiam hbadcap
  rw [pow_one] at hpoly
  have hpairs' : Pairs x q α := fun j => hcap x q hq hx hbadcap _ (hx j)
  obtain ⟨m,hm₁,hm₂,p,hp,hp₀,hpos⟩ := h n hn
  have hm : 0 < m := by omega
  have hn' : (0:ℝ) < 2*m := by positivity
  apply hbad (2*m) hn' (avgF m p x q) (analytic hm hp hx) (at_zero hq hp₀)
  · intro z hz
    refine (disk_control hm hp hx q (hpos x q hx) hz).trans ?_
    have hc := aggregate hq hpairs' hα.le hn hm₁ hm₂ hpoly
      (A := 0) (fun i j => small_point hm hp (abs_ip hx i j))
    rw [zero_add] at hc
    exact hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hα₁ hn'.le))
  · intro a b ha heq
    have ha' : a ≤ r := by nlinarith [sq_nonneg b]
    have hb : |b| ≤ r := by nlinarith [sq_nonneg a, sq_abs b]
    have ht (i j : ι) := abs_ip hx i j
    have hlim (i j : ι) :=
      hlarge a b (-⟪x i,x j⟫) ha ha' hb (by rw [abs_neg]; exact ht i j) (by linarith [hdiam i j])
    have hc := aggregate hq hpairs' hα.le hn hm₁ hm₂ hpoly
      (A := b^2-a^2+0.01*(a^2+b^2))
      (fun i j => large_point hm hp (ht i j) ha (ha'.trans hr') (hlim i j))
    refine hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn'.le))
    linarith

#print axioms spherical
#check spherical

end MM.MC
