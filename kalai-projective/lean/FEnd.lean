import FNonconc
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ α : Type} [Fintype κ] [Fintype α]
def divW (w : α → V ι) (c : ℝ) (r : α) (i : ι) := w r i / Real.sqrt c
lemma div_dot (w : α → V ι) (c : ℝ) (hc : 0≤c) (r : α) (u : V ι) :
    (dot (divW w c r) u)^2 = (dot (w r) u)^2 / c := by
  unfold dot divW;simp_rw [div_mul_eq_mul_div,← sum_div,div_pow,Real.sq_sqrt hc]
lemma div_mass (w : α → V ι) (c : ℝ) (hc : 0≤c) :
    wm (divW w c) = wm w / c := by
  unfold wm norm2 divW;simp_rw [div_pow,Real.sq_sqrt hc,← sum_div]
lemma div_bdd {w : α → V ι} {c : ℝ} (h : wbdd w c) (hc : 0<c) :
    wbdd (divW w c) 1 := by
  intro v;simp_rw [div_dot w c hc.le,← sum_div]
  rw [one_mul,div_le_iff₀ hc,mul_comm];exact h _

namespace Slack
variable (s : Slack ι κ)
lemma flow_div (w : α → V ι) (c : ℝ) (hc : 0≤c) :
    s.flow (divW w c) = s.flow w / c := by
  unfold flow
  simp_rw [dot_sym (B _ _),div_dot w c hc,← sum_div]
lemma flow_rows (a : α → Pv ι) : s.flow (rows a) = s.exposure a := by
  unfold flow exposure loadB overlap
  simp only [Fintype.sum_prod_type,rows]
  simp_rw [dot_sym (B (b2 _) _)]
  rfl
lemma obstruction (h : s.Small) {a : α → Pv ι} (ha : frame a)
    (hm : mass a ≤ dn κ) (he : mix s.X (K a) = s.m2) : False := by
  have hp := s.dn0
  have hk := s.small_dim h
  have hl : 0 < 4*dn ι := by positivity
  have hw : wm (divW (rows a) (4*dn ι)) ≤ dn ι/10^12 := by
    rw [div_mass _ _ hl.le,rows_wm,div_le_iff₀ hl]
    linarith [sq_nonneg (dn ι)]
  have ht := s.nonconc h (div_bdd (rows_bound ha) hl) hw
  rw [s.flow_div _ _ hl.le,s.flow_rows,div_le_iff₀ hl] at ht
  have hu := s.short h ha (by linarith [sq_nonneg (dn ι)])
  rw [he] at hu
  linarith only [ht,hu,s.mn1 h]

