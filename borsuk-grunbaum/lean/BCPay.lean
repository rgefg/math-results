import BCTilt
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU
open AuxP
set_option maxHeartbeats 1000000

variable {n : ℕ} {ι : Type} {x : ι → E n} (P : Proposal x)
  {a : ℝ} {i : E n → ι}

lemma Proposal.adj_int (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z))) :
    Integrable (fun z => P.adj a (i z) z) (ga n) :=
  (P.pay_int hm (fun u => (hi u).unit)).sub (P.fee_int L hm hi)

lemma Proposal.adj_bound (hn : 0 < n) (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z))) :
    |∫ z, P.adj a (i z) z ∂ga n| ≤ 4 * √(n:ℝ) := by
  have ha := P.adj_int L hm hi
  have hg := (memLp_two_iff_integrable_sq_norm P.gi.aestronglyMeasurable).mp P.gi
  have ht := P.shift_sq
  have hp : 0 < √(n:ℝ) := by positivity
  have h (u : E n) : (2*√(n:ℝ))*|P.adj a (i u) u| ≤
      ‖shift P.R P.m u‖^2 + ‖P.g u‖^2 + 2*(n:ℝ) := by
    have h₁ : |P.pay (i u) u| ≤ ‖shift P.R P.m u‖ := by
      exact (abs_real_inner_le_norm _ _).trans (by rw [(hi u).unit,one_mul])
    have h₂ : |P.fee a (i u) u| ≤ ‖P.g u‖ := by
      rw [Proposal.fee,abs_mul]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num [abs_le]))
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (L.norm (hi u)))
    have h' := (abs_sub (P.pay (i u) u) (P.fee a (i u) u)).trans (add_le_add h₁ h₂)
    apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*√(n:ℝ))).trans
    nlinarith only [sq_nonneg (‖shift P.R P.m u‖-√(n:ℝ)),
      sq_nonneg (‖P.g u‖-√(n:ℝ)), sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have hu := integral_mono (ha.abs.const_mul (2*√(n:ℝ)))
    ((ht.1.add hg).add (integrable_const (2*(n:ℝ)))) h
  have hh : Integrable (fun z => ‖shift P.R P.m z‖^2+‖P.g z‖^2) (ga n) := ht.1.add hg
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul,integral_add hh (integrable_const _),integral_add ht.1 hg] at hu
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hu
  refine le_trans abs_integral_le_integral_abs ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*√(n:ℝ) by positivity)
  linarith only [hu,ht.2,P.gs,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]

end BU
