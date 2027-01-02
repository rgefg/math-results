import FProj
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ α : Type} [Fintype κ] [Fintype α]
namespace Slack
variable (s : Slack ι κ)
lemma big_n (h : s.Small) : 10^12 ≤ dn ι := by
  have he : 0 ≤ dn κ := by unfold dn;positivity
  unfold Small at h;nlinarith only [he,h,s.dn0]

lemma block_mass (h : s.Small) {w : α → V ι} (hk : wm w ≤ dn ι/10^12) :
    s.mu*wm w ≤ 3*s.m2/10^12 := by
  linarith only [mul_le_mul_of_nonneg_left hk s.mun,s.m_mu h]

lemma lin_est (h : s.Small) {w : α → V ι} (hw : wbdd w 1) (hk : wm w ≤ dn ι/10^12) :
    s.linearCost w ≤ s.m2/10^6 := by
  have hn := s.dn0
  have hm := s.mpos h
  have he : dn ι*(s.linearCost w - s.mu*wm w)^2 ≤ 400*s.m2 := by
    have ht := (s.linearCost_CS hw).trans
      (mul_le_mul_of_nonneg_right (show wm w ≤ dn ι by linarith) (mul_nonneg (by norm_num) s.p2_nn))
    linarith only [mul_le_mul_of_nonneg_left ht hn.le,s.m_p2 h]
  have hh : (s.linearCost w - s.mu*wm w)^2 ≤ s.m2^2/10^14 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_right (s.mn1 h) hm.le,hm]
  have hb : s.linearCost w - s.mu*wm w ≤ s.m2/10^7 := by
    nlinarith only [hh,hm]
  linarith only [hb,s.block_mass h hk,hm]

lemma tensor_est (h : s.Small) {w : α → V ι} (hw : wbdd w 1) (hk : wm w ≤ dn ι/10^12) :
    mix s.X (K (tensor w)) ≤ 2*s.m2/10^6 := by
  have hm := s.mpos h
  have ht : mass (tensor w) ≤ dn ι^2/10^10 := by
    nlinarith only [tensor_mass w,pow_le_pow_left₀ (wm_nn w) hk 2,sq_nonneg (dn ι)]
  have he := s.short h (tensor_frame hw) ht
  have hx := s.exp_small (tensor_wbdd hw)
  apply le_of_mul_le_mul_left _ s.dn0
  linarith only [he,hx,mul_le_mul_of_nonneg_right hk hm.le,
    mul_le_mul_of_nonneg_right (s.big_n h) hm.le,hm]

lemma quad_est (w : α → V ι) :
    2000*s.quad w basis ≤ 10^6*s.quad w w + s.quad basis basis := by
  unfold quad mix both
  rw [← mul_E,← mul_E,← E_add];apply E_mono;intro x
  rw [← mul_E,← mul_E,← E_add];apply E_mono;intro y
  linarith only [mul_nonneg (s.xnn x y) (sq_nonneg (1000*t w x y - t basis x y))]

lemma nonconc (h : s.Small) {w : α → V ι} (hw : wbdd w 1) (hk : wm w ≤ dn ι/10^12) :
    s.flow w ≤ s.m2/100 := by
  have he := s.quad_est w
  rw [s.all_eq,s.cross_eq] at he
  linarith only [he,s.self_le hw,s.tensor_est h hw hk,s.lin_est h hw hk,s.m_mu h,
    s.linearCost_nn w,s.block_mass h hk,s.mpos h]

