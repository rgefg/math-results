import BCTilt
import BCYoung
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace BU
open AuxP

set_option maxHeartbeats 1200000

variable {n : ℕ} {ι : Type} {x : ι → E n} (P : Proposal x)
  {a : ℝ} {i : E n → ι}

def Proposal.cap (a : ℝ) := √(n:ℝ)*(supportC P.h a + 0.8*κ)
def Proposal.upper (a : ℝ) (i : E n → ι) (z : E n × E n) :=
  P.weight a * (‖P.B z‖^2 - (n:ℝ)*QC P.h) + P.cap a + P.error a i z

lemma Proposal.upper_int (hn : 0 < n) (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z))) :
    Integrable (P.upper a i) (ga₂ n) ∧ (∫ z, P.upper a i z ∂ga₂ n) ≤ P.cap a := by
  obtain ⟨he,he'⟩ := P.error_zero L hm hi
  have hb : Integrable (fun z => ‖P.B z‖^2 - (n:ℝ)*QC P.h) (ga₂ n) :=
    P.B_sq.sub (integrable_const _)
  have hbc : Integrable (fun z => P.weight a * (‖P.B z‖^2 - (n:ℝ)*QC P.h)) (ga₂ n) :=
    hb.const_mul _
  have h' : Integrable (fun z => P.weight a * (‖P.B z‖^2 - (n:ℝ)*QC P.h) + P.cap a)
      (ga₂ n) := hbc.add (integrable_const _)
  refine ⟨h'.add he,?_⟩
  unfold Proposal.upper
  rw [integral_add h' he,he',add_zero,integral_add hbc (integrable_const _),
    integral_const_mul,integral_sub P.B_sq (integrable_const _)]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  have ht := P.scale_pos hn
  have hw : 0 ≤ P.weight a := by unfold Proposal.weight; positivity
  have hs : (∫ z, ‖P.B z‖^2 ∂ga₂ n) ≤ n*QC P.h := P.energy
  exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hs))

lemma Proposal.fee_bound (hn : 0 < n) (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z)))
    (V : ℝ) (hV : ∀ v : E n, ∃ j : E n → ι,
      Measurable (fun u => x (j u)) ∧
      (∀ u, InLayer P.f a (x (j u)) ∧ ⟪x (i v),x (j u)⟫ ≤ δ) ∧
      V ≤ ∫ u, P.adj a (j u) u ∂ga n) :
    V + (∫ v, P.fee a (i v) v ∂ga n) ≤ P.cap a := by
  obtain ⟨hu,hu'⟩ := P.upper_int hn L hm hi
  have hfee := P.fee_int L hm hi
  have h : ∀ᵐ v ∂ga n, V + P.fee a (i v) v ≤ ∫ u, P.upper a i (u,v) ∂ga n := by
    filter_upwards [hu.prod_left_ae] with v hv
    obtain ⟨j,mj,hj,hV'⟩ := hV v
    have ha : Integrable (fun u => P.adj a (j u) u) (ga n) :=
      (P.pay_int mj (fun u => (hj u).1.unit)).sub
        (P.fee_int L mj (fun u => (hj u).1))
    have h1 := integral_mono (ha.add (integrable_const (P.fee a (i v) v))) hv
      (fun u => P.step_bound hn L (hi v) (hj u).1 (hj u).2 u v)
    simp only [Pi.add_apply] at h1
    rw [integral_add ha (integrable_const _)] at h1
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at h1
    exact le_trans (add_le_add_right hV' _) h1
  rw [integral_prod_symm _ hu] at hu'
  have ht := integral_mono_ae ((integrable_const V).add hfee) hu.integral_prod_right h
  simp only [Pi.add_apply] at ht
  rw [integral_add (integrable_const _) hfee] at ht
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at ht
  exact ht.trans hu'

end BU
