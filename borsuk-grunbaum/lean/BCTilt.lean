import BCProp
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace BU
open AuxP

variable {n : ℕ} {ι : Type} {x : ι → E n} (P : Proposal x)
  {a : ℝ} {i : E n → ι}

lemma Proposal.integrable : Integrable (shift P.R P.m) (ga n) :=
  P.shift_mem.integrable (by norm_num)

def Proposal.error (a : ℝ) (i : E n → ι) (z : E n × E n) :=
  a * ⟪P.f,P.A z⟫ - 0.65 * ⟪resid a P.f (x (i z.2)), P.B z-P.g z.2⟫

set_option maxHeartbeats 1200000
def Proposal.D (z : E n × E n) := P.B z - P.g z.2

lemma Proposal.D_int : Integrable P.D (ga₂ n) :=
  (P.B_mem.sub (P.gi.comp_measurePreserving (snd_m n))).integrable (by norm_num)

lemma Proposal.D_zero : ∀ᵐ v ∂ga n, (∫ u, P.D (u,v) ∂ga n) = 0 := by
  have ha := P.Ai.integrable (by norm_num)
  have hg := P.gi.integrable (by norm_num)
  filter_upwards [ha.prod_left_ae] with v hav
  have hval : Integrable (fun u => P.A (u,v) - (0.65:ℝ) • P.g u) (ga n) :=
    hav.sub (hg.smul (0.65:ℝ))
  change (∫ u, P.A (u,v) - (0.65:ℝ) • P.g u - P.g v ∂ga n) = 0
  have hs : Integrable (fun u => (0.65:ℝ) • P.g u) (ga n) := hg.smul (0.65:ℝ)
  rw [integral_sub hval (integrable_const _),integral_sub hav hs,
    integral_smul (0.65:ℝ) P.g,P.gz,P.Ag]
  simp only [smul_zero,sub_zero,integral_const,measureReal_univ_eq_one,one_smul,sub_self]

lemma Proposal.D_inner {r : E n → E n} (mr : Measurable r) (hr : ∀ v, ‖r v‖ ≤ 1) :
    Integrable (fun z => ⟪r z.2,P.D z⟫) (ga₂ n) ∧
    (∫ z, ⟪r z.2,P.D z⟫ ∂ga₂ n) = 0 := by
  have md : Measurable P.D :=
    (P.Ac.measurable.sub (measurable_const.smul (P.gc.measurable.comp measurable_fst))).sub
      (P.gc.measurable.comp measurable_snd)
  have hD : Integrable (fun z => ⟪r z.2,P.D z⟫) (ga₂ n) :=
    ii (mr.comp measurable_snd) md (fun z => hr z.2) P.D_int
  refine ⟨hD,?_⟩
  rw [integral_prod_symm _ hD]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.D_int.prod_left_ae,P.D_zero] with v hv hz
  rw [integral_inner hv,hz,inner_zero_right]; rfl

lemma Proposal.error_zero (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z))) :
    Integrable (P.error a i) (ga₂ n) ∧
    (∫ z, P.error a i z ∂ga₂ n) = 0 := by
  have ha := P.Ai.integrable (by norm_num)
  have hz : (∫ z, P.A z ∂ga₂ n) = 0 := by
    rw [integral_prod_symm _ ha]
    simp_rw [P.Ag,P.gz]
  have hf := ii_const P.f P.Ac.measurable ha
  have hf0 : (∫ z, ⟪P.f,P.A z⟫ ∂ga₂ n) = 0 := by rw [integral_inner ha,hz,inner_zero_right]
  let r := fun z => resid a P.f (x (i z))
  have mr : Measurable r := hm.sub measurable_const
  obtain ⟨hD,hd0⟩ := P.D_inner mr (fun v => L.norm (hi v))
  refine ⟨(hf.const_mul a).sub (hD.const_mul 0.65),?_⟩
  change (∫ z, a*⟪P.f,P.A z⟫-0.65*⟪r z.2,P.D z⟫ ∂ga₂ n) = 0
  rw [integral_sub (hf.const_mul _) (hD.const_mul _),integral_const_mul,integral_const_mul,
    hf0,hd0]
  ring

lemma Proposal.B_sq : Integrable (fun z => ‖P.B z‖^2) (ga₂ n) :=
  (memLp_two_iff_integrable_sq_norm P.B_mem.aestronglyMeasurable).mp P.B_mem

lemma Proposal.pay_int (hm : Measurable (fun z => x (i z))) (hi : ∀ z, ‖x (i z)‖ = 1) :
    Integrable (fun z => P.pay (i z) z) (ga n) :=
  ii hm P.measurable (fun z => (hi z).le) P.integrable

lemma Proposal.fee_int (L : Layer P.f a)
    (hm : Measurable (fun z => x (i z))) (hi : ∀ z, InLayer P.f a (x (i z))) :
    Integrable (fun z => P.fee a (i z) z) (ga n) :=
  (ii (f:=fun z => resid a P.f (x (i z))) (hm.sub measurable_const) P.gc.measurable
      (fun z => L.norm (hi z)) (P.gi.integrable (by norm_num))).const_mul _

end BU
