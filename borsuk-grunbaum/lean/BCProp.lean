import BCParams
import BUChoice
import BBGauss
import BAMetrics
noncomputable section
open MeasureTheory Real
open BU.AuxP
open scoped RealInnerProductSpace
namespace BU

variable {n : ℕ} {ι : Type}

def shift (R : E n → E n) (m g : E n) := g - sC • R g + sC • m

structure Proposal (x : ι → E n) where
  R : E n → E n
  m : E n
  f : E n
  A : E n × E n → E n
  g : E n → E n
  h : ℝ
  h0 : 0 ≤ h
  h1 : h ≤ 1
  hR : Reflect R
  unit : ‖f‖ = 1
  nonneg : ∀ i, 0 ≤ ⟪f,x i⟫
  Ac : Continuous A
  Ai : MemLp A 2 (ga₂ n)
  gc : Continuous g
  gi : MemLp g 2 (ga n)
  gz : (∫ u, g u ∂ga n) = 0
  Ag : ∀ v, (∫ u, A (u,v) ∂ga n) = g v
  gs : (∫ u, ‖g u‖^2 ∂ga n) ≤ n
  energy : (∫ z, ‖A z - (0.65:ℝ) • g z.1‖^2 ∂ga₂ n) ≤ n * QC h
  major : ∀ u v i, ⟪x i,shift R m u⟫ ≤
    ⟪x i,A (u,v)⟫ + βC*(√(n:ℝ)*√h)*⟪f,x i⟫
  ctr : ∀ v, (∫ g, ⟪v,shift R m g⟫ ∂ga n) = 0
  cost : ∀ v : E n, Integrable (fun g => ‖g - sC • R g + (sC • m + v)‖^2) (ga n) ∧
    (∫ g, ‖g - sC • R g + (sC • m + v)‖^2 ∂ga n) ≤
      (n:ℝ)*(1+sC^2*(1-h)) + ‖v‖^2

variable {x : ι → E n} (P : Proposal x)
lemma Proposal.measurable : Measurable (shift P.R P.m) :=
  (measurable_id.sub (measurable_const.smul P.hR.lip.continuous.measurable)).add measurable_const

lemma Proposal.shift_sq :
    Integrable (fun u => ‖shift P.R P.m u‖^2) (ga n) ∧
    (∫ u, ‖shift P.R P.m u‖^2 ∂ga n) ≤ 2*(n:ℝ) := by
  obtain ⟨hi,he⟩ := P.cost 0
  simp only [add_zero,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hi he
  refine ⟨hi,he.trans ?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by unfold sC; linarith [P.h0]) (by positivity)

lemma Proposal.shift_mem : MemLp (shift P.R P.m) 2 (ga n) :=
  (memLp_two_iff_integrable_sq_norm P.measurable.aestronglyMeasurable).mpr P.shift_sq.1

def Proposal.pay (i : ι) (u : E n) := ⟪x i, shift P.R P.m u⟫
def Proposal.fee (a : ℝ) (i : ι) (u : E n) := 0.65 * ⟪resid a P.f (x i),P.g u⟫
def Proposal.adj (a : ℝ) (i : ι) (u : E n) := P.pay i u - P.fee a i u
def Proposal.B (z : E n × E n) := P.A z - (0.65:ℝ) • P.g z.1
lemma Proposal.B_mem : MemLp P.B 2 (ga₂ n) :=
  P.Ai.sub ((P.gi.comp_measurePreserving (fst_m n)).const_smul (0.65:ℝ))

lemma Layer.norm {f x : E n} {a : ℝ} (L : Layer f a) (hx : InLayer f a x) :
    ‖resid a f x‖ ≤ 1 := by nlinarith [L.cost hx,sq_nonneg a]

end BU
