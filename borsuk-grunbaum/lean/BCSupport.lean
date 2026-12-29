import BCMain
import BCBin
import BCCost

open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {x : ι → E n} (P : Proposal x) {a : ℝ} {e : ι → ι → Prop}
set_option maxHeartbeats 900000

def gap (P : Proposal x) (a : ℝ) (i : ι) (g : E n → ι) (z : E n) :=
  ⟪x (g z), shift P.R P.m z⟫ - ⟪x i, shift P.R P.m z⟫ -
    √(n:ℝ)*(supportC P.h a + κ)

def Proposal.Low (a : ℝ) (S : Finset ι) (e : ι → ι → Prop) :=
  ∀ i ∈ S, ∀ g : E n → ι, Measurable g → (∀ z, g z ∈ S ∧ e i (g z)) →
    (∫ z, P.pay (g z) z ∂ga n) ≤ √(n:ℝ)*(supportC P.h a + κ)

lemma Proposal.group_low (hn : 0 < n) (L : Layer P.f a) (X S : Finset ι)
    (hS : S ⊆ X) (hX : ∀ i ∈ X, InLayer P.f a (x i))
    (he : ∀ i j, e i j → ⟪x i,x j⟫ ≤ δ)
    (N : ι → Finset ι) (hN : ∀ i j, j ∈ N i ↔ j ∈ X ∧ e i j)
    (j : Fin JCount) (hgrp : ∀ i ∈ S, P.Grouped a (N i) j) :
    P.Low a S e := by
  intro i hi g mg hg
  have hmg : Measurable (fun z => x (g z)) := (measurable_of_countable x).comp mg
  have hh (z) := hX (g z) (hS (hg z).1)
  have h₁ := (hgrp i hi).2 g mg (fun z => (hN _ _).mpr ⟨hS (hg z).1,(hg z).2⟩)
  have h₂ : band n j + (∫ v, P.fee a (g v) v ∂ga n) ≤ P.cap a := by
    apply P.fee_bound hn L hmg hh
    intro v
    obtain ⟨f,mf,hf,hb⟩ := (hgrp _ (hg v).1).1
    refine ⟨f,(measurable_of_countable x).comp mf,?_,hb⟩
    intro u
    have hv := (hN _ _).mp (hf u)
    exact ⟨hX _ hv.1,he _ _ hv.2⟩
  unfold Proposal.adj at h₁
  rw [integral_sub (P.pay_int hmg (fun z => (hh z).unit)) (P.fee_int L hmg hh)] at h₁
  unfold Proposal.cap κ at h₂
  unfold κ
  unfold δ at h₁
  linarith only [h₁,h₂,sqrt_nonneg (n:ℝ)]

lemma Proposal.average {S : Finset ι} (hX : ∀ i ∈ S, InLayer P.f a (x i))
    (hl : P.Low a S e) (i : ι) (hi : i ∈ S) (g : E n → ι) (mg : Measurable g)
    (hg : ∀ z, g z ∈ S ∧ e i (g z)) :
    Integrable (gap P a i g) (ga n) ∧ (∫ z, gap P a i g z ∂ga n) ≤ 0 := by
  have hmg : Measurable (fun z => x (g z)) := (measurable_of_countable x).comp mg
  have iF := P.pay_int hmg (fun z => (hX _ (hg z).1).unit)
  have iT := ii_const (x i) P.measurable P.integrable
  let D := √(n:ℝ)*(supportC P.h a + κ)
  have iD := integrable_const (μ:=ga n) D
  refine ⟨(iF.sub iT).sub iD,?_⟩
  change (∫ z, P.pay (g z) z - ⟪x i, shift P.R P.m z⟫ - D ∂ga n) ≤ 0
  erw [integral_sub (iF.sub iT) iD,integral_sub iF iT,P.ctr,integral_const]
  simp only [sub_zero,measureReal_univ_eq_one,one_smul,sub_nonpos]
  exact hl _ hi g mg hg

end BU
