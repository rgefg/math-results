import SOFinal
import Mathlib.Analysis.NormedSpace.Pointwise
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Metric Filter
open scoped Pointwise
noncomputable section
namespace SecondCheck

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Fixed := ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ 1 < Real.sqrt (1/b^2+κ)-ε ∧ 0 < b/2-ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (Space n),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ (Real.sqrt (1/b^2+κ)-ε)^n ∧ ∃ Y : Fin k → Space n,
        ∀ x ∈ S, ∃ j, dist x (Y j) ≤ b/2-ε

def Target :=
  ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∀ᶠ n : ℕ in atTop, ∀ X : Set (Space n), Bornology.IsBounded X → 0 < diam X →
      ∃ Z : Finset (Space n), (Z.card:ℝ) ≤ (Real.sqrt (1/b^2+1/2-d))^n ∧
        ∀ x ∈ X, ∃ y ∈ Z, x ∈ ball y ((b/2-d*b^3) * diam X)

theorem transfer (u : Fixed) : Target := by
  classical
  obtain ⟨κ,hκ,hκ',h⟩ := u
  let d := (1/2-κ)/20
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1/4 := by unfold d; linarith
  refine ⟨d,hd,hd',?_⟩
  intro b hb hb'
  let c := b / (1+4*d*b^2)
  have hden : 0 < 1+4*d*b^2 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have hh : d*b^2 ≤ 1/4 := by
    have h₁ : b^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_right hd.le h₁).trans hd'.le
  have hle : c/2 ≤ b/2-d*b^3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ hden).mpr
    have hp : 0 ≤ d*b^3*(1-4*(d*b^2)) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hcb : c ≤ 1 := by nlinarith [show 0<d*b^3 by positivity]
  have hbound : 1/c^2+κ ≤ 1/b^2+1/2-d := by
    have h0 : 1/c^2 = 1/b^2 + 8*d + 16*d*(d*b^2) := by
      dsimp only [c]
      field_simp
      ring
    rw [h0]
    have hk : 20*d = 1/2-κ := by unfold d;ring
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le]
  obtain ⟨e,he,hk,hr,hh'⟩ := h c hc hcb
  filter_upwards [hh'] with n hn
  intro X hX hx
  let D := diam X
  have hp : 0 < D := hx
  have h1 : diam (D⁻¹ • X) = 1 := by
    rw [diam_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨k,hN,Y,hY⟩ := hn _ (hX.smul₀ D⁻¹) h1
  refine ⟨Finset.univ.image (fun j => D • Y j),?_,?_⟩
  · have hu : (Finset.univ.image (fun j => D • Y j)).card ≤ k :=
      Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
    exact (Nat.cast_le.mpr hu).trans (hN.trans (pow_le_pow_left₀ (by linarith)
      ((sub_le_self _ he.le).trans (Real.sqrt_le_sqrt hbound)) _))
  intro x hx'
  obtain ⟨j,hj⟩ := hY (D⁻¹ • x) (Set.smul_mem_smul_set hx')
  refine ⟨D • Y j,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,?_⟩
  rw [Metric.mem_ball]
  have ht := dist_smul₀ D (D⁻¹ • x) (Y j)
  rw [smul_inv_smul₀ hp.ne', Real.norm_eq_abs, abs_of_pos hp] at ht
  rw [ht,mul_comm (b/2-d*b^3)]
  exact mul_lt_mul_of_pos_left (hj.trans_lt (by linarith)) hp


theorem open_cubic_margin :
  ∃ d : ℝ, 0 < d ∧ d < 1/4 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∀ᶠ n : ℕ in atTop, ∀ X : Set (Space n), Bornology.IsBounded X → 0 < diam X →
      ∃ Z : Finset (Space n), (Z.card:ℝ) ≤ (Real.sqrt (1/b^2+1/2-d))^n ∧
        ∀ x ∈ X, ∃ y ∈ Z, x ∈ ball y ((b/2-d*b^3) * diam X) :=
  transfer prescribed_diameter_uniform
#print axioms prescribed_diameter_uniform
#print axioms open_cubic_margin
#print open_cubic_margin
end SecondCheck
