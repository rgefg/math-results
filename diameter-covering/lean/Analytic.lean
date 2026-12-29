import MCSphere
import PBBase
open Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.MC

def Gegen : Prop := ∀ n : ℕ, 1 ≤ n →
  ∃ (m : ℕ), n ≤ 2*m ∧ 2*m ≤ n+2 ∧
    ∃ p : ℝ → ℕ → ℂ,
      (∀ t : ℝ, |t| ≤ 1 → ∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun k : ℕ => p t k * z^k) ((PB.quad t z ^ m)⁻¹)) ∧
      (∀ t : ℝ, p t 0 = 1) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → E n) (q : ι → ℝ), (∀ i, ‖x i‖=1) →
      ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧
      (∑ i, ∑ j, (q i : ℂ) * (q j : ℂ) * p ⟪x i,x j⟫ k) = (a:ℂ)

end MM.MC
