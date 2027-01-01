import BCBase
noncomputable section
open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
namespace BU
def UnitColor (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → E n) (e : ι → ι → Prop),
    Fintype.card ι ≤ (10^40 * n^3)^n →
    (∀ i, ‖x i‖ = 1) →
    (∀ i j, 0 ≤ ⟪x i,x j⟫) →
    (∀ i j, e i j → ⟪x i,x j⟫ ≤ 1/1000000000) →
    (∀ i j, e i j → e j i) →
    ∃ (k : ℕ) (c : ι → Fin k), (k:ℝ) ≤ 10^40 * (n:ℝ)^4 * bC^n ∧
      ∀ i j, e i j → c i ≠ c j

end BU
