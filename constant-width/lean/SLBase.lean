import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace SL
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Body {n : ℕ} (K : Set (E n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧
    (∀ v : E n, ‖v‖=1 → ∃ p ∈ K, ∃ q ∈ K, ⟪v,p-q⟫=2 ∧
      ∀ x ∈ K, ∀ y ∈ K, ⟪v,x-y⟫ ≤ 2)
def Complete : Prop := ∀ {n : ℕ}, 0<n → ∀ K : Set (E n), K.Nonempty →
    (∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2) → ∃ L : Set (E n), Body L ∧ K ⊆ L
def BM : Prop := ∀ {n : ℕ}, 0<n → ∀ A B C : Set (E n),
    IsCompact A → IsCompact B → IsCompact C → Convex ℝ A → Convex ℝ B → Convex ℝ C →
    0 < volume.real A → 0 < volume.real B →
    ∀ t : ℝ, 0 < t → t < 1 → (∀ x ∈ A, ∀ y ∈ B, (1-t) • x + t • y ∈ C) →
    (volume.real A)^(1-t) * (volume.real B)^t ≤ volume.real C
def ballVol (n : ℕ) := volume.real (Metric.ball (0:E n) 1)
def Limit : Prop := ∀ v : ℕ → ℝ, (∀ n, 0<n → 0 ≤ v n) →
    (∃ C : ℝ, 0<C ∧ ∀ n k j : ℕ, 0<n → 0<k → j<n →
      (√(k:ℝ))^(k*n+j) * v (k*n+j) ≤ (C*n*v n)^k * (4*√(k:ℝ))^j) →
    ∃ r : ℝ, Tendsto (fun n : ℕ => (v n / ballVol n) ^ (1/(n:ℝ))) atTop (nhds r)
end SL
