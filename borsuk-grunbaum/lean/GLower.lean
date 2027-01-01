import GGrid
import GCover
open Filter Metric
theorem covering_lower :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (EuclideanSpace ℝ (Fin n)),
    S.Finite ∧ diam S = 1 ∧ ∀ k : ℕ, ∀ Y : Fin k → EuclideanSpace ℝ (Fin n),
    (∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2) → 1.160434^n < (k : ℝ) :=
  G3.unit_lower G3.grid
#print covering_lower
#print axioms covering_lower
