import GCJoin
import MAGenEnd
open Filter Metric

theorem equal_diameter_strict :
    ∃ c : ℝ, 1 < c ∧ c < Real.sqrt (3/2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ c^n ∧ ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
        ∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2 :=
  strict_of_generating GC.generating

#print equal_diameter_strict
#print axioms equal_diameter_strict
