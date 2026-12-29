import SORates
import DAExpand
import DAShell
import DAEndpoint
import SOBBudget
import SOBScalar
open Real Filter MM MM.SO

theorem prescribed_diameter_uniform : ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ 1 < Real.sqrt (1/b^2+κ)-ε ∧ 0 < b/2-ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → Metric.diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ (Real.sqrt (1/b^2+κ)-ε)^n ∧
          ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
          ∀ x ∈ S, ∃ j, dist x (Y j) ≤ b/2-ε :=
  endpoint (rates expand (mixed expand shell) budget scalar)
#print prescribed_diameter_uniform
#print axioms prescribed_diameter_uniform
