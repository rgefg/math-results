import GCompare
import BCFinal

open Metric Filter
theorem exponential_separation :
  ∀ᶠ n : ℕ in atTop,
    ∃ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
      (k:ℝ) ≤ (1.16039:ℝ)^n ∧
      (∀ T : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded T → 0 < diam T →
        ∃ c : EuclideanSpace ℝ (Fin n) → Fin k, ∀ j, diam {x ∈ T | c x = j} < diam T) ∧
      S.Finite ∧ diam S = 1 ∧
      ∀ (m : ℕ) (Y : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2) →
        (1.160434:ℝ)^n < (m:ℝ) ∧ (1.000037:ℝ)^n * (k:ℝ) < (m:ℝ) :=
  G3.compare BU.borsuk_upper

#print exponential_separation
#print axioms exponential_separation
