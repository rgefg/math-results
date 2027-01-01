import BCFinal
import Symmetry
open Filter Metric
noncomputable section
namespace Independent

theorem least_gap :
    ∀ᶠ n : ℕ in atTop,
      IsLeast (BSet n) (b n) ∧ IsLeast (GSet n) (g n) ∧
      (1.000037:ℝ)^n * b n < g n ∧
      ∃ S : Set (Ambient n), S.Finite ∧ diam S = 1 ∧
        IsLeast {k | parts S k} (bPoint S) ∧ IsLeast {k | balls S k} (gPoint S) ∧
        (1.000037:ℝ)^n * bPoint S < gPoint S :=
  exact_statement (G3.compare BU.borsuk_upper)

theorem three_letters :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Ambient n), S.Finite ∧ permInv S ∧ 0 < diam S ∧
      (∀ x ∈ S, ∀ i, x i ∈ ({0,1.608405,3.643568} : Set ℝ)) ∧
      IsLeast {k | parts S k} (bPoint S) ∧
      ∀ m : ℕ, ∀ Y : Fin m → Ambient n, S ⊆ ⋃ j, closedBall (Y j) (diam S / 2) →
        (1.000037:ℝ)^n * bPoint S < m :=
  symmetric_hard (G3.compare BU.borsuk_upper)
#print least_gap
#print three_letters
#print axioms least_gap
#print axioms three_letters
end Independent
