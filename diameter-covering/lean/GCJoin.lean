import GCLift
import MACover
import PBSphere
open Filter Metric MM.MC

theorem strict_of_generating (g : GC.Generating) :
    ∃ c : ℝ, 1 < c ∧ c < Real.sqrt (3/2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ c^n ∧ ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
        ∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2 := by
  obtain ⟨s,B,hs,hs',hb,hb',h⟩ := obstruction (spherical (GC.gegen g))
  exact balls_of_hard s B hs hs' hb hb' h
#print axioms strict_of_generating
