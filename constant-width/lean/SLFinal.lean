import SLProduct
import SABM
import SLBComplete
import SLBCount
import SLCLimit
open Real MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace SL

theorem schramm_problem_2_existence :
    ∃ r : ℝ, Tendsto (fun n : ℕ =>
      (sInf {v : ℝ | ∃ K : Set (EuclideanSpace ℝ (Fin n)),
        (IsCompact K ∧ Convex ℝ K ∧
          (∀ u : EuclideanSpace ℝ (Fin n), ‖u‖=1 → ∃ p ∈ K, ∃ q ∈ K, ⟪u,p-q⟫=2 ∧
            ∀ x ∈ K, ∀ y ∈ K, ⟪u,x-y⟫ ≤ 2)) ∧ v = volume.real K} /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1/(n:ℝ))) atTop (nhds r) :=
  transfer complete bm count limit
#print schramm_problem_2_existence
#print axioms schramm_problem_2_existence
end SL
