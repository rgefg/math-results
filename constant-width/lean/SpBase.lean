import SLBase
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Pointwise BigOperators Classical
noncomputable section
namespace SL
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def Acute {n : ℕ} (d : ℝ) (A : Set (E n)) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ (∀ z ∈ A, ‖z‖=1) ∧
  (∀ y ∈ A, ∀ z ∈ A, d ≤ ⟪y,z⟫) ∧
  (∀ x : E n, ‖x‖=1 → (∀ y ∈ A, d ≤ ⟪x,y⟫) → x ∈ A)

def Sector {n : ℕ} (c : ℝ) (A : Set (E n)) : Set (E n) :=
  {x | ‖x‖ ≤ 1 ∧ ∀ z ∈ A, c*‖x‖ ≤ ⟪x,z⟫}

def Panel {n : ℕ} (c : ℝ) (A : Set (E n)) (s t : ℝ) : Set (E n) :=
  {x | ‖x‖^2 ≤ s ∧ ∀ z ∈ A, c*‖x‖ ≤ ⟪x,z⟫ + t}

def SpComplete : Prop := ∀ {n : ℕ}, 0<n → ∀ d : ℝ, 0 ≤ d → d<1 →
  ∀ K : Set (E n), K.Nonempty → (∀ x ∈ K, ‖x‖=1) →
  (∀ x ∈ K, ∀ y ∈ K, d ≤ ⟪x,y⟫) →
  ∃ A : Set (E n), Acute d A ∧ K ⊆ A

def SpCenter : Prop := ∀ {n : ℕ}, 0<n → ∀ d : ℝ, 0 ≤ d → d<1 →
  ∀ A : Set (E n), Acute d A →
    ∃ e : E n, ‖e‖ = 1 ∧ ∀ z ∈ A, √(d + (1-d)/(n+1)) ≤ ⟪e,z⟫

def SpBM : Prop := BM → ∀ {n k : ℕ}, 0<n → 0<k →
  ∀ c : ℝ, 0 ≤ c → ∀ A : Set (E n), A.Nonempty →
  ∀ s t : Fin k → ℝ, (∑ i, s i) ≤ k*(1+1/(n:ℝ)^2) → (∑ i, t i) ≤ k*(1/(n:ℝ)^2) →
  (∏ i, volume.real (Panel c A (s i) (t i))) ≤
    (volume.real (Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2)))^k

def SpLimit : Prop := ∀ v : ℕ → ℝ, (∀ n, 0<n → 0 ≤ v n) →
    (∃ C : ℝ, 0<C ∧ ∀ n k j : ℕ, 0<n → 0<k → j<n →
      (√(k:ℝ))^(k*n+j) * v (k*n+j) ≤ (C*n^6*v n)^k * (4*√(k:ℝ))^j) →
    ∃ r : ℝ, Tendsto (fun n : ℕ => (v n / ballVol n) ^ (1/(n:ℝ))) atTop (nhds r)
end SL
