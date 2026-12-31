import SpBase
import SLCounts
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

def Growth : Prop := SpCenter → ∀ d c : ℝ, 0 ≤ d → d < 1 → 0 ≤ c → c ≤ d →
  ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ}, 0<n → ∀ A : Set (E n), Acute d A →
   volume.real (Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2)) ≤ C * volume.real (Sector c A)

def Choice (k n : ℕ) := (lists k (2*n^2)).product (lists k (2*n^2))
abbrev Digits (k : ℕ) := (Fin k → ℕ) × (Fin k → ℕ)
def sr (n a : ℕ) : ℝ := ((a:ℝ)+1)/(2*n^2)
def tr (n a b : ℕ) : ℝ := ((b:ℝ)+1)/(2*n^2) - (a:ℝ)/(2*n^2) - 1
def DigitBound : Prop := ∀ {k n : ℕ}, 0<n → 0<k →
  ∀ (s t : Fin k → ℝ), (∀ i, 0 ≤ s i) → (∀ i, 0 ≤ t i + s i + 1) →
  (∑ i, s i) ≤ k → (∑ i, t i) ≤ 0 →
  ∃ a ∈ Choice k n, (∀ i, s i ≤ sr n (a.1 i)) ∧
    (∀ i, t i ≤ tr n (a.1 i) (a.2 i)) ∧
    (∑ i, sr n (a.1 i)) ≤ k*(1+1/(n:ℝ)^2) ∧
    (∑ i, tr n (a.1 i) (a.2 i)) ≤ k*(1/(n:ℝ)^2)

end SL
