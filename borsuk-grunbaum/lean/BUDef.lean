import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace BU

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def density {n : ℕ} (x : E n) : ℝ :=
  Real.exp (-(‖x‖^2 / 2)) / (Real.sqrt (2 * Real.pi))^n
def ga (n : ℕ) : Measure (E n) :=
  volume.withDensity fun x => ENNReal.ofReal (density x)
def s : ℝ := 11 / 100
def b0 : ℝ := 116509 / 100000
def M0 : ℝ := (1 - s^2) * b0^2

structure Reflect {n : ℕ} (R : E n → E n) : Prop where
  zero : R 0 = 0
  even : ∀ x, R (-x) = R x
  lip : LipschitzWith 1 R
  pieces : ∃ S : Finset (E n →ₗ[ℝ] E n), ∀ x, ∃ L ∈ S, R x = L x
end BU
