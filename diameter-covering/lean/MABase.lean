import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Obs (n : ℕ) := Fin n × Bool
abbrev Hist (n k : ℕ) := Fin k → Obs n
variable {ι : Type} [Fintype ι] {n : ℕ}

structure Law (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : (∑ i, p i) = 1

structure Setup (x : ι → E n) (θ b : ℝ) : Prop where
  npos : (0:ℝ) < n
  tpos : 0 < θ
  bpos : 0 < b
  blt : b < 1
  small : ∀ i j, |θ * x i j| ≤ b
  diam : ∀ i j, ‖x i - x j‖^2 ≤ (n:ℝ)

def sign (r : Bool) : ℝ := if r then 1 else -1
def step (θ : ℝ) (y : E n) (w : Obs n) := (1 + sign w.2 * (θ * y w.1)) / (2 * n)
def lik (θ : ℝ) (y : E n) {k : ℕ} (z : Hist n k) := ∏ j, step θ y (z j)

def avg (x : ι → E n) (p : ι → ℝ) := ∑ i, p i • x i
def var (x : ι → E n) (p : ι → ℝ) := ∑ i, p i * ‖x i - avg x p‖^2

def mass (x : ι → E n) (p : ι → ℝ) (θ : ℝ) {k : ℕ} (z : Hist n k) :=
  ∑ i, p i * lik θ (x i) z

def post (x : ι → E n) (p : ι → ℝ) (θ : ℝ) {k : ℕ} (z : Hist n k) (i : ι) :=
  p i * lik θ (x i) z / mass x p θ z

def ll (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (i : ι) {k : ℕ} (z : Hist n k) :=
  log (lik θ (x i) z / mass x p θ z)

def info (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (k : ℕ) :=
  ∑ i, p i * ∑ z : Hist n k, lik θ (x i) z * ll x p θ i z

def V (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (k : ℕ) :=
  ∑ z : Hist n k, mass x p θ z * var x (post x p θ z)

def v (x : ι → E n) (p : ι → ℝ) (θ : ℝ) (k : ℕ) := V x p θ k / n
def Δ (n : ℕ) (θ : ℝ) := θ^2/n
end MM
