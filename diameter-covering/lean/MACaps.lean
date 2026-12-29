import MABase
noncomputable section
open Real Filter
open scoped RealInnerProductSpace
namespace MM

def rate (t : ℝ) : ℝ := Real.log (max (2/3) (1-t^2)) / 2

def Caps {ι : Type} [Fintype ι] {n : ℕ} (x : ι → E n) (p : ι → ℝ) (δ : ℝ) : Prop :=
    ∀ z : E n, ‖z‖ = 1 →
      (∑ i, if Real.sqrt (1/3)+δ ≤ ⟪x i,z⟫ then p i else 0) ≤
        Real.exp (n * (Real.log (2/3) / 2 + δ))

end MM
