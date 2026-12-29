import DPInterfaces
open Real Filter
noncomputable section
namespace MM.DP
def CapUpper : Prop := ∀ t w a : ℝ, 0<t → t<1 → 0<w → w<1-t^2 → 1-t^2<2*w → 0<a →
  ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
   Law p → (∀ i, ‖x i‖=1) →
   (∀ z : E n, (∑ i, if ‖x i-z‖^2 ≤ w-δ then p i else 0) ≤ exp (n*(log w/2+δ))) →
   ∀ g : E n, ‖g‖ ≤ 1 → mass x p t g ≤ exp (n*(log (1-t^2)/2+a))
end MM.DP
