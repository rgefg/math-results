import SOBase
open Real Filter
noncomputable section
namespace MM.SO
open MC
def Rates : Prop := ∃ C : ℝ, 0<C ∧ C<R ∧ ∀ s L : ℝ, 0<s → s ≤ 1/4 → C < L →
  1/4+(exp (2*C)-1)*s < exp (2*L)*s → ∀ᶠ n : ℕ in atTop, Hard s L n
end MM.SO
