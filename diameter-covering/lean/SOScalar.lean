import SOBase
open Real Filter
noncomputable section
namespace MM.SO
open MC MC.Curve
def Scalar : Prop := ∀ s L C : ℝ, 0<s → s ≤ 1/4 → 0<C → C<R → C<L →
    1/4+(exp (2*C)-1)*s < exp (2*L)*s →
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ᶠ m : ℕ in atTop,
    let t := 1/(m:ℝ)
    ∃ N : ℕ, m ≤ N ∧ ∀ (v I : ℕ → ℝ) (d : ℝ) (l : ℕ), Curve v I d t → (l:ℝ)*d=t →
      (∀ r ≤ N, v (r*l) ≤ exp (2*C)*s-3*t*(exp (2*C)*s) → L-C-t-5*t ≤ I (r*l)) →
      ∃ r ≤ N, I (r*l) ≤ L-C ∧
        1-4*s+2*δ + 4*(40/δ)*t < 4*(1-t)^2*S v d (r*l)
end MM.SO
