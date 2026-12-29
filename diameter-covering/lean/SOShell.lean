import SOBase
open Real Filter
noncomputable section
namespace MM.SO
open MC

def Shell : Prop := ∃ η : ℝ, 0<η ∧ η≤1/1000 ∧
  ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x y : ι → E n) (p q : ι → ℝ),
    Law p → Law q → (∀ i j, ‖x i-y j‖^2 ≤ (n:ℝ)/4) →
    Light x p (1/16) (exp (-(n:ℝ)*(R-η))) → Light y q (1/16) (exp (-(n:ℝ)*(R-η))) →
    ¬Light x p (3/32+η) (exp (-(n:ℝ)*η)) →
    ¬Light y q (3/32+η) (exp (-(n:ℝ)*η)) → False
end MM.SO
