import DPFinal
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.SO
open MC MC.Curve

def Expand : Prop := ∀ s ε : ℝ, 0<s → 0<ε →
  ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
    Law p → ∀ A r : ℝ, s ≤ r → r ≤ 7*s/4 →
    Light x p s (exp (-(n:ℝ)*A)) → Light x p r (exp (-(n:ℝ)*(A-log (r/s)/2-ε)))

def Mixed : Prop := ∃ c : ℝ, 0<c ∧ c<R ∧
  ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x y : ι → E n) (p q : ι → ℝ),
    Law p → Law q → (∀ i j, ‖x i-y j‖^2 ≤ (n:ℝ)/4) →
    Light x p (1/16) (exp (-(n:ℝ)*c)) → Light y q (1/16) (exp (-(n:ℝ)*c)) → False

def Uniform : Prop := ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ 1 < Real.sqrt (1/b^2+κ)-ε ∧ 0 < b/2-ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → Metric.diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ (Real.sqrt (1/b^2+κ)-ε)^n ∧
          ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
          ∀ x ∈ S, ∃ j, dist x (Y j) ≤ b/2-ε
end MM.SO
