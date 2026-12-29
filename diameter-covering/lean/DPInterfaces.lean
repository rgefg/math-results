import GCOpen
open Real Filter Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
def SmallVolume : Prop := ∀ D : ℝ, 0 < D → D < 2 → ∃ a : ℝ, 0 < a ∧
  ∀ᶠ n : ℕ in atTop, ∀ (S : Set (E n)), (∀ u ∈ S, ∀ v ∈ S, dist u v ≤ D) →
    volume.real S ≤ exp (-(n:ℝ)*a)*C.vol n
def mass {n : ℕ} {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ) (t : ℝ) (g : E n) :=
  ∑ i, if t < ⟪x i,g⟫ then p i else 0
def HeavyOpposites : Prop := ∀ t δ : ℝ, 0<t → t<1 → 0<δ → ∃ a : ℝ, 0<a ∧
  ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
   Law p → (∀ i, ‖x i‖=1) →
   (∀ g : E n, ‖g‖ ≤ 1 → mass x p t g ≤ exp (n*(log (1-t^2)/2+a))) →
   ∃ g h : E n, ‖g‖ ≤ 1 ∧ ‖h‖ ≤ 1 ∧ ‖g+h‖ < δ ∧
    exp (n*(log (1-t^2)/2-δ)) < mass x p t g ∧ exp (n*(log (1-t^2)/2-δ)) < mass x p t h
def Cross : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → E n) (y : κ → E n)
    (p : ι → ℝ) (q : κ → ℝ), Law p → Law q → (∀ i, ‖x i‖=1) → (∀ j, ‖y j‖=1) →
    (∀ i j, -(1/3:ℝ) ≤ ⟪x i,y j⟫) → Caps x p δ → Caps y q δ → False
end MM.DP
