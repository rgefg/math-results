import SOBase
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.SO
open MC MC.Curve

def bad {ι : Type} [Fintype ι] (p q : ι → ℝ) (K : ℝ) : ℝ :=
  ∑ i, if K*p i < q i then q i else 0

def Reject : Prop := ∀ {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n}
    {p q : ι → ℝ} {θ t K : ℝ}, Setup x θ t → 0<t → t≤1/2 → Law p →
    Slice x p q θ (n*t) (n*t) k → 32 ≤ n*t^3 → k*(4*θ^2) ≤ (n*t)^2*t →
    exp (info x q θ k+5*n*t) ≤ K →
    av (mass x q θ) (fun z : Hist n k => bad p (post x q θ z) K) ≤ 2*t

def Budget : Prop := ∀ {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n}
    {p q : ι → ℝ} {θ t K B C : ℝ}, Setup x θ t → 0<t → t≤1/2 → Law p →
    Slice x p q θ (n*t) (n*t) k → 32 ≤ n*t^3 → k*(4*θ^2) ≤ (n*t)^2*t →
    exp (info x q θ k+5*n*t) ≤ K → 0 ≤ C →
    (∀ μ ν : ι → ℝ, Law μ → Law ν → ∀ z : E n, 
      2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 ≤ n*(B+C*(bad p μ K + bad p ν K))) →
    4*(1-t)^2 * S (v x q θ) (Δ n θ) k ≤ B + 4*C*t
end MM.SO
