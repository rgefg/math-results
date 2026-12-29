import KPeel
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev E (I : Type) := EuclideanSpace ℝ (I × I)
def met (I : Type) [Fintype I] : Set (E I) := {x |
  (∀ i, x (i,i) = 0) ∧
  (∀ i j k, x (i,j) - x (i,k) - x (j,k) ≤ 0) ∧
  (∀ i j k, x (i,j) + x (i,k) + x (j,k) ≤ 2)}

theorem symm {x : E I} (hx : x ∈ met I) (i j : I) : x (i,j) = x (j,i) := by
  have hd := hx.1 i; have hd' := hx.1 j
  linarith [hx.2.1 i j i,hx.2.1 j i j]

theorem signs {a b c u v w : ℝ}
    (ha : a-b-c ≤ 0) (hb : b-a-c ≤ 0) (hc : c-a-b ≤ 0) (hh : a+b+c ≤ 2)
    (gu : u-v-w ≤ 0) (gv : v-u-w ≤ 0) (gw : w-u-v ≤ 0) (gg : u+v+w ≤ 2) :
    |a-u| + |b-v| + |c-w| ≤ 2 := by
  rcases abs_choice (a-u) with h|h <;> rcases abs_choice (b-v) with h₁|h₁ <;>
    rcases abs_choice (c-w) with h₂|h₂ <;> rw [h,h₁,h₂] <;> linarith

theorem width {x y : E I} (hx : x ∈ met I) (hy : y ∈ met I) (i j k : I) :
    |x (i,j)-y (i,j)| + |x (i,k)-y (i,k)| + |x (j,k)-y (j,k)| ≤ 2 := by
  apply signs (hx.2.1 i j k) _ _ (hx.2.2 i j k) (hy.2.1 i j k) _ _ (hy.2.2 i j k)
  · simpa only [symm hx k j] using hx.2.1 i k j
  · simpa only [symm hx j i,symm hx k i] using hx.2.1 j k i
  · simpa only [symm hy k j] using hy.2.1 i k j
  · simpa only [symm hy j i,symm hy k i] using hy.2.1 j k i

theorem energy (x y : E I) :
    (dist x y)^2 = mass (fun i j => |x (i,j)-y (i,j)|) univ := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp only [Fintype.sum_prod_type,Real.dist_eq,mass]

theorem bound {x y : E I} (hx : x ∈ met I) (hy : y ∈ met I) :
    2 * dist x y ^ 2 ≤ (Fintype.card I : ℝ)^2 := by
  rw [energy]
  simpa only [card_univ] using
    peel (fun i j => |x (i,j)-y (i,j)|) (fun _ _ => abs_nonneg _)
      (fun i => by simp [hx.1,hy.1])
      (fun i j => by dsimp only;rw [symm hx i j,symm hy i j]) (width hx hy) univ

theorem metricBound {x y : E I} (hx : x ∈ met I) (hy : y ∈ met I) :
    dist x y ≤ Real.sqrt ((Fintype.card I : ℝ)^2/2) := by
  apply Real.le_sqrt_of_sq_le
  linarith [bound hx hy]

theorem bounded : Bornology.IsBounded (met I) :=
  Metric.isBounded_iff.2 ⟨_,fun _ hx _ hy => metricBound hx hy⟩

theorem diamBound : Metric.diam (met I) ≤ Real.sqrt ((Fintype.card I : ℝ)^2/2) :=
  Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun _ hx _ hy => metricBound hx hy

