import BBLift
import BBColorC
import BBJung
noncomputable section
open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
namespace BU.Grid

def cap (n : ℕ) : ℕ := ⌊10^40*(n:ℝ)^4*bC^n⌋₊
def size (n : ℕ) := (q+1)*cap (n+1)

variable {n : ℕ}
lemma slice (hc : UnitColor (n+1)) {ι : Type} [Fintype ι] (x : ι → E n)
    (hcard : Fintype.card ι ≤ (10^40 * (n+1)^3)^(n+1))
    (hx : ∀ i, ‖x i‖^2 ≤ 1/2) (hd : ∀ i j, dist (x i) (x j) ≤ 1)
    (t : Fin (q+1)) (ht : ∀ i, tier (x i) = t) :
    ∃ c : ι → Fin (cap (n+1)), ∀ i j, 1 - 3*δ ≤ dist (x i) (x j) → c i ≠ c j := by
  have h (i : ι) : base t ≤ ‖x i‖^2 ∧ ‖x i‖^2 ≤ base t + δ := by
    rw [← ht i]
    exact tier_bounds (hx i)
  let y := fun i => point (base t) (x i)
  let e := fun i j => 1 - 3*δ ≤ dist (x i) (x j)
  obtain ⟨k,c,hk,he⟩ := hc y e hcard
    (fun i => point_unit (h i).1 (hx i))
    (fun i j => point_pos (h i).1 (h j).1 (hx i) (hd i j))
    (fun i j => point_small (h i).1 (h j).1 (h i).2 (h j).2 (hx i) (hx j))
    (fun i j hij => by unfold e at *; rw [dist_comm]; exact hij)
  have hk' : k ≤ cap (n+1) := Nat.le_floor hk
  exact ⟨fun i => Fin.castLE hk' (c i), fun i j hij heq =>
    he i j hij (Fin.castLE_injective hk' heq)⟩

lemma centered (hc : UnitColor (n+1)) (x : Pixels n → E n)
    (hx : ∀ i, ‖x i‖^2 ≤ 1/2) (hd : ∀ i j, dist (x i) (x j) ≤ 1) :
    ∃ c : Pixels n → Fin (size n), ∀ i j, c i = c j → dist (x i) (x j) < 1 - 3*δ := by
  classical
  let I := fun t => {i : Pixels n // tier (x i) = t}
  have H (t : Fin (q+1)) :
      ∃ c : I t → Fin (cap (n+1)), ∀ i j : I t,
        1 - 3*δ ≤ dist (x i) (x j) → c i ≠ c j :=
    slice hc (fun i : I t => x i) ((Fintype.card_subtype_le _).trans (card n))
      (fun i => hx i) (fun i j => hd i j) t (fun i => i.2)
  choose c he using H
  let f := fun i => (tier (x i), c (tier (x i)) ⟨i,rfl⟩)
  refine ⟨fun i => finProdFinEquiv (f i), ?_⟩
  intro i j hij
  have heq := finProdFinEquiv.injective hij
  have h₁ : tier (x i) = tier (x j) := congrArg Prod.fst heq
  have h₂ : c (tier (x i)) ⟨i,rfl⟩ = c (tier (x j)) ⟨j,rfl⟩ := congrArg Prod.snd heq
  have aux (t) (h : tier (x i) = t) : c (tier (x i)) ⟨i,rfl⟩ = c t ⟨i,h⟩ := by
    subst t; rfl
  rw [aux _ h₁] at h₂
  exact lt_of_not_ge (fun hh => he (tier (x j)) ⟨i,h₁⟩ ⟨j,rfl⟩ hh h₂)

lemma finite_color (hc : UnitColor (n+1)) (x : Pixels n → E n)
    (hd : ∀ i j, dist (x i) (x j) ≤ 1) :
    ∃ c : Pixels n → Fin (size n), ∀ i j, c i = c j → dist (x i) (x j) < 1 - 3*δ := by
  obtain ⟨a,ha⟩ := jung (Set.finite_range x) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hd i j)
  obtain ⟨c,he⟩ := centered hc (fun i => x i - a)
    (fun i => ha _ (Set.mem_range_self i))
    (fun i j => by simpa only [dist_sub_right] using hd i j)
  exact ⟨c, fun i j hij => by simpa only [dist_sub_right] using he i j hij⟩

end BU.Grid
