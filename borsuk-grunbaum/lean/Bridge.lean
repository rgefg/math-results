import GCompare
import BBGrid
import Mathlib.Data.Nat.Lattice
noncomputable section
open Filter Metric
namespace Independent
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

def parts {n : ℕ} (S : Set (Ambient n)) (k : ℕ) : Prop :=
  ∃ c : Ambient n → Fin k, ∀ j, diam {x ∈ S | c x = j} < diam S
def balls {n : ℕ} (S : Set (Ambient n)) (k : ℕ) : Prop :=
  ∃ y : Fin k → Ambient n, S ⊆ ⋃ j, closedBall (y j) (1/2)
def BSet (n : ℕ) : Set ℕ :=
    {k | ∀ S : Set (Ambient n), Bornology.IsBounded S → 0 < diam S → parts S k}
def GSet (n : ℕ) : Set ℕ :=
    {k | ∀ S : Set (Ambient n), Bornology.IsBounded S → diam S = 1 → balls S k}
def b (n : ℕ) : ℕ := sInf (BSet n)
def g (n : ℕ) : ℕ := sInf (GSet n)
def bPoint {n : ℕ} (S : Set (Ambient n)) := sInf {k | parts S k}
def gPoint {n : ℕ} (S : Set (Ambient n)) := sInf {k | balls S k}

theorem finite_cover {n : ℕ} (hn : 1 ≤ n) : (GSet n).Nonempty := by
  classical
  let e := Fintype.equivFin (BU.Grid.Pixels n)
  refine ⟨Fintype.card (BU.Grid.Pixels n),?_⟩
  intro S hS hd
  obtain ⟨o,ho⟩ : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, diam_empty] at hd
    norm_num at hd
  let T := (fun x => x-o) '' S
  have hz : (0 : Ambient n) ∈ T := ⟨o,ho,sub_self _⟩
  have hb : ∀ y ∈ T, ‖y‖ ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← dist_eq_norm,← hd]
    exact dist_le_diam_of_mem hS hx ho
  obtain ⟨r,_,hr⟩ := BU.Grid.net hn ⟨0,hz⟩ hb
  refine ⟨fun i => r (e.symm i)+o,?_⟩
  intro x hx
  apply Set.mem_iUnion.mpr
  let j := BU.Grid.pixel (x-o)
  refine ⟨e j,?_⟩
  simp only [mem_closedBall, e.symm_apply_apply,dist_eq_norm,← sub_sub]
  have hv := hr (x-o) ⟨x,hx,rfl⟩
  rw [dist_eq_norm,BU.Grid.δ_val] at hv
  rw [sub_right_comm]
  exact hv.trans (by norm_num)

theorem exact_statement (h : G3.ExponentialGap) :
    ∀ᶠ n : ℕ in atTop,
      IsLeast (BSet n) (b n) ∧ IsLeast (GSet n) (g n) ∧
      (1.000037:ℝ)^n * b n < g n ∧
      ∃ S : Set (Ambient n), S.Finite ∧ diam S = 1 ∧
        IsLeast {k | parts S k} (bPoint S) ∧ IsLeast {k | balls S k} (gPoint S) ∧
        (1.000037:ℝ)^n * bPoint S < gPoint S := by
  unfold G3.ExponentialGap at h
  filter_upwards [h,eventually_ge_atTop 1] with n H hn
  obtain ⟨k,S,_,hpart,hs,hd,hg⟩ := H
  have hk : k ∈ BSet n := hpart
  have bmin : IsLeast (BSet n) (b n) := ⟨Nat.sInf_mem ⟨k,hk⟩,fun _ hl => Nat.sInf_le hl⟩
  have gmin : IsLeast (GSet n) (g n) :=
    ⟨Nat.sInf_mem (finite_cover hn),fun _ hl => Nat.sInf_le hl⟩
  have aux (m : ℕ) (hb : balls S m) : (1.000037:ℝ)^n * k < m := by
    obtain ⟨y,hy⟩ := hb
    exact (hg m y (fun x hx => by
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hy hx)
      exact ⟨j,mem_closedBall.mp hj⟩)).2
  have hgS : balls S (g n) := gmin.1 S hs.isBounded hd
  have hbS : parts S k := hk S hs.isBounded (by rw [hd]; norm_num)
  have hbp : IsLeast {l | parts S l} (bPoint S) :=
    ⟨Nat.sInf_mem ⟨k,hbS⟩,fun _ hl => Nat.sInf_le hl⟩
  have hgp : IsLeast {l | balls S l} (gPoint S) :=
    ⟨Nat.sInf_mem ⟨g n,hgS⟩,fun _ hl => Nat.sInf_le hl⟩
  refine ⟨bmin,gmin,?_,S,hs,hd,hbp,hgp,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bmin.2 hk)) (by positivity))
      (aux _ hgS)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hbp.2 hbS)) (by positivity))
      (aux _ hgp.1)
#print axioms exact_statement
end Independent
