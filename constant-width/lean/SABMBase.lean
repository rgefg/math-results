import SLBase
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
open Set MeasureTheory Real Filter
namespace SL.Grid
abbrev F (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def box (a b : F n) := Set.pi univ fun i => Ioc (a i) (b i)
def cut (i : Fin n) (t : ℝ) := {x : F n | x i ≤ t}
def vol (s : Set (F n)) := volume.real s
def mix (t : ℝ) (x y : F n) := (1-t) • x + t • y
set_option maxHeartbeats 750000
theorem mbox (a b : F n) : MeasurableSet (box a b) :=
  (measurableSet_pi (to_countable _)).mpr (Or.inl fun _ _ => measurableSet_Ioc)
theorem mcut (i : Fin n) (t : ℝ) : MeasurableSet (cut i t) :=
  measurableSet_le (measurable_pi_apply i) measurable_const
theorem inbox {x a b : F n} : x ∈ box a b ↔ ∀ i, a i < x i ∧ x i ≤ b i := mem_univ_pi
theorem vbox {a b : F n} (h : a ≤ b) : vol (box a b) = ∏ i, (b i-a i) :=
  Real.volume_pi_Ioc_toReal h
theorem bfin {a b : F n} : volume (box a b) ≠ ⊤ :=
  measure_ne_top_of_subset (show box a b ⊆ Icc a b from fun _ hx =>
    ⟨fun i => ((inbox.mp hx) i).1.le, fun i => ((inbox.mp hx) i).2⟩)
    (isCompact_Icc.measure_lt_top.ne)
theorem vn (X : Set (F n)) : 0 ≤ vol X := measureReal_nonneg

def Fig (X : Set (F n)) (T : Finset (Fin n × ℝ)) : Prop :=
  MeasurableSet X ∧ ∃ a b : F n, X ⊆ box a b ∧ ∀ x ∈ X, ∀ y ∈ box a b,
    (∀ z ∈ T, x ∈ cut z.1 z.2 ↔ y ∈ cut z.1 z.2) → y ∈ X

variable {X : Set (F n)} {T : Finset (Fin n × ℝ)}
theorem Fig.fin (h : Fig X T) : volume X ≠ ⊤ := by
  obtain ⟨a,b,h₁,_⟩ := h.2
  exact measure_ne_top_of_subset h₁ bfin

theorem Fig.single (h : Fig X T) (hp : 0 < vol X) (he : T = ∅) :
    ∃ a b, X = box a b ∧ ∀ i, a i < b i := by
  obtain ⟨a,b,h₁,h₂⟩ := h.2
  have ne : X.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc] at hp
    simp [vol] at hp
  obtain ⟨x,hx⟩ := ne
  refine ⟨a,b,Subset.antisymm h₁ (fun y hy => h₂ x hx y hy (by simp [he])),fun i => ?_⟩
  exact lt_of_lt_of_le ((inbox.mp (h₁ hx)) i).1 ((inbox.mp (h₁ hx)) i).2

theorem Fig.halve {U : Finset (Fin n × ℝ)} (h : Fig X T) (i : Fin n) (s : ℝ)
    (hu : ∀ z ∈ T, z ∈ U ∨ z = (i,s)) :
    Fig (X ∩ cut i s) U ∧ Fig (X \ cut i s) U := by
  obtain ⟨hm,a,b,h₁,h₂⟩ := h
  constructor
  · let d := fun j => if j = i then min (b j) s else b j
    have he : ∀ y, y ∈ box a d ↔ y ∈ box a b ∧ y ∈ cut i s := by
      intro y
      rw [inbox,inbox]
      constructor
      · intro hy
        refine ⟨fun j => ⟨(hy j).1,?_⟩,?_⟩
        · by_cases hj : j=i
          · exact (hy j).2.trans (by simp [d,hj])
          · simpa [d,hj] using (hy j).2
        · change y i ≤ s
          exact (hy i).2.trans (by simp [d])
      · rintro ⟨hy,hs⟩ j
        change y i ≤ s at hs
        refine ⟨(hy j).1,?_⟩
        by_cases hj : j=i
        · subst j; simpa [d] using And.intro (hy i).2 hs
        · simpa [d,hj] using (hy j).2
    refine ⟨hm.inter (mcut _ _),a,d,fun x hx => (he x).mpr ⟨h₁ hx.1,hx.2⟩,?_⟩
    intro x hx y hy hy'
    obtain ⟨hy₁,hy₂⟩ := (he y).mp hy
    refine ⟨h₂ x hx.1 y hy₁ ?_,hy₂⟩
    intro z hz
    rcases hu _ hz with hz|rfl
    · exact hy' _ hz
    · exact iff_of_true hx.2 hy₂
  · let d := fun j => if j = i then max (a j) s else a j
    have he : ∀ y, y ∈ box d b ↔ y ∈ box a b ∧ y ∉ cut i s := by
      intro y
      rw [inbox,inbox]
      constructor
      · intro hy
        refine ⟨fun j => ⟨?_,(hy j).2⟩,?_⟩
        · by_cases hj : j=i
          · exact lt_of_le_of_lt (by simp [d,hj]) (hy j).1
          · simpa [d,hj] using (hy j).1
        · change ¬y i ≤ s
          exact not_le.mpr (lt_of_le_of_lt (by simp [d]) (hy i).1)
      · rintro ⟨hy,hs⟩ j
        change ¬y i ≤ s at hs
        refine ⟨?_,(hy j).2⟩
        by_cases hj : j=i
        · subst j; simpa [d] using And.intro (hy i).1 (not_le.mp hs)
        · simpa [d,hj] using (hy j).1
    refine ⟨hm.diff (mcut _ _),d,b,fun x hx => (he x).mpr ⟨h₁ hx.1,hx.2⟩,?_⟩
    intro x hx y hy hy'
    obtain ⟨hy₁,hy₂⟩ := (he y).mp hy
    refine ⟨h₂ x hx.1 y hy₁ ?_,hy₂⟩
    intro z hz
    rcases hu _ hz with hz|rfl
    · exact hy' _ hz
    · exact iff_of_false hx.2 hy₂

end SL.Grid
