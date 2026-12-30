import KPoly
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

abbrev Space := EuclideanSpace ℝ (Fin 244 × Fin 244)
def P : Set Space := met (Fin 244)

theorem quantitative :
    Polytope P ∧ (facets P).Finite ∧ (facets P).ncard ≤ 58107136 ∧
    ∀ (C : Type) [Fintype C] (U : C → Set Space), P ⊆ ⋃ c, U c →
      (∀ c, EMetric.diam (U c) < EMetric.diam P) → 188600036561152 < Fintype.card C := by
  refine ⟨isPoly _, (bound_faces (Fin 244)).1,
    (bound_faces (Fin 244)).2.trans (by simp),?_⟩
  intro C inst U hu hd
  apply big U hu
  intro c
  have h₁ : Bornology.IsBounded (U c) :=
    Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_lt (hd c))
  exact ⟨h₁,(ENNReal.toReal_lt_toReal h₁.ediam_ne_top bounded.ediam_ne_top).mpr (hd c)⟩

theorem kalai_4_3_false :
    ∃ Q : Set Space, Polytope Q ∧ (facets Q).Finite ∧
      ¬ ∃ U : Fin ((facets Q).ncard) → Set Space,
        Q ⊆ ⋃ i, U i ∧ ∀ i, EMetric.diam (U i) < EMetric.diam Q := by
  obtain ⟨hp,hf,hk,hm⟩ := quantitative
  refine ⟨P,hp,hf,?_⟩
  rintro ⟨U,hu,hd⟩
  have h := hm _ U hu hd
  rw [Fintype.card_fin] at h
  omega

#print axioms symm
#print axioms fw
#print axioms peel
#print axioms cut_eq
#print axioms obstruction
#print axioms facets_small
#print axioms quantitative
#print axioms kalai_4_3_false
#check @kalai_4_3_false
#check @quantitative

