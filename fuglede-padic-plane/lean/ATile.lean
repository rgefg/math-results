import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Image
namespace AIndependent.Fug
variable {G K : Type} [AddCommGroup G] [AddCommGroup K]

def Tile (A : Set G) : Prop := ∃ T : Set G, ∀ g : G, ∃! t : G, t ∈ T ∧ g-t ∈ A

theorem lift_exact (π : G →+ K) (onto : Function.Surjective π) (A : Set K) :
  Tile (π ⁻¹' A) ↔ Tile A := by
  classical
  constructor
  · rintro ⟨T,h⟩
    refine ⟨π '' T,?_⟩
    intro k
    obtain ⟨g,rfl⟩ := onto k
    obtain ⟨t,⟨ht,hit⟩,hu⟩ := h g
    refine ⟨π t,⟨⟨t,ht,rfl⟩,?_⟩,?_⟩
    · change π (g-t) ∈ A at hit
      rwa [map_sub] at hit
    · rintro _ ⟨⟨t',ht',rfl⟩,h'⟩
      have eq : t' = t := hu t' ⟨ht',by simpa [map_sub] using h'⟩
      exact congrArg _ eq
  · rintro ⟨T,h⟩
    choose σ inv using onto
    refine ⟨σ '' T,?_⟩
    intro g
    obtain ⟨t,⟨ht,hit⟩,hu⟩ := h (π g)
    refine ⟨σ t,⟨⟨t,ht,rfl⟩,?_⟩,?_⟩
    · change π (g-σ t) ∈ A
      simpa [map_sub,inv] using hit
    · rintro _ ⟨⟨t',ht',rfl⟩,h'⟩
      apply congrArg σ
      apply hu t'
      exact ⟨ht',by simpa [map_sub,inv] using h'⟩

/-- Unique covering by translates is equivalent to the authentic addition-map definition, with no finiteness assumption. -/
theorem witness_iff (A T : Set G) :
    (∀ x : G, ∃! t : G, t∈T ∧ x-t∈A) ↔
    Function.Bijective (fun p : A × T => (p.1 : G) + (p.2 : G)) := by
  constructor
  · intro H
    constructor
    · rintro ⟨⟨a,ha⟩,⟨t,ht⟩⟩ ⟨⟨a',ha'⟩,⟨t',ht'⟩⟩ eq
      change a+t=a'+t' at eq
      obtain ⟨v,_,uniq⟩ := H (a+t)
      have h1 := uniq t ⟨ht,by simpa using ha⟩
      have h2 := uniq t' ⟨ht',by rw [eq];simpa using ha'⟩
      have tt : t=t' := h1.trans h2.symm
      have aa : a=a' := add_right_cancel (eq.trans (congrArg (a'+·) tt.symm))
      cases tt
      cases aa
      rfl
    · intro x
      obtain ⟨t,⟨ht,hx⟩,_⟩ := H x
      exact ⟨(⟨x-t,hx⟩,⟨t,ht⟩), sub_add_cancel _ _⟩
  · rintro ⟨inj,onto⟩ x
    obtain ⟨⟨⟨a,ha⟩,⟨t,ht⟩⟩,eq⟩ := onto x
    change a+t=x at eq
    subst x
    refine ⟨t,⟨ht,by simpa using ha⟩,?_⟩
    rintro t' ⟨ht',h'⟩
    have eq' : ((⟨a+t-t',h'⟩ : A),(⟨t',ht'⟩ : T)) =
               ((⟨a,ha⟩ : A),(⟨t,ht⟩ : T)) := inj (sub_add_cancel _ _)
    exact congrArg (fun p : A × T => (p.2 : G)) eq'
#print axioms lift_exact
#print axioms witness_iff
end AIndependent.Fug
