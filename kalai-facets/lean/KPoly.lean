import KWall
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable (I : Type) [Fintype I]
abbrev Row (I : Type) := (Bool × Bool) × I × I × I

def lin : Row I → E I →ₗ[ℝ] ℝ
  | ((false,false),i,_,_) => EuclideanSpace.projₗ (i,i)
  | ((false,true),i,_,_) => -EuclideanSpace.projₗ (i,i)
  | ((true,false),i,j,k) => EuclideanSpace.projₗ (i,j) -
    EuclideanSpace.projₗ (i,k) - EuclideanSpace.projₗ (j,k)
  | ((true,true),i,j,k) => EuclideanSpace.projₗ (i,j) +
    EuclideanSpace.projₗ (i,k) + EuclideanSpace.projₗ (j,k)

def rhs : Row I → ℝ
  | ((true,true),_,_,_) => 2
  | _ => 0

theorem model : met I = system (lin I) (rhs I) := by
  ext x
  constructor
  · intro hx r
    rcases r with ⟨⟨a,b⟩,i,j,k⟩
    cases a <;> cases b
    · exact le_of_eq (hx.1 i)
    · change -x (i,i) ≤ 0
      rw [hx.1,neg_zero]
    · exact hx.2.1 i j k
    · exact hx.2.2 i j k
  · intro hx
    refine ⟨fun i => ?_,fun i j k => hx ((true,false),i,j,k),fun i j k => hx ((true,true),i,j,k)⟩
    have h : -x (i,i) ≤ 0 := hx ((false,true),i,i,i)
    exact le_antisymm (hx ((false,false),i,i,i)) (neg_nonpos.mp h)

theorem bound_faces :
    (facets (met I)).Finite ∧ (facets (met I)).ncard ≤ 4*(Fintype.card I)^3 := by
  rw [model]
  have eq : Fintype.card (Row I) = 4*(Fintype.card I)^3 := by
    simp only [Row,Fintype.card_prod,Fintype.card_bool];ring
  rw [←eq]
  exact facets_small _ _

def Polytope {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : Set V) :=
  P.Nonempty ∧ Bornology.IsBounded P ∧ Convex ℝ P ∧
  ∃ (J : Type) (_ : Fintype J) (g : J → V →ₗ[ℝ] ℝ) (b : J → ℝ), P = system g b

theorem isPoly : Polytope (met I) := by
  exact ⟨⟨_,cut_mem ∅⟩,bounded,by rw [model];exact sys_convex _ _,
    Row I,inferInstance,lin I,rhs I,model I⟩

