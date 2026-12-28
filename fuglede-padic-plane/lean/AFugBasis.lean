import AFiniteBasis
import UniversalSquareFinal
namespace AIndependent.Fug
open UniversalFuglede Finset
open scoped BigOperators
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
private noncomputable def eval' (x j :SquareG p L) : ℂ :=
  (complexCharacter (p^4*L)).eval (squarePhase p L x j)
private theorem mul_neg_eq (x j k : SquareG p L) :
   eval' p L x j * eval' p L x (-k) = eval' p L x (j-k) := by
  unfold eval'; rw [←PrimChar.map_add]
  congr 1; unfold squarePhase; change _=x.1*(j.1-k.1)+x.2*(j.2-k.2); simp only [Prod.fst_neg,Prod.snd_neg];ring
theorem squareSpectrum_basis (A B : Finset (SquareG p L)) (ha : A.Nonempty)
    (hs : SquareSpectrum p L (complexCharacter (p^4*L)) A B) :
    ∃ b : Basis (↑B) ℂ (↑A → ℂ),
      ∀ (j : ↑B) (x : ↑A), b j x = (complexCharacter (p^4*L)).eval (squarePhase p L x.val j.val) := by
  classical
  have hb : B.Nonempty := card_pos.mp (hs.1 ▸ card_pos.mpr ha)
  letI : Nonempty (↑B) := ⟨⟨_,hb.choose_spec⟩⟩
  let b : ↑B → ↑A → ℂ := fun j x => eval' p L x.val j.val
  let t : ↑B → ↑A → ℂ := fun k x => eval' p L x.val (-k.val)
  have gram (j k : ↑B) : (∑ x : ↑A, b j x * t k x) = if j=k then (A.card:ℂ) else 0 := by
    simp only [b,t,mul_neg_eq]
    by_cases e : j=k
    · subst k
      simp [eval', squarePhase,PrimChar.map_zero]
    · have hh := hs.2 j.val j.prop k.val k.prop (fun h => e (Subtype.ext h))
      rw [if_neg e]
      exact (Finset.sum_coe_sort A (fun x => eval' p L x (j.val-k.val))).trans hh
  obtain ⟨bb,hbb⟩ := complete_basis b t (A.card:ℂ) (by exact_mod_cast (card_ne_zero.mpr ha))
    (by simpa using hs.1.symm) gram
  refine ⟨bb,?_⟩; intro j x; exact congrFun (congrFun hbb j) x
#print axioms squareSpectrum_basis
end AIndependent.Fug
