import ATile
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Group.Prod
namespace AIndependent.Fug
variable (p n : ℕ) [Fact p.Prime]
noncomputable abbrev padicReduction := (PadicInt.toZModPow (p:=p) n).toAddMonoidHom

lemma reduction_onto : Function.Surjective (padicReduction p n) := by
  intro a
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  refine ⟨(a.val : ℤ_[p]),?_⟩
  change PadicInt.toZModPow n (a.val : ℤ_[p]) = a
  rw [map_natCast, ZMod.natCast_zmod_val]

noncomputable abbrev padicPair := (padicReduction p n).prodMap (padicReduction p n)
theorem compact_whole_cell_exact_tile (A : Set (ZMod (p^n) × ZMod (p^n))) :
  Tile ((padicPair p n) ⁻¹' A) ↔ Tile A :=
   lift_exact (padicPair p n) (by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := reduction_onto p n a
    obtain ⟨y,hy⟩ := reduction_onto p n b
    exact ⟨(x,y),Prod.ext hx hy⟩) A
#print axioms compact_whole_cell_exact_tile
#check compact_whole_cell_exact_tile
end AIndependent.Fug
