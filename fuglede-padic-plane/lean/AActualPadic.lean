import APadic
import ASub
namespace AIndependent.Fug
variable {V G : Type} [AddCommGroup V] [AddCommGroup G]

theorem embed_tile (f : V →+ G) (inj : Function.Injective f) (A : Set V) :
    Tile (f '' A) ↔ Tile A := by
  classical
  let S : Set f.range := f.rangeRestrict '' A
  have e1 : (Subtype.val '' S : Set G) = f '' A := by
    ext x
    constructor
    · rintro ⟨s,⟨a,ha,ear⟩,rfl⟩
      exact ⟨a,ha,congrArg Subtype.val ear⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨f.rangeRestrict a,⟨a,ha,rfl⟩,rfl⟩
  have e2 : (f.rangeRestrict ⁻¹' S) = A := by
    ext x
    constructor
    · rintro ⟨a,ha,eq⟩
      rwa [← inj (congrArg Subtype.val eq)]
    · intro hx;exact ⟨x,hx,rfl⟩
  rw [← e1,subgroup_tile f.range S,← lift_exact f.rangeRestrict f.rangeRestrict_surjective S,e2]

variable (p n : ℕ) [Fact p.Prime]
def embedZ : ℤ_[p] →+ ℚ_[p] where
  toFun z := (z : ℚ_[p])
  map_zero' := rfl
  map_add' _ _ := rfl

def embedPair := (embedZ p).prodMap (embedZ p)
theorem embedPair_inj : Function.Injective (embedPair p) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The actual finite-digit pullback, as a subset of the entire p-adic plane by its canonical inclusion, tiles exactly iff the finite digit set tiles. -/
theorem padic_plane_exact_tiling (A : Set (ZMod (p^n) × ZMod (p^n))) :
    Tile ((embedPair p) '' ((padicPair p n) ⁻¹' A)) ↔ Tile A :=
    (embed_tile (embedPair p) (embedPair_inj p) _).trans (compact_whole_cell_exact_tile p n A)
#print axioms padic_plane_exact_tiling
#check padic_plane_exact_tiling
end AIndependent.Fug
