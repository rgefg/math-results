import Mathlib.Tactic.Abel
import ATile
import Mathlib.GroupTheory.QuotientGroup.Basic
namespace AIndependent.Fug
variable {G : Type} [AddCommGroup G] (H : AddSubgroup G)

lemma quotient_zero_iff (x:G) : QuotientAddGroup.mk' H x=0 ↔ x∈H := QuotientAddGroup.eq_zero_iff x
/-- Exact group tiling does not change when a set in a subgroup is regarded in the ambient group. -/
theorem subgroup_tile (A : Set H) : Tile (Subtype.val '' A : Set G) ↔ Tile A := by
  classical
  constructor
  · rintro ⟨T,h⟩
    refine ⟨(Subtype.val ⁻¹' T),?_⟩
    intro x
    obtain ⟨v,⟨hv,⟨a,ha,eq⟩⟩,unique⟩ := h x.val
    have hvH : v∈H := by
      have h' : x.val-a.val=v := by rw [eq]; abel
      rw [← h']; exact H.sub_mem x.property a.property
    let w : H := ⟨v,hvH⟩
    refine ⟨w,⟨hv,?_⟩,?_⟩
    · have h' : a=x-w := Subtype.ext eq
      rwa [← h']
    · rintro t ⟨ht,hA⟩
      apply Subtype.ext
      exact unique t.val ⟨ht,⟨x-t,hA,rfl⟩⟩
  · rintro ⟨T,h⟩
    let π := QuotientAddGroup.mk' H
    choose σ rep using QuotientAddGroup.mk'_surjective H
    let U : Set G := {t | ∃ (q : G ⧸ H) (v:H), v∈T ∧ t = σ q+v.val}
    have zeroH (v:H) : π v.val=0 := (quotient_zero_iff H _).2 v.property
    have getq (q : G ⧸ H) (v:H) : π (σ q+v.val)=q := by
      rw [map_add,zeroH,add_zero]; exact rep q
    refine ⟨U,?_⟩
    intro g
    have hh : g-σ (π g)∈H := (quotient_zero_iff H _).1 (by
       change π (g-σ (π g))=0
       rw [map_sub]; exact sub_eq_zero.mpr (rep (π g)).symm)
    let w : H := ⟨g-σ (π g),hh⟩
    obtain ⟨v,⟨hv,ha⟩,uniq⟩ := h w
    refine ⟨σ (π g)+v.val,⟨⟨π g,v,hv,rfl⟩,⟨w-v,ha,?_⟩⟩,?_⟩
    · change (g-σ (π g))-v.val = g-(σ (π g)+v.val)
      abel
    · rintro t ⟨⟨q,v',hv',eq⟩,⟨a,ha',ea⟩⟩
      subst t
      have hproj := congrArg π ea
      rw [zeroH,map_sub,getq] at hproj
      have hq : π g=q := sub_eq_zero.mp hproj.symm
      subst q
      have hEq : a=w-v' := Subtype.ext (by
        change a.val=(g-σ (π g))-v'.val
        rw [ea]; abel)
      have vEq := uniq v' ⟨hv',hEq ▸ ha'⟩
      rw [vEq]
#print axioms subgroup_tile
end AIndependent.Fug
