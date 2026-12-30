import KFaces
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {J : Type}
variable (g : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
theorem along {t : ℝ} (ht : 0 < t) (x y : V) :
    x ∈ openSegment ℝ y ((1+t) • x - t • y) := by
  have hn : 1+t ≠ 0 := by positivity
  refine ⟨(1+t)⁻¹*t,(1+t)⁻¹,by positivity,by positivity,?_,?_⟩
  · rw [←mul_one (1+t)⁻¹] -- factor
    convert inv_mul_cancel₀ hn using 1
    ring
  · rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ hn,one_smul]
    exact add_sub_cancel _ _

variable [Fintype J]

theorem facet_eq {F : Set V} (hf : F ∈ facets (system g b)) :
    ∃ i, wall g b i = F := by
  obtain ⟨hN,hC,hE,hS,hM⟩ := hf
  obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset hS
  by_contra! hh
  have hi (i : J) (hi : g i y < b i) : ∃ x ∈ F, g i x < b i := by
    by_contra! h
    apply hh i
    symm
    apply hM _ (wall_convex g b i) (wall_extreme g b i)
    · exact (Set.ssubset_iff_of_subset (wall_extreme g b i).1).2 ⟨y,hy,fun h => hi.ne h.2⟩
    · exact fun x hx => ⟨hE.1 hx,le_antisymm (hE.1 hx i) (h x hx)⟩
  obtain ⟨x,hx,hs⟩ := find_point g b hN hC hE.1 y hi univ
  obtain ⟨t,ht,hz⟩ := eps g b (hE.1 hx) hy (fun i => hs i (mem_univ _)) univ
  have hP : (1+t) • x - t • y ∈ system g b := by
    intro i
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    nlinarith [hz i (mem_univ i),mul_le_mul_of_nonneg_left (hE.1 hx i) ht.le]
  exact hy' (hE.2 hy hP hx (along ht x y)).1

theorem facets_small :
    (facets (system g b)).Finite ∧ (facets (system g b)).ncard ≤ Fintype.card J := by
  have hs : facets (system g b) ⊆ Set.range (wall g b) := fun _ h => facet_eq g b h
  have hf := (Set.finite_range _).subset hs
  refine ⟨hf,?_⟩
  letI := hf.fintype
  choose f h using (fun u : ↥(facets (system g b)) => facet_eq g b u.property)
  have inj : Function.Injective f := by
    intro u v he
    exact Subtype.ext ((h u).symm.trans ((congrArg (wall g b) he).trans (h v)))
  rw [←Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f inj

