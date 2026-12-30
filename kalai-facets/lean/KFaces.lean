import KCover
import KExtreme
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module ℝ V] {J : Type}
variable (g : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
def system : Set V := {x | ∀ i, g i x ≤ b i}

def wall (i : J) := {x ∈ system g b | g i x = b i}

def facets (P : Set V) := {F : Set V |
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F ∧ F ⊂ P ∧
  ∀ H : Set V, Convex ℝ H → IsExtreme ℝ P H → H ⊂ P → F ⊆ H → F=H}

theorem sys_convex : Convex ℝ (system g b) := by
  intro x hx y hy a c ha hc hac i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hx i) ha,mul_le_mul_of_nonneg_left (hy i) hc,
    congrArg (fun z : ℝ => z*b i) hac]

theorem wall_convex (i : J) : Convex ℝ (wall g b i) := by
  intro x hx y hy a c ha hc hac
  refine ⟨sys_convex g b hx.1 hy.1 ha hc hac,?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hx.2,hy.2,←add_mul,hac,one_mul]

theorem wall_extreme (i : J) : IsExtreme ℝ (system g b) (wall g b i) := by
  refine ⟨fun x h => h.1,?_⟩
  rintro x hx y hy z hz ⟨a,c,ha,hc,hac,rfl⟩
  have hh := hz.2
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  have he : a*b i + c*b i = b i := by rw [←add_mul,hac,one_mul]
  refine ⟨⟨hx,le_antisymm (hx i) ?_⟩,⟨hy,le_antisymm (hy i) ?_⟩⟩
  · by_contra! h
    linarith [mul_lt_mul_of_pos_left h ha,mul_le_mul_of_nonneg_left (hy i) hc.le]
  · by_contra! h
    linarith [mul_lt_mul_of_pos_left h hc,mul_le_mul_of_nonneg_left (hx i) ha.le]

theorem find_point {F : Set V} (hN : F.Nonempty) (hC : Convex ℝ F) (hF : F ⊆ system g b)
    (y : V) (h : ∀ i, g i y < b i → ∃ x ∈ F, g i x < b i) (s : Finset J) :
    ∃ x ∈ F, ∀ i ∈ s, g i y < b i → g i x < b i := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := hN; exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hs⟩ := ih
    by_cases ht : g i y < b i
    · obtain ⟨u,hu,hi'⟩ := h i ht
      refine ⟨_,hC hx hu (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num),?_⟩
      intro j hj hy
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases mem_insert.mp hj with rfl|h'
      · linarith [hF hx j]
      · linarith [hs j h' hy,hF hu j]
    · refine ⟨x,hx,?_⟩
      intro j hj hy
      rcases mem_insert.mp hj with rfl|h'
      · exact (ht hy).elim
      · exact hs j h' hy

theorem eps {x y : V} (hx : x ∈ system g b) (hy : y ∈ system g b)
    (h : ∀ i, g i y < b i → g i x < b i) (s : Finset J) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t * (b i - g i y) ≤ b i - g i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,hs⟩ := ih
    rcases lt_or_eq_of_le (hy i) with ha|ha
    · have hd := sub_pos.mpr ha
      have he := div_pos (sub_pos.mpr (h i ha)) hd
      refine ⟨_,lt_min ht he,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · exact (le_div_iff₀ hd).mp (min_le_right _ _)
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (hy j))) (hs j h')
    · refine ⟨t,ht,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · rw [ha,sub_self,mul_zero];exact sub_nonneg.mpr (hx j)
      · exact hs j h'

