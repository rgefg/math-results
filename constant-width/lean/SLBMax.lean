import SLBase
noncomputable section
open Metric Real
open scoped RealInnerProductSpace
namespace SL
variable {n : ℕ} {K : Set (E n)}
def diamTwo (K : Set (E n)) := ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2
def fullTwo (K : Set (E n)) := ∀ x, (∀ y ∈ K, ‖x-y‖ ≤ 2) → x ∈ K

lemma maximal_two (hk : diamTwo K) : ∃ L, K ⊆ L ∧ diamTwo L ∧ fullTwo L := by
  have hc : ∀ c ⊆ {L : Set (E n) | diamTwo L}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {L : Set (E n) | diamTwo L}, ∀ s ∈ c, s ⊆ ub := by
    intro c h hc _
    refine ⟨⋃₀ c,?_,fun _ ht => Set.subset_sUnion_of_mem ht⟩
    intro x hx y hy
    obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t,ht,hy⟩ := Set.mem_sUnion.mp hy
    obtain ⟨u,hu,hsu,htu⟩ := hc.directedOn s hs t ht
    exact h hu x (hsu hx) y (htu hy)
  obtain ⟨L,hKL,hL⟩ := zorn_subset_nonempty _ hc K hk
  refine ⟨L,hKL,hL.1,?_⟩
  intro z hz
  have hi : diamTwo (insert z L) := by
    intro x hx y hy
    rcases Set.mem_insert_iff.mp hx with rfl | hxL <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyL
    · simp
    · exact hz _ hyL
    · rw [norm_sub_rev]; exact hz _ hxL
    · exact hL.1 x hxL y hyL
  exact hL.2 hi (Set.subset_insert _ _) (Set.mem_insert _ _)

lemma full_compact (hne : K.Nonempty) (hd : diamTwo K) (hf : fullTwo K) :
    IsCompact K := by
  have he : K = ⋂ y ∈ K, closedBall y 2 := by
    ext x
    simp only [Set.mem_iInter,mem_closedBall,dist_eq_norm]
    exact ⟨hd x,hf x⟩
  have hc : IsClosed K := by
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_closedBall
  obtain ⟨y,hy⟩ := hne
  apply (isCompact_closedBall y 2).of_isClosed_subset hc
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  exact hd x hx y hy

lemma full_convex (hd : diamTwo K) (hf : fullTwo K) : Convex ℝ K := by
  intro x hx y hy a b ha hb he
  apply hf
  intro z hz
  rw [show a • x+b • y-z=a • (x-z)+b • (y-z) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,he,one_smul]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith only [he,mul_le_mul_of_nonneg_left (hd x hx z hz) ha,
    mul_le_mul_of_nonneg_left (hd y hy z hz) hb]

#print axioms maximal_two
end SL
