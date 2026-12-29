import SpBase
open Metric Real
open scoped RealInnerProductSpace
noncomputable section
namespace SL

def cluster {n : ℕ} (d : ℝ) (K : Set (E n)) : Prop :=
  (∀ x ∈ K, ‖x‖=1) ∧ ∀ x ∈ K, ∀ y ∈ K, d ≤ ⟪x,y⟫

theorem spComplete : SpComplete := by
  intro n _ d _ hd K hne hk hdK
  have hc : ∀ c ⊆ {L : Set (E n) | cluster d L}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {L : Set (E n) | cluster d L}, ∀ s ∈ c, s ⊆ ub := by
    intro c h hc _
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ ht => Set.subset_sUnion_of_mem ht⟩
    · intro x hx
      obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
      exact (h hs).1 x hx
    · intro x hx y hy
      obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t,ht,hy⟩ := Set.mem_sUnion.mp hy
      obtain ⟨u,hu,hsu,htu⟩ := hc.directedOn s hs t ht
      exact (h hu).2 x (hsu hx) y (htu hy)
  obtain ⟨L,hKL,hL⟩ := zorn_subset_nonempty _ hc K ⟨hk,hdK⟩
  have h₀ : cluster d L := hL.1
  have hf : ∀ z : E n, ‖z‖=1 → (∀ y ∈ L, d ≤ ⟪z,y⟫) → z ∈ L := by
    intro z hn hz
    have hi : cluster d (insert z L) := by
      constructor
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hn
        · exact h₀.1 x hx
      · intro x hx y hy
        rcases Set.mem_insert_iff.mp hx with rfl | hxL <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hyL
        · rw [real_inner_self_eq_norm_sq,hn,one_pow]; exact hd.le
        · exact hz _ hyL
        · rw [real_inner_comm]; exact hz _ hxL
        · exact h₀.2 x hxL y hyL
    exact hL.2 hi (Set.subset_insert _ _) (Set.mem_insert _ _)
  have he : L = {x : E n | ‖x‖ = 1} ∩ ⋂ y ∈ L, {x : E n | d ≤ ⟪x,y⟫} := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun hx => ⟨h₀.1 x hx,h₀.2 x hx⟩,fun hx => hf x hx.1 hx.2⟩
  have hcl : IsClosed L := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
  refine ⟨L,⟨?_,hne.mono hKL,h₀.1,h₀.2,hf⟩,hKL⟩
  apply (isCompact_closedBall 0 1).of_isClosed_subset hcl
  intro x hx
  rw [mem_closedBall,dist_zero_right,h₀.1 x hx]

#print axioms spComplete
end SL
