import BCPart
import BCInit
import BAColorC
import BBFinalC

open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
noncomputable section
namespace BU
set_option maxHeartbeats 900000
lemma unit_color (n : ℕ) (hn : 10^50 ≤ n) : UnitColor n := by
  classical
  intro ι inst x e hc hx hp he hs
  rcases isEmpty_or_nonempty ι with hempty | h
  · exact ⟨0,isEmptyElim,by simp only [Nat.cast_zero]; unfold bC; positivity,fun i => isEmptyElim i⟩
  obtain ⟨P⟩ := make_prop (lt_of_lt_of_le (by norm_num) hn) x hx hp
  obtain ⟨t,S,ht,hG⟩ := Proposal.layers hn hx he P
  let A := fun i => Wins x e (S (t i)) i
  obtain ⟨k,c,hk,hc'⟩ := prob_color hn hc A (fun i => wins_meas _ _ _ _)
    (fun i => hG (t i) i (ht i))
  let E := Fintype.equivFin (Label × Fin k)
  refine ⟨_,fun i => E (t i,c i), ?_, ?_⟩
  · have hK : (Fintype.card Label : ℝ) = 1000000003000000002 := by
      rw [show Fintype.card Label = _ from Fintype.card_prod (Fin JCount) (Option (Fin JCount)),
        Fintype.card_fin,Fintype.card_option,Fintype.card_fin]
      norm_num [JCount]
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hK]
    have hb : (0:ℝ) ≤ (n:ℝ)^4 * bC^n := by unfold bC; positivity
    linarith only [hk,hb]
  · intro i j hij eq
    have ht' : t i = t j := congrArg Prod.fst (E.injective eq)
    have hc'' : c i = c j := congrArg Prod.snd (E.injective eq)
    refine hc' i j ?_ hc''
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hji : j ∈ S (t i) := by rw [ht']; exact ht j
    have hij' : i ∈ S (t j) := by rw [←ht']; exact ht i
    exact lt_asymm (hz j hji hij) (hz' i hij' (hs i j hij))

theorem borsuk_upper :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded S → 0 < diam S →
      ∃ (k : ℕ) (c : EuclideanSpace ℝ (Fin n) → Fin k), (k:ℝ) ≤ (1.16039:ℝ)^n ∧
        ∀ j, diam {x ∈ S | c x = j} < diam S :=
  borsuk unit_color
#print borsuk_upper
#print axioms borsuk_upper
end BU
