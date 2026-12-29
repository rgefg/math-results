import KLucas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem residue (t : ℕ) (hp : 0 < p) :
    (Nat.choose t (p-1) : ZMod p) = if t%p = p-1 then 1 else 0 := by
  have h : p-1 < p := by omega
  have h₁ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=t) (k:=p-1)
  rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.choose_zero_right,mul_one] at h₁
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h₁]
  split_ifs with he
  · rw [he,Nat.choose_self,Nat.cast_one]
  · rw [Nat.choose_eq_zero_of_lt (by have := Nat.mod_lt t hp; omega),Nat.cast_zero]

variable {I : Type} [DecidableEq I] [Fintype I]
def sets (I : Type) [Fintype I] (k : ℕ) := (univ : Finset I).powersetCard k

def inc (p : ℕ) (s : Finset I) (u : ↥(sets I (p-1))) : ZMod p :=
  if u.val ⊆ s then 1 else 0

theorem gram (hp : 0 < p) (s t : Finset I) :
    ∑ u, inc p s u * inc p t u = if (s ∩ t).card % p = p-1 then 1 else 0 := by
  rw [← residue _ hp,← card_powersetCard]
  have ee : ((sets I (p-1)).filter (fun u => u ⊆ s ∩ t)) =
      (s ∩ t).powersetCard (p-1) := by
    ext u; simp [sets,mem_powersetCard, and_comm]
  rw [←ee,←sum_boole,←Finset.sum_attach (sets I (p-1))]
  change _ = ∑ u : ↥(sets I (p-1)), if u.val ⊆ s ∩ t then (1 : ZMod p) else 0
  apply sum_congr rfl
  intro u _
  simp [inc,Finset.subset_inter_iff,ite_and]
  split_ifs <;> rfl

theorem fw (hp : 0 < p) (A : Finset (Finset I))
    (hA : ∀ s ∈ A, s.card = 2*p-1)
    (he : ∀ s ∈ A, ∀ t ∈ A, (s ∩ t).card ≠ p-1) :
    A.card ≤ Nat.choose (Fintype.card I) (p-1) := by
  have hg (s t : ↥A) : (∑ u, inc p s.val u * inc p t.val u) = if s=t then 1 else 0 := by
    rw [gram hp]
    by_cases h : s=t
    · subst t
      rw [if_pos rfl,inter_self,hA s s.property]
      rw [show 2*p-1 = (p-1)+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show p-1<p by omega),if_pos rfl]
    · rw [if_neg h,if_neg]
      have hi : (s.val ∩ t.val).card < 2*p-1 := by
        by_contra! hx
        have e₁ := eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ s.val from inter_subset_left)
          (by rwa [hA s s.property])
        have e₂ := eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ t.val from inter_subset_right)
          (by rwa [hA t t.property])
        exact h (Subtype.ext (e₁.symm.trans e₂))
      have hn := he _ s.property _ t.property
      by_cases hk : (s.val ∩ t.val).card < p
      · rwa [Nat.mod_eq_of_lt hk]
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ _),Nat.mod_eq_of_lt (by omega)]
        omega
  have lin : LinearIndependent (ZMod p) (fun s : ↥A => inc p s.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have z : (∑ u, (∑ s : ↥A, c s • inc p s.val) u * inc p t.val u) = 0 := by rw [hc]; simp
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc] at z
    rw [sum_comm] at z
    simp_rw [←mul_sum,hg] at z
    simpa using z
  simpa [Module.finrank_pi,sets] using lin.fintype_card_le_finrank

