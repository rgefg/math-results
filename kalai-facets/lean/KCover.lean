import KCuts
open Finset
open scoped BigOperators Classical
noncomputable section
namespace KM
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]

theorem obstruction {C : Type} [Fintype C] (hp : 0 < p) (hI : Fintype.card I = 4*p)
    (U : C → Set (E I)) (hc : met I ⊆ ⋃ c, U c)
    (hs : ∀ c, Bornology.IsBounded (U c) ∧ Metric.diam (U c) < Metric.diam (met I)) :
    Nat.choose (4*p) (2*p-1) ≤ Fintype.card C * Nat.choose (4*p) (p-1) := by
  have hm (s : Finset I) : ∃ c, cut s ∈ U c := Set.mem_iUnion.mp (hc (cut_mem s))
  choose f hf using hm
  let A := sets I (2*p-1)
  have hx (s : Finset I) (h : s ∈ A) : s.card = 2*p-1 := (mem_powersetCard.mp h).2
  have hb (c : C) : (A.filter fun s => f s=c).card ≤ Nat.choose (4*p) (p-1) := by
    rw [←hI]
    apply fw hp _ (fun s h => hx s (mem_filter.mp h).1)
    intro s hs' t ht' he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hs'
    obtain ⟨h₃,h₄⟩ := mem_filter.mp ht'
    have h₅ : cut s ∈ U c := h₂ ▸ hf s
    have h₆ : cut t ∈ U c := h₄ ▸ hf t
    exact not_lt_of_ge (le_trans (hits hp hI (hx s h₁) (hx t h₃) he)
      (Metric.dist_le_diam_of_mem (hs c).1 h₅ h₆)) (hs c).2
  calc
    _ = A.card := by simp [A,sets,hI]
    _ = ∑ c : C, (A.filter fun s => f s=c).card :=
      card_eq_sum_card_fiberwise (f:=f) (by intro s h; simp)
    _ ≤ ∑ _c : C, Nat.choose (4*p) (p-1) := sum_le_sum fun c _ => hb c
    _ = _ := by simp

set_option maxRecDepth 8000 in
theorem arithmetic :
    (188600036561152 : ℕ) * Nat.choose (4*61) (61-1) < Nat.choose (4*61) (2*61-1) := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial (by decide : 60 ≤ 244)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (by decide : 121 ≤ 244)
  rw [show 4*61=244 by decide,show 61-1=60 by decide,show 2*61-1=121 by decide]
  have he : 188600036561152 * (Nat.factorial 121 * Nat.factorial (244-121)) <
      Nat.factorial 60 * Nat.factorial (244-60) := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_right (a := Nat.factorial 121 * Nat.factorial (244-121))
  calc
    _ = Nat.choose 244 60 * (188600036561152 * (Nat.factorial 121 * Nat.factorial (244-121))) := by ring
    _ < Nat.choose 244 60 * (Nat.factorial 60 * Nat.factorial (244-60)) :=
      Nat.mul_lt_mul_of_pos_left he (Nat.choose_pos (by decide))
    _ = _ := by rw [←mul_assoc,←mul_assoc,h₁,h₂]

theorem big {C : Type} [Fintype C]
    (U : C → Set (E (Fin 244))) (hc : met (Fin 244) ⊆ ⋃ c, U c)
    (hs : ∀ c, Bornology.IsBounded (U c) ∧ Metric.diam (U c) < Metric.diam (met (Fin 244))) :
    188600036561152 < Fintype.card C := by
  letI : Fact (Nat.Prime 61) := ⟨by decide⟩
  have h := obstruction (p:=61) (by decide) (by simp) U hc hs
  apply lt_of_not_ge
  intro he
  exact (not_le_of_gt arithmetic) (h.trans (Nat.mul_le_mul_right _ he))

