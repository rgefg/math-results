import MACost
noncomputable section
open Real Filter
open scoped RealInnerProductSpace
namespace MM
open C

theorem caps_to_pairs (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι]
        (x : ι → E n) (p : ι → ℝ), Law p → (∀ i, ‖x i‖ = 1) → Caps x p δ →
        ∀ y : E n, ‖y‖ = 1 →
        (∑ i, p i * Real.exp (-(n:ℝ) * rate ⟪x i,y⟫)) ≤ Real.exp (n * ε) := by
  classical
  obtain ⟨δ,hδ,S,hS⟩ := patch_cover he
  obtain ⟨N,hN⟩ := exists_nat_gt ((∑ P ∈ S, P.K)/(ε/2))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro ι _ x p hp hx hc y hy
  have hb : (∑ P ∈ S, P.K) ≤ exp (n*(ε/2)) := by
    have h1 := (div_lt_iff₀ (by positivity : (0:ℝ) < ε/2)).1
      (hN.trans_le (Nat.cast_le.2 hn))
    linarith [Real.add_one_le_exp ((n:ℝ)*(ε/2))]
  calc
    _ ≤ ∑ i, ∑ P ∈ S, keep P δ ε (x i) y (p i) * exp (-(n:ℝ)*rate ⟪x i,y⟫) := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := abs_real_inner_le_norm (x i) y
      rw [hx i,hy,mul_one] at h1
      obtain ⟨P,hP,h⟩ := hS _ (abs_le.1 h1)
      refine le_trans ?_ (Finset.single_le_sum (f:=fun Q : Patch =>
        keep Q δ ε (x i) y (p i) * exp (-(n:ℝ)*rate ⟪x i,y⟫))
        (fun Q _ => mul_nonneg (keep_nn Q _ _ _ _ (hp.nonneg i)) (exp_pos _).le) hP)
      dsimp only; rw [keep,if_pos h]
    _ ≤ ∑ P ∈ S, P.K * exp (n*(ε/2)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun P _ => patch_cost P ε hp hx hc hy
    _ ≤ exp (n*(ε/2))*exp (n*(ε/2)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms caps_to_pairs
end MM
