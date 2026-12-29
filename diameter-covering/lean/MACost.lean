import MACapMass
noncomputable section
open Real Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace Classical
namespace MM.C
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem keep_nn (P : Patch) (δ ε : ℝ) (x y : E n) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ keep P δ ε x y p := by
  unfold keep
  split_ifs <;> first | exact hp | exact le_rfl

theorem mass_cost {x : ι → E n} {p : ι → ℝ} {δ : ℝ} (P : Patch) (ε : ℝ)
    (hp : Law p) (hx : ∀ i, ‖x i‖ = 1) (hc : Caps x p δ)
    {y : E n} (hy : ‖y‖ = 1) :
    P.ρ^n * (∑ i, keep P δ ε (x i) y (p i)) ≤ P.K * exp (n*(base+δ)) := by
  choose v hv he using fun i => direction (x i-P.b • y) (x i) (hx i)
  apply le_of_mul_le_mul_left _ (vol_pos n)
  calc
    _ = (P.ρ^n*vol n) * ∑ i, keep P δ ε (x i) y (p i) := by ring
    _ ≤ P.K * (∑ i, volume.real (slice (v i) P.d) * keep P δ ε (x i) y (p i)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc P.K]
      exact mul_le_mul_of_nonneg_right (P.cost _ (hv i)) (keep_nn _ _ _ _ _ (hp.nonneg i))
    _ ≤ P.K * (vol n * exp (n*(base+δ))) := mul_le_mul_of_nonneg_left (mass P ε hp hx hc hy he) P.hk
    _ = _ := by ring

theorem exp_cost {P : Patch} {δ ε t : ℝ} (hg : good P δ ε t) :
    exp (-(n:ℝ)*rate t) ≤ P.ρ^n * exp (n*(ε/2-(base+δ))) := by
  conv_rhs => lhs; rw [← Real.exp_log P.hr,← Real.exp_nat_mul]
  rw [← exp_add,exp_le_exp]
  have := mul_le_mul_of_nonneg_left hg.2.le (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem patch_cost {x : ι → E n} {p : ι → ℝ} {δ : ℝ} (P : Patch) (ε : ℝ)
    (hp : Law p) (hx : ∀ i, ‖x i‖ = 1) (hc : Caps x p δ)
    {y : E n} (hy : ‖y‖ = 1) :
    (∑ i, keep P δ ε (x i) y (p i) * exp (-(n:ℝ)*rate ⟪x i,y⟫)) ≤ P.K * exp (n*(ε/2)) := by
  let D := exp (n*(ε/2-(base+δ)))
  calc
    _ ≤ ∑ i, (P.ρ^n * keep P δ ε (x i) y (p i))*D := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm (P.ρ^n),mul_assoc]
      by_cases hg : good P δ ε ⟪x i,y⟫
      · exact mul_le_mul_of_nonneg_left (exp_cost hg) (keep_nn _ _ _ _ _ (hp.nonneg _))
      · simp only [keep,if_neg hg,zero_mul,le_refl]
    _ = (P.ρ^n * ∑ i, keep P δ ε (x i) y (p i))*D := by rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ P.K * exp (n*(base+δ)) * D :=
      mul_le_mul_of_nonneg_right (mass_cost P ε hp hx hc hy) (Real.exp_pos _).le
    _ = _ := by unfold D; rw [mul_assoc,← Real.exp_add]; congr 2; ring
end MM.C
