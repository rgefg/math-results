import PBRate

noncomputable section
open Complex Metric
open scoped RealInnerProductSpace

namespace MM.MC.Poisson

lemma point_allowance {n N ε : ℝ} (hn : 1 ≤ n) (hn₁ : n ≤ N) (hn₂ : N ≤ n+2)
    (hpoly : 300*Real.exp 2*n ≤ Real.exp (n*ε)) (A t : ℝ) :
    100*N*Real.exp (N*(A-rate t)) ≤
      Real.exp (N*A+n*ε)*Real.exp (-n*rate t) := by
  have h₀ : 0 < N := by linarith
  calc
    _ ≤ 300*n*Real.exp (2+(N*A-n*rate t)) := by
      apply mul_le_mul _ _ (Real.exp_pos _).le (by linarith)
      · linarith
      · apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (show 0 ≤ rate t+1 by linarith [(rate_bounds t).1])]
    _ = 300*Real.exp 2*n*Real.exp (N*A-n*rate t) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (n*ε)*Real.exp (N*A-n*rate t) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

variable {ι : Type} [Fintype ι] {n m : ℕ}
variable {p : ℝ → ℕ → ℂ} {x : ι → E n} {q : ι → ℝ} {ε : ℝ}

def Pairs (x : ι → E n) (q : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ j, (∑ i, q i * Real.exp (-(n:ℝ) * rate ⟪x i,x j⟫)) ≤ Real.exp (n * ε)

lemma pairs_avg (hq : Law q) (hp : Pairs x q ε) :
    (∑ i, ∑ j, q i*q j*Real.exp (-(n:ℝ)*rate ⟪x i,x j⟫)) ≤ Real.exp (n*ε) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, q j * (∑ i, q i * Real.exp (-(n:ℝ)*rate ⟪x i,x j⟫)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, q j * Real.exp (n*ε) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hq.nonneg j)
    _ = _ := by rw [← Finset.sum_mul,hq.total,one_mul]

lemma aggregate (hq : Law q) (hp : Pairs x q ε) (he : 0 ≤ ε)
    (hn : 1 ≤ n) (hn₁ : n ≤ 2*m) (hn₂ : 2*m ≤ n+2)
    (hpoly : 300*Real.exp 2*n ≤ Real.exp (n*ε))
    {A : ℝ} {z : ℂ} (hk : ∀ i j,
      ‖PB.psi (2*m) (p ⟪x i,x j⟫) z‖ ≤
        100*(2*m:ℝ)*Real.exp ((2*m:ℝ)*(A-rate ⟪x i,x j⟫))) :
    ‖avgF m p x q z‖ ≤ Real.exp ((2*m:ℝ)*(A+2*ε)) := by
  let K := Real.exp ((2*m:ℝ)*A+n*ε)
  have hm₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm₁ : (n:ℝ) ≤ 2*m := by exact_mod_cast hn₁
  have hm₂ : (2*m:ℝ) ≤ n+2 := by exact_mod_cast hn₂
  have hk' (i j : ι) := (hk i j).trans (point_allowance hm₀ hm₁ hm₂ hpoly A _)
  unfold avgF
  calc
    _ ≤ K * (∑ i, ∑ j, q i*q j*Real.exp (-(n:ℝ)*rate ⟪x i,x j⟫)) := by
      simp only [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_of_nonneg (hq.nonneg _),Complex.norm_of_nonneg (hq.nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hk' i j) (mul_nonneg (hq.nonneg i) (hq.nonneg j))).trans_eq ?_
      unfold K
      ring
    _ ≤ K * Real.exp (n*ε) := mul_le_mul_of_nonneg_left (pairs_avg hq hp) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold K
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hm₁ he]

end MM.MC.Poisson
