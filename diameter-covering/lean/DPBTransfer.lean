import DPBDisk

noncomputable section
open Complex Metric MM.MC MM.MC.Poisson
open scoped RealInnerProductSpace

namespace MM.DP.Mixed
variable {κ : Type} [Fintype κ]
variable {ι : Type} [Fintype ι] {n m : ℕ}
variable {p : ℝ → ℕ → ℂ} {x : ι → E n} {q : ι → ℝ} {s : κ → ℝ} {y : κ → E n} {ε : ℝ}

def Test (x : ι → E n) (q : ι → ℝ) (y : κ → E n) (ε : ℝ) : Prop :=
  ∀ j, (∑ i, q i * Real.exp (-(n:ℝ) * rate ⟪x i,y j⟫)) ≤ Real.exp (n * ε)

lemma pairs_avg (hq : Law q) (hs : Law s) (hp : Test x q y ε) :
    (∑ i, ∑ j, q i*s j*Real.exp (-(n:ℝ)*rate ⟪x i,y j⟫)) ≤ Real.exp (n*ε) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, s j * (∑ i, q i * Real.exp (-(n:ℝ)*rate ⟪x i,y j⟫)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, s j * Real.exp (n*ε) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hs.nonneg j)
    _ = _ := by rw [← Finset.sum_mul,hs.total,one_mul]

lemma aggregate (hq : Law q) (hs : Law s) (hp : Test x q y ε) (he : 0 ≤ ε)
    (hn : 1 ≤ n) (hn₁ : n ≤ 2*m) (hn₂ : 2*m ≤ n+2)
    (hpoly : 300*Real.exp 2*n ≤ Real.exp (n*ε))
    {A : ℝ} {z : ℂ} (hk : ∀ i j,
      ‖PB.psi (2*m) (p ⟪x i,y j⟫) z‖ ≤
        100*(2*m:ℝ)*Real.exp ((2*m:ℝ)*(A-rate ⟪x i,y j⟫))) :
    ‖F m p x q y s z‖ ≤ Real.exp ((2*m:ℝ)*(A+2*ε)) := by
  let K := Real.exp ((2*m:ℝ)*A+n*ε)
  have hm₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm₁ : (n:ℝ) ≤ 2*m := by exact_mod_cast hn₁
  have hm₂ : (2*m:ℝ) ≤ n+2 := by exact_mod_cast hn₂
  have hk' (i : ι) (j : κ) := (hk i j).trans (point_allowance hm₀ hm₁ hm₂ hpoly A _)
  unfold F
  calc
    _ ≤ K * (∑ i, ∑ j, q i*s j*Real.exp (-(n:ℝ)*rate ⟪x i,y j⟫)) := by
      simp only [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_of_nonneg (hq.nonneg _),Complex.norm_of_nonneg (hs.nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hk' i j) (mul_nonneg (hq.nonneg i) (hs.nonneg j))).trans_eq ?_
      unfold K
      ring
    _ ≤ K * Real.exp (n*ε) := mul_le_mul_of_nonneg_left (pairs_avg hq hs hp) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold K
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hm₁ he]

end MM.DP.Mixed
