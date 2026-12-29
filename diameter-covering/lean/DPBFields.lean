import DPInterfaces

noncomputable section
open Complex Metric MM.MC MM.MC.Poisson
open scoped RealInnerProductSpace

namespace MM.DP.Mixed
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ}
variable {p : ℝ → ℕ → ℂ} {x : ι → E n} {q : ι → ℝ} {y : κ → E n} {s : κ → ℝ}

def F (m : ℕ) (p : ℝ → ℕ → ℂ) (x : ι → E n) (q : ι → ℝ)
    (y : κ → E n) (s : κ → ℝ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (q i : ℂ) * (s j : ℂ) * PB.psi (2*m) (p ⟪x i,y j⟫) z

def B (p : ℝ → ℕ → ℂ) (x : ι → E n) (q : ι → ℝ)
    (y : κ → E n) (s : κ → ℝ) (k : ℕ) : ℂ :=
  ∑ i, ∑ j, (q i : ℂ) * (s j : ℂ) * p ⟪x i,y j⟫ k

omit [Fintype ι] [Fintype κ] in
lemma ip (hx : ∀ i, ‖x i‖=1) (hy : ∀ j, ‖y j‖=1) (i : ι) (j : κ) : |⟪x i,y j⟫| ≤ 1 := by
  simpa only [hx,hy,one_mul] using abs_real_inner_le_norm (x i) (y j)

lemma zero (hq : Law q) (hs : Law s) (hp : ∀ t, p t 0 = 1) : F m p x q y s 0 = 1 := by
  have h₁ (t : ℝ) : PB.psi (2*m) (p t) 0 = 1 := by
    unfold PB.psi
    rw [tsum_eq_single 0]
    · simp [PB.heat,hp]
    · intro k hk
      rw [zero_pow hk,mul_zero,zero_mul]
  have h₂ : (∑ i, (q i : ℂ)) = 1 := by rw [← ofReal_sum,hq.total,ofReal_one]
  have h₃ : (∑ j, (s j : ℂ)) = 1 := by rw [← ofReal_sum,hs.total,ofReal_one]
  simp only [F,h₁,mul_one,←Finset.mul_sum,h₂,h₃]

lemma diff (hm : 0 < m) (hp : Valid m p) (hx : ∀ i, ‖x i‖=1) (hy : ∀ j, ‖y j‖=1) :
    DifferentiableOn ℂ (F m p x q y s) (ball 0 1) := by
  apply DifferentiableOn.sum
  intro i _
  apply DifferentiableOn.sum
  intro j _
  exact (PB.psi_differentiableOn hm (hp _ (ip hx hy i j))).const_mul _

lemma series (hm : 0 < m) (hp : Valid m p) (hx : ∀ i, ‖x i‖=1) (hy : ∀ j, ‖y j‖=1)
    (q : ι → ℝ) (s : κ → ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => B p x q y s k * z^k * (PB.heat (2*m) k:ℂ)) (F m p x q y s z) := by
  have h₁ (i : ι) (j : κ) := (PB.psi_hasSum hm (hp _ (ip hx hy i j)) z hz).mul_left
    ((q i : ℂ) * (s j : ℂ))
  have h₂ (i : ι) := hasSum_sum (s := Finset.univ) (fun j _ => h₁ i j)
  refine (hasSum_sum (s := Finset.univ) (fun i _ => h₂ i)).congr_fun ?_
  intro k
  simp only [B, Finset.sum_mul, mul_assoc]

lemma plus (x : ι → E n) (q : ι → ℝ) (y : κ → E n) (s : κ → ℝ) (k : ℕ) :
    coeff p (Sum.elim x y) (Sum.elim q s) k =
      coeff p x q k + coeff p y s k + 2*B p x q y s k := by
  have h : B p y s x q k = B p x q y s k := by
    unfold B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm,mul_comm (s j : ℂ)]
  unfold coeff
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  unfold B at *
  rw [h]
  ring

lemma minus (x : ι → E n) (q : ι → ℝ) (y : κ → E n) (s : κ → ℝ) (k : ℕ) :
    coeff p (Sum.elim x y) (Sum.elim q (-s)) k =
      coeff p x q k + coeff p y s k - 2*B p x q y s k := by
  rw [plus]
  simp only [coeff,B,Pi.neg_apply,ofReal_neg,neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

end MM.DP.Mixed
