import MCBin
import MCSharp
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1600000

namespace Curve
variable {v I : ℕ → ℝ} {d t a : ℝ} {N j l : ℕ}
variable (h : Curve v I d t)
include h
lemma crosses (hl : (l:ℝ)*d=t) (hn : (N:ℝ)*t=8) :
    v (N*l) ≤ 1/4-2*t := by
  have he : ((N*l:ℕ):ℝ)*d = 8 := by rw [Nat.cast_mul,mul_assoc,hl,hn]
  by_contra! hh
  have hv (i : ℕ) (hi : i ∈ Finset.range (N*l)) : (1/5:ℝ)^2 ≤ v i^2 :=
    pow_le_pow_left₀ (by norm_num)
      ((show 1/5 ≤ v (N*l) by linarith [h.small]).trans (h.dec (Finset.mem_range.mp hi).le)) 2
  have hs := Finset.sum_le_sum hv
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hs
  have hS : 8*(1/5:ℝ)^2 ≤ S v d (N*l) := by
    rw [S,←he,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs h.dp.le
  linarith [h.energy' (N*l),h.small]

lemma first_cross (ha : 0 < a) (ht : a^2=t) (hj : j*d=a)
    (hl : (l:ℝ)*d=t) (hn : (N:ℝ)*t=8)
    (hc : ∀ r ≤ N, v (r*l) ≤ 1/4-2*t → R-6*t ≤ I (r*l)) :
    v j ≤ 3/8+64*a := by
  have hx : ∃ r : ℕ, r ≤ N ∧ v (r*l) ≤ 1/4-2*t := ⟨N,le_rfl,h.crosses hl hn⟩
  classical
  have hh : ∃ r : ℕ, (r ≤ N ∧ v (r*l) ≤ 1/4-2*t) ∧
      (∀ z : ℕ, z < r → ¬(z ≤ N ∧ v (z*l) ≤ 1/4-2*t)) :=
    ⟨Nat.find hx,Nat.find_spec hx,fun z hz => Nat.find_min hx hz⟩
  obtain ⟨r,⟨hr,hv⟩,hmin⟩ := hh
  have hI := hc _ hr hv
  cases r with
  | zero =>
    rw [zero_mul,h.zero] at hI
    linarith [h.small,R_lower]
  | succ r =>
    have h₀ : 1/4-2*t ≤ v (r*l) := le_of_not_ge fun hh =>
      hmin r (Nat.lt_succ_self r) ⟨by omega,hh⟩
    rw [Nat.succ_mul] at hI
    exact h.step_critical ha ht hj hl h₀ hI
end Curve

variable {ι : Type} [Fintype ι] {n j k l N : ℕ} {x : ι → E n} {p q : ι → ℝ}
variable {θ t s H a B : ℝ}

lemma grid_bound (h : Setup x θ t) (ht : t ≤ 1/1000)
    (hp : Law p) (hs : Slice x p q θ (n*t) (n*t) k)
    (h₁ : (k:ℝ)*Δ n θ ≤ 8)
    (hn : 32 ≤ n*t^3)
    (hr : 0<s) (hl : Light x p s (exp (-n*B))) (hv : v x q θ k ≤ s-3*t*s) :
    B - 5*t ≤ info x q θ k / n := by
  have hn' := h.npos
  have tp := h.bpos
  have HH := transfer h (by linarith) hp hs (mul_pos hn' tp) hr hl
  have hx : (k:ℝ)*(4*θ^2)/(n*t)^2 ≤ t := by
    unfold Δ at h₁
    rw [←mul_div_assoc,div_le_iff₀ hn'] at h₁
    rw [div_le_iff₀ (by positivity : 0 < ((n:ℝ)*t)^2)]
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hn hn'.le]
  have hy : 3*t ≤ 1 - v x q θ k / s := by
    rw [le_sub_comm,div_le_iff₀ hr];linarith
  by_contra! hz
  rw [div_lt_iff₀ hn'] at hz
  have he : exp (info x q θ k + 2*(n*t) + n*t + n*t) * exp (-n*B) ≤ t := by
    rw [←Real.exp_add]
    apply le_trans (b:=exp (-(n*t))) (exp_le_exp.mpr (by linarith))
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht₁ : 1 ≤ n*t^2 := by
      have hle := mul_le_mul_of_nonneg_left (show t≤1 by linarith) (by positivity : 0 ≤ (n:ℝ)*t^2)
      nlinarith
    nlinarith only [tp,ht₁,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (n*t)) tp.le]
  linarith

#print axioms grid_bound
end MM.MC
