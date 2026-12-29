import DPCurve
open Real Filter
noncomputable section
namespace MM.DP
open MC MC.Curve
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] {n j k l N : ℕ} {x : ι → E n} {p q : ι → ℝ}
variable {θ t s H a B : ℝ}

lemma grid_bound_any (h : Setup x θ t) (ht : t ≤ 1/1000)
    (hp : Law p) (hs : Slice x p q θ (n*t) (n*t) k)
    (h₁ : (k:ℝ)*Δ n θ ≤ H)
    (hn : 4*H ≤ n*t^3) (hH : 1 ≤ H)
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

lemma poly_any {m N : ℕ} (hm : 1000 ≤ m) :
    ∀ᶠ n : ℕ in atTop, (((4*N*m^2+1)* n^2 : ℕ):ℝ) ^ (N + 1) ≤ exp ((n:ℝ)*(1/m)) := by
  have h₁ : 0 < m := by omega
  have he := poly_exp (show 0 < (((4*N*m^2+1:ℕ):ℝ))^(N+1) by positivity)
    (show 0 < (1/(m:ℝ)) by positivity) (2*(N+1))
  filter_upwards [he] with n hn
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul]
  exact hn

theorem make_grid {m N : ℕ} (hm : 1000 ≤ m) (hmN : m ≤ N) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      ∃ (v I : ℕ → ℝ) (d : ℝ) (l : ℕ), Curve v I d (1/m) ∧ (l:ℝ)*d=1/m ∧
       ∀ r ≤ N, ∀ s A : ℝ, 0<s → Light x p s (exp (-n*A)) →
         v (r*l) ≤ s-3*(1/m)*s → A-5*(1/m) ≤ I (r*l) := by
  let t : ℝ := 1/m
  have hm₁ : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ)<m := by linarith
  have ht : 0<t := by unfold t; positivity
  have ht' : t ≤ 1/1000 := by unfold t;gcongr
  have hM₀ : 1 ≤ (N:ℝ)*t := by
    unfold t; rw [←mul_div_assoc,div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ hm',one_mul,mul_one]
    exact_mod_cast hmN
  filter_upwards [poly_any (N:=N) hm,linear (4*(N*t)) (pow_pos ht 3),
    eventually_ge_atTop (1:ℕ)] with n hp₀ hn₀ hn
  intro ι inst x p hp hx hd
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  have hs := cfg ht ht' hn₁ hx hd
  let l := m*n^3
  let K := fun r : Fin (N+1) => r.val*l
  have hM (r : Fin (N+1)) :
      4 * (K r : ℝ) < (((4*N*m^2+1)*n^2:ℕ):ℝ)*(n*t) := by
    have hle : (r.val:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ r.isLt)
    unfold K l t
    push_cast
    field_simp
    rw [lt_div_iff₀ hm']
    nlinarith only [mul_le_mul_of_nonneg_right hle
      (show 0 ≤ (m:ℝ)^2 * (n:ℝ)^3 by positivity),show 0<(n:ℝ)^3 by positivity]
  have hp₁ : (((4*N*m^2+1)*n^2:ℕ):ℝ) ^ Fintype.card (Fin (N+1)) ≤ exp (n*t) := by
    rw [Fintype.card_fin]
    exact hp₀
  obtain ⟨q,hq⟩ := simultaneous hs (by linarith) hp K _ (mul_pos hn' ht) hM hp₁
  have hl : (l:ℝ)*Δ n (t/n)=t := by
    unfold l Δ t
    push_cast
    field_simp
    <;> ring
  refine ⟨_,_,_,l,actual hs ht' (hq ⟨0,by omega⟩).law,hl,?_⟩
  intro r hr s A hr' ha hv
  have hle : ((r*l:ℕ):ℝ)*Δ n (t/n) ≤ N*t := by
    rw [Nat.cast_mul,mul_assoc,hl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ N) ht.le
  exact grid_bound_any hs ht' hp (hq ⟨r,by omega⟩) hle hn₀ hM₀ hr' ha hv
#print axioms make_grid
end MM.DP
