import SOBase
open Real Filter
noncomputable section
namespace MM.SO
open MC MC.Curve DP
set_option maxHeartbeats 1800000

structure Run {ι : Type} [Fintype ι] {n : ℕ}
    (x : ι → E n) (p q : ι → ℝ) (t θ : ℝ) (N l : ℕ) : Prop where
  setup : Setup x θ t
  law : Law q
  curve : Curve (v x q θ) (fun i => info x q θ i/n) (Δ n θ) t
  stride : (l:ℝ)*Δ n θ=t
  big : 32 ≤ n*t^3
  grid : ∀ r ≤ N, Slice x p q θ (n*t) (n*t) (r*l)
  cost : ∀ r ≤ N, ((r*l:ℕ):ℝ)*(4*θ^2) ≤ (n*t)^2*t
  test : ∀ r ≤ N, ∀ s A : ℝ, 0<s → Light x p s (exp (-n*A)) →
         v x q θ (r*l) ≤ s-3*t*s → A-5*t ≤ info x q θ (r*l)/n

theorem make_run {m N : ℕ} (hm : 1000 ≤ m) (hmN : m ≤ N) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      ∃ q, Run x p q (1/m) ((1/m)/n) N (m*n^3) := by
  let t : ℝ := 1/m
  have hm₁ : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ)<m := by linarith
  have ht : 0<t := by unfold t; positivity
  have ht' : t ≤ 1/1000 := by unfold t;gcongr
  have hM₀ : 1 ≤ (N:ℝ)*t := by
    unfold t; rw [←mul_div_assoc,div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ hm',one_mul,mul_one]
    exact_mod_cast hmN
  filter_upwards [poly_any (N:=N) hm,linear (4*(N*t)) (pow_pos ht 3),
    linear 32 (pow_pos ht 3),eventually_ge_atTop (1:ℕ)] with n hp₀ hn₀ hb hn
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
  have hle (r : ℕ) (hr : r ≤ N) : ((r*l:ℕ):ℝ)*Δ n (t/n) ≤ N*t := by
    rw [Nat.cast_mul,mul_assoc,hl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ N) ht.le
  have hh := (hq ⟨0,by omega⟩).law
  refine ⟨q,hs,hh,actual hs ht' hh,hl,hb,fun r hr => hq ⟨r,by omega⟩,?_,?_⟩
  · intro r hr
    have hx' := hle r hr
    unfold Δ at hx'
    rw [←mul_div_assoc,div_le_iff₀ hn'] at hx'
    change ((r*l:ℕ):ℝ)*(4*(t/n)^2) ≤ (n*t)^2*t
    nlinarith only [hx',mul_le_mul_of_nonneg_right hn₀ hn'.le]
  · intro r hr s A hr' ha hv
    exact grid_bound_any hs ht' hp (hq ⟨r,by omega⟩) (hle r hr) hn₀ hM₀ hr' ha hv
#print axioms make_run
end MM.SO
