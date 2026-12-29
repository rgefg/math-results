import MCBridge
import Mathlib.Analysis.SpecificLimits.Normed
open Real Filter
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1600000

lemma poly_exp {C d : ℝ} (hc : 0 < C) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k ≤ exp (n*d) := by
  have he := tendsto_pow_const_mul_const_pow_of_lt_one k (exp_pos (-d)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  filter_upwards [he.eventually_lt_const (show 0 < 1/C by positivity)] with n hn
  change (n:ℝ)^k * exp (-d)^n < 1/C at hn
  rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←div_eq_mul_inv,
    div_lt_div_iff₀ (exp_pos _) hc] at hn
  linarith

lemma linear (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)*d := by
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C/d))
  filter_upwards [h₁] with n hn
  exact (div_le_iff₀ hd).mp hn

variable {ι : Type} [Fintype ι] {n : ℕ} {x : ι → E n} {p : ι → ℝ}

lemma cfg {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hn : (1:ℝ) ≤ n) (hx : ∀ i, ‖x i‖^2 ≤ (n:ℝ))
    (hd : ∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) :
    Setup x (t/n) t := by
  have hp : (0:ℝ)<n := by linarith
  refine ⟨hp,by positivity,ht,by linarith,?_,hd⟩
  intro i j
  have hl := hx i
  rw [norm_sq] at hl
  have hl' := (Finset.single_le_sum (f:=fun a => (x i a)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hl
  have he : |x i j| ≤ n := by nlinarith [sq_abs (x i j)]
  rw [abs_mul,abs_of_pos (div_pos ht hp),div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left he ht.le

def C0 (m : ℕ) : ℕ := 40*m^6
def grids (m : ℕ) : ℕ := 8*m^2
def stride (m n : ℕ) : ℕ := m^2*n^3

lemma poly_condition {m : ℕ} (hm : 1000 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ((C0 m * n^2 : ℕ):ℝ) ^ (grids m + 1) ≤
      exp ((n:ℝ)*(1/m)^2) := by
  have h₁ : 0 < m := by omega
  have h₂ : 0 < C0 m := by unfold C0;positivity
  have he := poly_exp (show 0 < (C0 m:ℝ)^(grids m+1) by positivity)
    (show 0 < (1/(m:ℝ))^2 by positivity) (2*(grids m+1))
  filter_upwards [he] with n hn
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul]
  exact hn

lemma finite_step {m : ℕ} (hm : 1000 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      Light x p (1/4-(1/m)^2) (exp (-n*(R-(1/m)^2))) →
      ¬ Light x p (3/8+65*(1/m)) (exp (-n*(3*(1/m)))) := by
  let a : ℝ := 1/m
  let t : ℝ := a^2
  have hm₁ : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have ha : 0<a := by unfold a;positivity
  have ht : 0<t := by unfold t; positivity
  have ha' : a ≤ 1/1000 := by unfold a; gcongr
  have ht' : t ≤ 1/1000 := by unfold t;nlinarith
  filter_upwards [poly_condition hm,linear 32 (pow_pos ht 3),
    eventually_ge_atTop (1:ℕ)] with n hp₀ hn₀ hn
  intro ι inst x p hp hx hd hy
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  have hs := cfg ht ht' hn₁ hx hd
  let N := grids m
  let l := stride m n
  let K := fun r : Fin (N+1) => r.val*l
  have hM (r : Fin (N+1)) : 4 * (K r : ℝ) < ((C0 m * n^2 : ℕ):ℝ)*(n*t) := by
    have hle : (r.val:ℝ) ≤ 8*(m:ℝ)^2 := by
      exact_mod_cast (Nat.le_of_lt_succ r.isLt)
    unfold K l stride C0 t a
    push_cast
    field_simp
    rw [lt_div_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith only [mul_le_mul_of_nonneg_right hle
      (show 0 ≤ (m:ℝ)^4 * (n:ℝ)^3 by positivity),
      show 0<(m:ℝ)^6*(n:ℝ)^3 by positivity]
  have hp₁ : ((C0 m * n^2 : ℕ):ℝ) ^ Fintype.card (Fin (N+1)) ≤ exp (n*t) := by
    rw [Fintype.card_fin]
    exact hp₀
  obtain ⟨q,hq⟩ := simultaneous hs (by linarith) hp K _ (mul_pos hn' ht) hM hp₁
  have hl : (l:ℝ)*Δ n (t/n)=t := by
    unfold l stride Δ t a
    push_cast
    field_simp
    <;> ring
  have hj : ((m*l:ℕ):ℝ)*Δ n (t/n)=a := by
    rw [Nat.cast_mul,mul_assoc,hl]
    unfold t a
    field_simp;ring
  have hN : (N:ℝ)*t=8 := by
    unfold N grids t a; push_cast; field_simp
  have hmN : m ≤ N := by unfold N grids;nlinarith
  exact core hs ht' ha rfl ha' hp (q:=q) (fun r hr => hq ⟨r,Nat.lt_succ_of_le hr⟩)
    hn₀ hj ⟨m,hmN,rfl⟩ hl hN hy
#print axioms finite_step
end MM.MC
