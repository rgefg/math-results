import MCGrid
import MAEstimate
open Real
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {n j l N : ℕ} {x : ι → E n} {p q : ι → ℝ}
variable {θ t a : ℝ}

lemma actual (h : Setup x θ t) (ht : t ≤ 1/1000) (hp : Law p) :
    Curve (v x p θ) (fun i => info x p θ i/n) (Δ n θ) t := by
  have hn := h.npos
  have hx := h.tpos
  refine ⟨by unfold Δ; positivity,h.bpos,ht,v_nonneg h hp,v_drop h hp,?_,?_,reflected_sum h hp⟩
  · rw [info_zero h hp,zero_div]
  · intro i
    rw [←sub_div]
    refine (div_le_div_of_nonneg_right (info_step h hp i) hn.le).trans_eq ?_
    have ht' : 0 < 1-t := by linarith
    field_simp;ring

lemma first (h : Setup x θ t) (ht : t ≤ 1/1000)
    (ha : 0 < a) (hat : a^2=t)
    (hp : Law p)
    (hq : ∀ r ≤ N, Slice x p q θ (n*t) (n*t) (r*l))
    (hn : 32 ≤ n*t^3) (hj : j*Δ n θ=a)
    (hl : (l:ℝ)*Δ n θ=t) (hN : (N:ℝ)*t=8)
    (hy : Light x p (1/4-t) (exp (-n*(R-t)))) :
    v x q θ j ≤ 3/8 + 64*a := by
  have hc := actual h ht (hq 0 (Nat.zero_le N)).law
  refine hc.first_cross ha hat hj hl hN ?_
  intro r hr hv
  have hle : ((r*l:ℕ):ℝ)*Δ n θ ≤ 8 := by
    rw [Nat.cast_mul,mul_assoc,hl]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ N) h.bpos.le).trans_eq hN
  have hv' : v x q θ (r*l) ≤ (1/4-t)-3*t*(1/4-t) := by nlinarith [h.bpos]
  have he := grid_bound h ht hp (hq _ hr) hle hn (by linarith : 0 < 1/4-t) hy hv'
  linarith

theorem core (h : Setup x θ t) (ht : t ≤ 1/1000)
    (ha : 0 < a) (hat : a^2=t) (has : a ≤ 1/1000)
    (hp : Law p)
    (hq : ∀ r ≤ N, Slice x p q θ (n*t) (n*t) (r*l))
    (hn : 32 ≤ n*t^3) (hj : j*Δ n θ=a)
    (hjs : ∃ r ≤ N, j=r*l)
    (hl : (l:ℝ)*Δ n θ=t) (hN : (N:ℝ)*t=8)
    (hy : Light x p (1/4-t) (exp (-n*(R-t)))) :
    ¬ Light x p (3/8+65*a) (exp (-n*(3*a))) := by
  intro hh
  have hv := first h ht ha hat hp hq hn hj hl hN hy
  obtain ⟨r,hr,he⟩ := hjs
  have hqj := hq r hr
  rw [←he] at hqj
  have hle : (j:ℝ)*Δ n θ ≤ 8 := by linarith
  have has' : t ≤ a/1000 := by nlinarith
  have hi : 3/8+65*a ≤ 1 := by linarith
  have hv' : v x q θ j ≤ (3/8+65*a)-3*t*(3/8+65*a) := by
    linarith [mul_le_mul_of_nonneg_left hi h.bpos.le]
  have he' := grid_bound h ht hp hqj hle hn (by positivity : 0 < 3/8+65*a) hh hv'
  have hin := (actual h ht hqj.law).I_bound j
  linarith

#print axioms core
end MM.MC
