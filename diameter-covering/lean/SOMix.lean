import SOEarly
import SOShell
open Real Filter Topology
noncomputable section
namespace MM.SO
open MC MC.Curve
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] {n N l k : ℕ} {x y : ι → E n} {p q : ι → ℝ} {θ t η : ℝ}

lemma law_point (h : Law p) : Nonempty ι := by
  obtain ⟨i,_⟩ := h.some_pos
  exact ⟨i⟩

lemma cross_diag (hp : Law p) (hd : ∀ i j, ‖x i-y j‖^2 ≤ (n:ℝ)/4) :
    ∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ) := by
  obtain ⟨a⟩ := law_point hp
  intro i j
  have he := dist_triangle (x i) (y a) (x j)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (y a)] at he
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, hd i a,hd j a,
    sq_nonneg (‖x i-y a‖-‖x j-y a‖)]

lemma shift_light {s H : ℝ} (hl : Light x p s H) (z : E n) :
    Light (fun i => x i-z) p s H := by
  intro c
  simpa only [sub_add_eq_sub_sub] using hl (z+c)

lemma weaken {s A B : ℝ} (hl : Light x p s (exp (-(n:ℝ)*A))) (ha : B ≤ A) :
    Light x p s (exp (-(n:ℝ)*B)) :=
  fun z => (hl z).trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (by simp)))

lemma Run.lo (h : Run x p q t θ N l)
    (hc : ∀ s : ℝ, 1/16 ≤ s → s ≤ 7*(1/16)/4 →
      Light x p s (exp (-(n:ℝ)*(R-t-log (s/(1/16))/2-t)))) :
    ∀ r ≤ N, J (v x q θ) (Δ n θ) (r*l) ≤ T t →
      1/16 < v x q θ (r*l) ∧ F t ≤ v x q θ (r*l)*exp (J (v x q θ) (Δ n θ) (r*l)) := by
  intro r hr
  apply at_T h.curve
  intro s hs hs'
  exact h.test r hr s _ (by linarith) (hc s hs hs')

lemma Run.hi (h : Run x p q t θ N l) (hN : 16 ≤ N*t)
    (he : 0<η) (he' : η≤1/1000) (ht : t ≤ η^2/100000)
    (hk : 1/5 ≤ (k:ℝ)*(Δ n θ))
    (hv : F t ≤ v x q θ k*exp (J (v x q θ) (Δ n θ) k))
    (hS : v x q θ k + S (v x q θ) (Δ n θ) k ≤ 3/32+14*t) :
    ¬ Light x p (3/32+η) (exp (-(n:ℝ)*η)) := by
  intro ha
  apply early h.curve h.stride hN he he' ht _ hk hv hS
  intro r hr h₀
  apply h.test r hr _ _ (by positivity) ha
  nlinarith [h.curve.tp]

theorem mixed (hexp : Expand) (hshell : Shell) : Mixed := by
  obtain ⟨η,he,he',hs⟩ := hshell
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop (1000:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const
      (by positivity : 0<η^2/100000))).exists
  let t : ℝ := 1/m
  have hm' : (0:ℝ)<m := by exact_mod_cast (show (0:ℕ)<m by omega)
  have ht' : 0<t := by unfold t;positivity
  change t<η^2/100000 at ht
  have he₀ : t ≤ η := by nlinarith
  obtain ⟨N,hN₀⟩ := exists_nat_gt (max (m:ℝ) (16/t))
  have hmN : m ≤ N := by exact_mod_cast (le_max_left _ _).trans hN₀.le
  have hN : 16 ≤ (N:ℝ)*t := (div_le_iff₀ ht').mp ((le_max_right _ _).trans hN₀.le)
  refine ⟨R-t,by linarith [R_lower],by linarith,?_⟩
  filter_upwards [make_run hm hmN,hs,hexp (1/16) t (by norm_num) ht'] with n hg hsh hx
  intro ι inst x y p q hp hq hd hl₁ hl₂
  obtain ⟨a⟩ := law_point hp
  let X := fun i => x i-x a
  let Y := fun i => y i-x a
  have hd' (i j : ι) : ‖X i-Y j‖^2 ≤ (n:ℝ)/4 := by
    simpa only [X,Y,sub_sub_sub_cancel_right] using hd i j
  have hd'' (i j : ι) : ‖Y i-X j‖^2 ≤ (n:ℝ)/4 := by rw [norm_sub_rev];exact hd' _ _
  have h₁ (i : ι) : ‖X i‖^2 ≤ (n:ℝ) := cross_diag hp hd i a
  have h₂ (i : ι) : ‖Y i‖^2 ≤ (n:ℝ) := by
    unfold Y;rw [norm_sub_rev];linarith [hd a i,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p',hx'⟩ := hg X p hp h₁ (cross_diag hp hd')
  obtain ⟨q',hy'⟩ := hg Y q hq h₂ (cross_diag hp hd'')
  have hj := joint_reflection hx'.setup hy'.setup hx'.law hy'.law hd'
  have hx₀ := shift_light hl₁ (x a)
  have hy₀ := shift_light hl₂ (x a)
  obtain ⟨k,hk,hvx,hvy,hSx,hSy⟩ := meet hx'.curve hy'.curve hx'.stride hN
    (hx'.lo fun s h₁ h₂ => hx X p hp _ s h₁ h₂ hx₀)
    (hy'.lo fun s h₁ h₂ => hx Y q hq _ s h₁ h₂ hy₀) hj
  exact hsh X Y p q hp hq hd'
    (weaken hx₀ (by linarith)) (weaken hy₀ (by linarith))
    (hx'.hi hN he he' ht.le hk hvx hSx)
    (hy'.hi hN he he' ht.le hk hvy hSy)
#print axioms mixed
end MM.SO
