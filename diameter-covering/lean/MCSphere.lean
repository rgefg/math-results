import MCHarvest
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1800000

def Block : Prop :=
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι]
      (x : ι → E n) (p : ι → ℝ), Law p → (∀ i, ‖x i‖=1) →
      (∀ i j, -(1/3:ℝ) ≤ ⟪x i,x j⟫) → ¬ Caps x p δ

def Hard (s B : ℝ) (n : ℕ) : Prop :=
    ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖^2 ≤ (n:ℝ)) → (∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ)) →
      ¬ Light x p s (exp (-n*B))

lemma cap_slack {a δ : ℝ} (ha : 0<a) (he : 200*a ≤ δ) :
    (3/8+65*a)*(1-(√(1/3)+δ)^2) ≤ 1/4-a^2 := by
  have hs := Real.sq_sqrt (show 0≤(1/3:ℝ) by norm_num)
  have hl : 1/2 ≤ √(1/3:ℝ) := by nlinarith [Real.sqrt_nonneg (1/3)]
  have hp : 0 < δ := by linarith
  have hy : 1-(√(1/3)+δ)^2 ≤ 2/3-200*a := by
    nlinarith [mul_le_mul_of_nonneg_right hl hp.le]
  nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 3/8 + 65*a)]

lemma cap_mass {a δ n : ℝ} (ha : 0<a) (ha' : a ≤ 1/1000)
    (he : 200*a ≤ δ) (hn : 1 ≤ n*a) :
    exp (n*(3*a)+n*a) * exp (-n*(R-a^2)) ≤
    exp ((n+1)*(Real.log (2/3)/2+δ)) := by
  rw [←Real.exp_add,exp_le_exp,show (2/3:ℝ)=(3/2)⁻¹ by norm_num,Real.log_inv]
  have h₀ : 0≤n := by nlinarith
  have hR := R_upper
  unfold R at *
  nlinarith only [hR,he,ha,hn,mul_le_mul_of_nonneg_left he h₀,
    mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) h₀]

theorem obstruction (hb : Block) :
    ∃ s B : ℝ, 0 < s ∧ s < 1/4 ∧ 0 < B ∧ B < R ∧ ∀ᶠ n : ℕ in atTop, Hard s B n := by
  obtain ⟨δ,hd,hN⟩ := hb
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1000 (200/δ))
  have hm' : 1000 ≤ m := by exact_mod_cast ((le_max_left _ _).trans hm.le)
  have hmr : (1000:ℝ) ≤ m := by exact_mod_cast hm'
  have hm₀ : (0:ℝ)<m := by linarith
  let a : ℝ := 1/m
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1/1000 := by unfold a;gcongr
  have he : 200*a ≤ δ := by
    have hle := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hm.le)
    unfold a
    rw [←mul_div_assoc,div_le_iff₀ hm₀]
    linarith
  have hs : (0:ℝ) < 1/4-a^2 := by nlinarith
  refine ⟨1/4-a^2,R-a^2,hs,by nlinarith,by nlinarith [R_lower],by nlinarith,?_⟩
  have hsuc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [finite_step hm',linear 1 ha,hsuc.eventually hN,
    poly_exp (show (0:ℝ)<2 by norm_num) ha 1,eventually_ge_atTop (1:ℕ)]
      with n hfin hn hblock hpoly h₁
  intro ι inst x p hp hx hdia hl
  have hl' := hfin x p hp hx hdia hl
  unfold Light at hl'
  push_neg at hl'
  obtain ⟨c,hc⟩ := hl'
  have hn' : ((n+1:ℕ):ℝ) ≤ exp (n*a) := by
    rw [pow_one] at hpoly
    push_cast
    linarith [show (1:ℝ) ≤ n by exact_mod_cast h₁]
  let W : ℝ := n*(3/8+65*a)
  have hw : W ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) (by linarith)
  have hw' : (n:ℝ)+1 ≤ (8/3)*W := by unfold W;linarith
  have hs' : W*(1-(√(1/3)+δ)^2) ≤ n*(1/4-a^2) := by
    unfold W
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap_slack ha he) (Nat.cast_nonneg _)
  rw [neg_mul] at hc
  obtain ⟨y,q,hq,hy,hyp,hyc⟩ := extract hp hdia hc hw hn' hw' hs' (by positivity) hl
  apply hblock y q hq hy hyp
  intro z hz
  have ht := (hyc z hz).trans (cap_mass ha ha' he hn)
  simpa only [Nat.cast_add,Nat.cast_one] using ht

#print axioms obstruction
end MM.MC
