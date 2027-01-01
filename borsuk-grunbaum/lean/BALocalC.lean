import BBGauss
import BATransportC
noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace
namespace BU
set_option maxHeartbeats 700000

private theorem centered_sq {n : ℕ} {f : E n → ℝ} (hl : LipschitzWith 10 f) :
    Integrable (fun z => (f z - ∫ y, f y ∂ga n)^2) (ga n) := by
  apply ga_sq_lip
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hl.dist_le_mul x y

private theorem good_pair {n : ℕ} {f : E n → ℝ} (hl : LipschitzWith 10 f)
    (hf : (∫ x, f x ∂ga n) ≤ 0) :
    ∃ B : Set (E n), MeasurableSet B ∧ (∀ x ∈ B, -x ∈ B) ∧
      (∀ x ∈ B, f x ≤ Real.sqrt (n:ℝ) / 1000000) ∧
      (n:ℝ) * (ga n).real Bᶜ ≤ 2 * 10^16 := by
  let d := fun x => (f x - ∫ y, f y ∂ga n)^2
  let W := fun x => d x + d (-x)
  let B := {x | W x ≤ (n:ℝ)/10^12}
  have hi : Integrable d (ga n) := centered_sq hl
  have hi' : Integrable (fun x => d (-x)) (ga n) :=
    ((ga_iso n).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hw : Integrable W (ga n) := hi.add hi'
  have hb : MeasurableSet B := by
    have hc : Continuous d := (hl.continuous.sub continuous_const).pow _
    exact (isClosed_le (hc.add (hc.comp continuous_neg)) continuous_const).measurableSet
  refine ⟨B,hb,?_,?_,?_⟩
  · intro x hx
    simpa [B,W,add_comm] using hx
  · intro x hx
    change (f x - ∫ y, f y ∂ga n)^2 + d (-x) ≤ (n:ℝ)/10^12 at hx
    have h : (f x - ∫ y, f y ∂ga n)^2 ≤ (Real.sqrt (n:ℝ)/1000000)^2 := by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      have hz : 0 ≤ d (-x) := sq_nonneg _
      linarith
    linarith [le_of_sq_le_sq h (by positivity)]
  · have h1 : (∫ x, W x ∂ga n) ≤ 20000 := by
      have h2 : (∫ x, d (-x) ∂ga n) = (∫ x, d x ∂ga n) :=
        (ga_iso n).integral_comp (continuous_neg.measurableEmbedding neg_injective) d
      have h3 : (∫ x, d x ∂ga n) ≤ 10000 := ga_poincare n f hl
      unfold W
      rw [integral_add hi hi',h2]
      linarith
    have h2 : ∀ x ∈ Bᶜ, (n:ℝ)/10^12 ≤ W x :=
      fun x hx => le_of_not_ge hx
    have h3 := setIntegral_ge_of_const_le hb.compl (measure_ne_top _ _) h2 hw.integrableOn
    have h4 : 0 ≤ᵐ[ga n] W := Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h5 := h3.trans ((setIntegral_le_integral hw h4).trans h1)
    linarith

private theorem norm_tail {n : ℕ} {B : Set (E n)}
    (hb : (n:ℝ) * (ga n).real B ≤ 2 * 10^16) :
    (∫ x in B, ‖x‖^2 ∂ga n) ≤ 5 * 10^16 := by
  let m := ∫ x : E n, ‖x‖ ∂ga n
  let f := fun x : E n => ‖x‖
  have hl : LipschitzWith 10 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [f,dist_eq_norm,one_mul] using (dist_norm_norm_le x y).trans
      (le_mul_of_one_le_left (norm_nonneg _) (show (1:ℝ) ≤ ((10:NNReal):ℝ) by norm_num))
  have hi : Integrable (fun x : E n => ‖x‖) (ga n) := ga_int_lip hl
  have hm : m^2 ≤ (n:ℝ) := by
    have h : (∫ x : E n, 2*m*‖x‖ ∂ga n) ≤ ∫ x, ‖x‖^2 + m^2 ∂ga n := by
      apply integral_mono (hi.const_mul _) ((ga_int n).add (integrable_const _))
      intro x
      change 2*m*‖x‖ ≤ ‖x‖^2+m^2
      nlinarith [sq_nonneg (‖x‖-m)]
    rw [integral_const_mul,integral_add (ga_int n) (integrable_const _),ga_moment] at h
    simp only [integral_const,show (ga n).real Set.univ = 1 by simp,one_smul] at h
    change 2*m*m ≤ (n:ℝ) + m^2 at h
    linarith
  let d := fun x : E n => (‖x‖-m)^2
  have hd : Integrable d (ga n) := centered_sq hl
  have h₁ : (∫ x in B, d x ∂ga n) ≤ 10000 :=
    (setIntegral_le_integral hd (Eventually.of_forall (fun _ => sq_nonneg _))).trans
      (ga_poincare n f hl)
  have h₂ : (∫ x in B, ‖x‖^2 ∂ga n) ≤ (∫ x in B, 2*d x + 2*(n:ℝ) ∂ga n) := by
    apply integral_mono (ga_int n).integrableOn (((hd.const_mul 2).add
      (integrable_const (2*(n:ℝ)))).integrableOn)
    intro x
    change ‖x‖^2 ≤ 2*(‖x‖-m)^2+2*(n:ℝ)
    linarith [sq_nonneg (‖x‖-2*m)]
  rw [integral_add (hd.const_mul 2).integrableOn (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul] at h₂
  linarith

theorem local_mass {n : ℕ} (hn : 10^50 ≤ n) {R : E n → E n} (hr : Reflect R)
    (v : E n) (A : Set (E n)) (ha : MeasurableSet A)
    (f : E n → ℝ) (hl : LipschitzWith 10 f) (hi : Integrable f (ga n))
    (hf : (∫ x, f x ∂ga n) ≤ 0)
    (hgood : ∀ g, f g ≤ Real.sqrt (n:ℝ) / 1000000 → ∀ r : ℝ, 0 < r →
      r • (g - sC • R g + v) ∈ A)
    (hcosti : Integrable (fun x => ‖x - sC • R x + v‖^2) (ga n))
    (hcost : (∫ x, ‖x - sC • R x + v‖^2 ∂ga n) ≤ 1.328335 * (n:ℝ)) :
    (1:ℝ) / (2 * bC^n) ≤ (ga n).real A := by
  have hn' : (10:ℝ)^50 ≤ n := by exact_mod_cast hn
  obtain ⟨B,hm,hs,hf',hw⟩ := good_pair hl hf
  have hb : (1:ℝ)/2 ≤ (ga n).real B := by
    rw [measureReal_compl hm,show (ga n).real Set.univ = 1 by simp] at hw
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-(ga n).real B by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine transport (ga_int n) (ga_iso n) hr v B A hm ha hb hs
    (fun x hx => hgood x (hf' x hx)) ?_
  apply le_trans ((setIntegral_le_integral hcosti
    (Eventually.of_forall fun _ => sq_nonneg _)).trans hcost)
  have hlower := integral_add_compl hm (ga_int n)
  rw [ga_moment] at hlower
  have ht := norm_tail hw
  unfold MC bC sC
  linarith
#print axioms local_mass
end BU
