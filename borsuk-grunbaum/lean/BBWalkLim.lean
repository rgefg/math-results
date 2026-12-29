import BBWalk
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace BU.Walsh

lemma walk_tendsto {f : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ M)
    (hc : Continuous f) {t : ℝ} (ht : |t| ≤ 1) :
    Tendsto (fun n => walk (n+1) f t) atTop (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) (ε/2) hε'
  let K := 2*M/δ^2
  have hk : 0 ≤ K := by unfold K; positivity
  have hen (x : ℝ) (hx : |x| ≤ 1) : |f x-f t| ≤ K*(x-t)^2+ε/2 := by
    by_cases h : |x-t| < δ
    · have hi := hd (x:=x) (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hi
      exact hi.le.trans (le_add_of_nonneg_left (by positivity))
    · have h' := pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
      rw [sq_abs] at h'
      have hr : K*δ^2 = 2*M := div_mul_cancel₀ _ (by positivity)
      have hu := mul_le_mul_of_nonneg_left h' hk
      apply (abs_sub _ _).trans
      linarith only [hu,hr,hε,hb x hx,hb t ht]
  obtain ⟨N,hN⟩ := exists_nat_gt (K/(ε/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hw : K*((1-t^2)/((n:ℝ)+1)) < ε/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε'] at hN
    nlinarith only [hN,mul_le_mul_of_nonneg_right hn' hε'.le,hε,
      mul_nonneg hk (sq_nonneg t)]
  have ha := walk_mono (n+1) ht (f:=f)
    (g:=fun x => K*(x-t)^2 + (ε/2+f t))
    (fun x hx => by linarith only [(abs_le.mp (hen x hx)).2])
  have hl := walk_mono (n+1) ht (g:=f)
    (f:=fun x => -K*(x-t)^2 + (f t-ε/2))
    (fun x hx => by linarith only [(abs_le.mp (hen x hx)).1])
  rw [walk_affine _ (fun x => (x-t)^2),walk_variance] at ha hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [ha,hl,hw]

lemma walk_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ x : ℝ, |x| ≤ 1 → Integrable (fun u => F u x) μ ∧
      (∫ u, F u x ∂μ) = f x) (n : ℕ) (t : ℝ) :
    Integrable (fun u => walk n (F u) t) μ ∧
      (∫ u, walk n (F u) t ∂μ) = walk n f t := by
  induction n generalizing F f with
  | zero => exact ha _ (by norm_num)
  | succ n ih =>
    obtain ⟨hi,he⟩ := ih (F:=fun u => F u ∘ step n 1) (f:=f ∘ step n 1)
      (fun x hx => ha _ (step_le _ (by norm_num) hx))
    obtain ⟨hj,hj'⟩ := ih (F:=fun u => F u ∘ step n (-1)) (f:=f ∘ step n (-1))
      (fun x hx => ha _ (step_le _ (by norm_num) hx))
    simp only [walk]
    constructor
    · exact ((hi.const_mul _).add (hj.const_mul _)).div_const _
    rw [integral_div, integral_add (hi.const_mul _) (hj.const_mul _),
      integral_const_mul, integral_const_mul, he, hj']

end BU.Walsh
