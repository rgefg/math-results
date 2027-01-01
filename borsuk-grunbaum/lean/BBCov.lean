import BBWDef
import BBWalkLim
noncomputable section
open MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology
namespace BU.AuxP

variable {n : ℕ} [IsProbabilityMeasure (ga n)] {f : E n → E n}

lemma covary_zero (h : Law n) (hf : LipschitzWith 1 f) : 0 ≤ covary f 0 := by
  have hi := (lip_mem h hf).integrable (by norm_num)
  simp only [covary,pair,heat,mix,sine,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    sub_zero,Real.sqrt_one,zero_smul,one_smul,zero_add]
  simp_rw [real_inner_comm (∫ y, f y ∂ga n)]
  rw [integral_inner hi]
  exact real_inner_self_nonneg

lemma covary_one (f : E n → E n) : covary f 1 = pair (ga n) f f := by
  have ha : heat 1 f = f := by
    funext x
    simp [heat,mix,sine]
  rw [covary,ha]

lemma covary_neg (h : Law n) (hf : LipschitzWith 1 f)
    (he : ∀ x, f (-x) = f x) (t : ℝ) : covary f (-t) = covary f t := by
  have ha : heat (-t) f = heat t f := by
    ext x
    rw [← heat_even h t hf he x]
    simp only [heat,mix,sine,neg_sq,neg_smul,smul_neg]
  rw [covary,ha,covary]

def clip (t : ℝ) := min 1 (max (-1) t)
lemma clip_bound (t : ℝ) : |clip t| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
lemma clip_exact {t : ℝ} (ht : |t| ≤ 1) : clip t = t := by
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  rw [clip,max_eq_right ha,min_eq_right hb]

lemma covary_clip_continuous (h : Law n) (hf : LipschitzWith 1 f) :
    Continuous (fun t => covary f (clip t)) := by
  let H := fun (t : ℝ) (z : E n × E n) => ⟪f z.1,f (mix (clip t) z)⟫
  have ht (t : ℝ) : clip t ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (clip_bound t) 2
  have hcov : (fun t => covary f (clip t)) = fun t => ∫ z,H t z ∂ga₂ n := by
    funext t
    exact heat_pair h (ht t) (lip_mem h hf) hf
  rw [hcov]
  have hi := ((law_mem h).norm.comp_measurePreserving (fst_m n)).add
    ((law_mem h).norm.comp_measurePreserving (snd_m n))
  have hb := (lip_mem h hf).norm.comp_measurePreserving (fst_m n)
  have hi' : Integrable
      (fun z : E n × E n => ‖f z.1‖ * (‖z.1‖+‖z.2‖+‖f 0‖)) (ga₂ n) :=
    hb.integrable_mul (hi.add (memLp_const ‖f 0‖))
  apply continuous_of_dominated _ _ hi' _
  · intro t
    have hfc := hf.continuous
    unfold H mix
    apply Continuous.aestronglyMeasurable
    fun_prop
  · intro t
    filter_upwards with z
    have hl := hf.dist_le_mul (mix (clip t) z) 0
    simp only [NNReal.coe_one,one_mul,dist_eq_norm,sub_zero] at hl
    have hsin : |sine (clip t)| ≤ 1 := by
      rw [sine, abs_of_nonneg (by positivity), Real.sqrt_le_iff]
      exact ⟨one_pos.le, by nlinarith [sq_nonneg (clip t)]⟩
    unfold H
    rw [Real.norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hl)).trans (add_le_add_right ?_ _)
    unfold mix
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (clip_bound _))
      (mul_le_of_le_one_left (norm_nonneg _) hsin)
  · filter_upwards with z
    have hfc := hf.continuous
    unfold H mix sine clip
    fun_prop

lemma covary_tendsto (h : Law n) (hf : LipschitzWith 1 f)
    (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun j => Walsh.walk (j+1) (covary f) t) atTop (𝓝 (covary f t)) := by
  let g := fun x => covary f (clip x)
  have hc : Continuous g := covary_clip_continuous h hf
  obtain ⟨a,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hc.abs.continuousOn
  have he (x) (hx : |x| ≤ 1) : g x = covary f x := by unfold g; rw [clip_exact hx]
  have h1 := Walsh.walk_tendsto (abs_nonneg (g a))
    (fun x hx => hmax (abs_le.mp hx)) hc ht
  have h2 (j : ℕ) : Walsh.walk (j+1) g t = Walsh.walk (j+1) (covary f) t :=
    le_antisymm (Walsh.walk_mono _ ht (fun x hx => (he x hx).le))
      (Walsh.walk_mono _ ht (fun x hx => (he x hx).ge))
  simp_rw [h2,he _ ht] at h1
  exact h1

end BU.AuxP
