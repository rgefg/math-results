import BAContract
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} [IsProbabilityMeasure (ga n)] {f g : E n → E n}

theorem mean_lin (hf : MemLp f 2 (ga n)) (hg : MemLp g 2 (ga n)) (a b : ℝ)
    (hz : (∫ x, f x ∂ga n) = 0) (hw : (∫ x, g x ∂ga n) = 0) :
    (∫ x, (a • f - b • g) x ∂ga n) = 0 := by
  have h1 : Integrable (fun x => a • f x) (ga n) :=
    (hf.const_smul a).integrable (by norm_num)
  have h2 : Integrable (fun x => b • g x) (ga n) :=
    (hg.const_smul b).integrable (by norm_num)
  simp only [Pi.sub_apply,Pi.smul_apply]
  rw [integral_sub h1 h2,integral_smul,integral_smul,hz,hw,smul_zero,smul_zero,sub_zero]

theorem pair_odd (h : Law n) (hf : MemLp f 2 (ga n)) (he : ∀ x, f (-x) = f x) :
    pair (ga n) (vec n) f = 0 := by
  have hi := inner_int (law_mem h) hf
  have hh := map_mean h.neg _ hi.aestronglyMeasurable
  simp only [vec,id_eq,he,inner_neg_left] at hh
  rw [integral_neg] at hh
  unfold pair vec
  simp only [id_eq]
  linarith

theorem pair_white (h : Law n) (hf : MemLp f 2 (ga n)) (he : ∀ x, f (-x) = f x)
    (a b : ℝ) :
    pair (ga n) (a • vec n - b • f) (a • vec n - b • f) =
      a^2 * n + b^2 * pair (ga n) f f := by
  rw [pair_lin (law_mem h) hf, pair_odd h hf he, pair_sq]
  change a ^ 2 * (∫ x : E n, ‖x‖^2 ∂ga n) + _ - _ = _
  rw [h.moment,mul_zero,sub_zero]

theorem pair_shift (hf : MemLp f 2 (ga n)) (hz : (∫ x, f x ∂ga n) = 0) (v : E n) :
    pair (ga n) (f + fun _ => v) (f + fun _ => v) = pair (ga n) f f + ‖v‖^2 := by
  have h₁ : pair (ga n) (fun _ => v) f = 0 := by
    rw [pair, integral_inner (hf.integrable (by norm_num)),hz,inner_zero_right]
  rw [pair_add_sq hf (memLp_const v),pair_comm _ f (fun _ => v),h₁,
    pair_sq _ (fun _ => v)]
  simp

theorem center_data (h : Law n) (hr : Reflect f) :
    ∃ (m : E n) (g : E n → E n), m = (∫ x, f x ∂ga n) ∧ (∀ x, g x = f x - m) ∧
      LipschitzWith 1 g ∧ (∀ x, g (-x) = g x) ∧ (∫ x, g x ∂ga n) = 0 ∧
      pair (ga n) g g ≤ (n:ℝ) - ‖m‖^2 ∧ ‖m‖^2 ≤ n := by
  let m := ∫ x, f x ∂ga n
  let g := fun x => f x - m
  have hf := lip_mem h hr.lip
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [g,dist_sub_right] using hr.lip.dist_le_mul x y
  have hz : (∫ x, g x ∂ga n) = 0 := by
    unfold g
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
    simp [m]
  have hi := pair_shift (lip_mem h hg) hz m
  have he : g + (fun _ => m) = f := by funext x; exact sub_add_cancel _ _
  rw [he,pair_sq _ f] at hi
  have hc : (∫ x, ‖f x‖^2 ∂ga n) ≤ n := by
    rw [← h.moment]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf) h.integ
    intro x
    have hl := hr.lip.dist_le_mul x 0
    simp only [hr.zero,NNReal.coe_one,one_mul,dist_zero_right] at hl
    exact pow_le_pow_left₀ (norm_nonneg _) hl 2
  refine ⟨m,g,rfl,fun _ => rfl,hg,fun x => ?_,hz,by linarith,by linarith [pair_nonneg (ga n) g]⟩
  simp [g,hr.even]

private theorem mix_mean (h : Law n) (m x : E n) :
    (∫ y, mix ρ (x,y) - m ∂ga n) = ρ • x - m := by
  have hv : Integrable (fun y : E n => sine ρ • y) (ga n) :=
    ((law_mem h).const_smul (sine ρ)).integrable (by norm_num)
  have hh : Integrable (fun y : E n => ρ • x + sine ρ • y) (ga n) :=
    (integrable_const _).add hv
  unfold mix
  dsimp only
  rw [integral_sub hh (integrable_const _),integral_add (integrable_const _) hv,
    integral_smul (sine ρ) (fun y => y),law_zero h]
  simp

theorem support_heat (h : Law n) (hl : LipschitzWith 1 f) (m x : E n)
    (hd : ∀ y, ⟪x,y-m⟫ ≤ ⟪x,f y⟫) (z : E n) :
    ⟪x,ρ • z - m⟫ ≤ ⟪x,heat ρ f z⟫ := by
  have hv : MemLp (fun y : E n => mix ρ (z,y) - m) 2 (ga n) :=
    ((memLp_const (ρ • z)).add ((law_mem h).const_smul (sine ρ))).sub (memLp_const m)
  have hi : Integrable (fun y => ⟪x,f (mix ρ (z,y))⟫) (ga n) := by
    apply ((mix_int h hl ρ z).norm.const_mul ‖x‖).mono'
    · exact (aestronglyMeasurable_const.inner (mix_int h hl ρ z).aestronglyMeasurable)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  unfold heat
  rw [← mix_mean h m z, ← integral_inner (hv.integrable (by norm_num)),
    ← integral_inner (mix_int h hl ρ z)]
  exact integral_mono (inner_int (memLp_const x) hv) hi (fun y => hd _)

#print axioms center_data
#print axioms support_heat
end BU.AuxP
