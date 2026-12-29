import BAFields
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f : E n → E n} {a b : ℝ} [IsProbabilityMeasure (ga n)]
set_option maxHeartbeats 800000

private theorem mix_center (h : Law n) (t : ℝ) (m x : E n) :
    (∫ y, mix t (x,y) - m ∂ga n) = t • x - m := by
  have hv : Integrable (fun y : E n => sine t • y) (ga n) :=
    ((law_mem h).const_smul (sine t)).integrable (by norm_num)
  have hh : Integrable (fun y : E n => t • x + sine t • y) (ga n) :=
    (integrable_const _).add hv
  unfold mix
  dsimp only
  rw [integral_sub hh (integrable_const _),integral_add (integrable_const _) hv,
    integral_smul (sine t) (fun y => y),law_zero h]
  simp

theorem heat_lower (h : Law n) (hl : LipschitzWith 1 f) (t : ℝ) (m x : E n)
    (hd : ∀ y, ⟪x,y-m⟫ ≤ ⟪x,f y⟫) (z : E n) :
    ⟪x,t • z - m⟫ ≤ ⟪x,heat t f z⟫ := by
  have hv : MemLp (fun y : E n => mix t (z,y) - m) 2 (ga n) :=
    ((memLp_const (t • z)).add ((law_mem h).const_smul (sine t))).sub (memLp_const m)
  have hi : Integrable (fun y => ⟪x,f (mix t (z,y))⟫) (ga n) := by
    apply ((mix_int h hl t z).norm.const_mul ‖x‖).mono'
    · exact (aestronglyMeasurable_const.inner (mix_int h hl t z).aestronglyMeasurable)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  unfold heat
  rw [← mix_center h t m z, ← integral_inner (hv.integrable (by norm_num)),
    ← integral_inner (mix_int h hl t z)]
  exact integral_mono (inner_int (memLp_const x) hv) hi (fun y => hd _)

theorem lift₂_lower (h : Law n) (hl : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1)
    (m x : E n) (hd : ∀ y, ⟪x,y-m⟫ ≤ ⟪x,f y⟫) (u v : E n) :
    ⟪x,a • u + b • v - m⟫ ≤ ⟪x,lift₂ f a b (u,v)⟫ := by
  obtain ⟨r,c,d,_,_,ha,hb,he⟩ := lift₂_heat f hab
  rw [he]
  simpa only [lin₂,smul_add,smul_smul,ha,hb,Function.comp_apply]
    using heat_lower h hl r m x hd (lin₂ c d (u,v))

theorem cA_lower (h : Law n) (hl : LipschitzWith 1 f) (m x : E n)
    (hd : ∀ y, ⟪x,y-m⟫ ≤ ⟪x,f y⟫) (u v : E n) :
    ⟪x,u - (0.116:ℝ) • f u⟫ ≤ ⟪x,cA f (u,v)⟫ + 0.86*⟪m,x⟫ := by
  have hi := lift₂_lower h hl uv₀ m x hd u v
  have hj := lift₂_lower h hl uv₁ m x hd u v
  simp only [cA,lin₂,cX,cY,w₀,w₁,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Function.comp_apply,
    inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm m x] at hi hj ⊢
  linarith

#print axioms cA_lower
end BU.AuxP
