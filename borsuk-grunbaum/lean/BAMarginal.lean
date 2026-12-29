import BAFields
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f : E n → E n} {a b t : ℝ} [IsProbabilityMeasure (ga n)]
set_option maxHeartbeats 800000

theorem lift₂_slice (h : Law n) (hf : LipschitzWith 1 f) (hab : a^2+b^2 ≤ 1) (v : E n) :
    Integrable (fun u => lift₂ f a b (u,v)) (ga n) := by
  obtain ⟨r,x,y,hr,hx,_,_,he⟩ := lift₂_heat f hab
  rw [he]
  apply (lip_mem h _).integrable (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro u z
  have hh := (heat_lip h hr hf).dist_le_mul (lin₂ x y (u,v)) (lin₂ x y (z,v))
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,lin₂,add_sub_add_right_eq_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs] at hh
  have hle : |x| ≤ 1 := by nlinarith [sq_abs x,sq_nonneg y]
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hle)

private def HasMean (u : E n → E n) (x : E n) :=
  Integrable u (ga n) ∧ (∫ z, u z ∂ga n) = x

private theorem HasMean.add {u v : E n → E n} {x y : E n}
    (hu : HasMean u x) (hv : HasMean v y) : HasMean (fun z => u z + v z) (x+y) :=
  ⟨hu.1.add hv.1, by rw [integral_add hu.1 hv.1,hu.2,hv.2]⟩

private theorem HasMean.sub {u v : E n → E n} {x y : E n}
    (hu : HasMean u x) (hv : HasMean v y) : HasMean (fun z => u z - v z) (x-y) :=
  ⟨hu.1.sub hv.1, by rw [integral_sub hu.1 hv.1,hu.2,hv.2]⟩

private theorem HasMean.scale {u : E n → E n} {x : E n}
    (hu : HasMean u x) (c : ℝ) : HasMean (fun z => c • u z) (c • x) :=
  ⟨hu.1.smul c, by rw [integral_smul,hu.2]⟩

theorem cA_marginal (h : Law n) (hf : LipschitzWith 1 f) (hz : (∫ u, f u ∂ga n) = 0)
    (v : E n) : (∫ u, cA f (u,v) ∂ga n) = cG f v := by
  have h1 : HasMean (fun u => lift₂ f 0.88 0.26 (u,v)) (heat 0.26 f v) :=
    ⟨lift₂_slice h hf uv₀ v,lift₂_marginal h hf uv₀ v⟩
  have h2 : HasMean (fun u => lift₂ f 0.70 (-0.69) (u,v)) (heat (-0.69) f v) :=
    ⟨lift₂_slice h hf uv₁ v,lift₂_marginal h hf uv₁ v⟩
  have h3 : HasMean f 0 := ⟨(lip_mem h hf).integrable (by norm_num),hz⟩
  have hu : HasMean (fun u : E n => u) 0 := ⟨(law_mem h).integrable (by norm_num),law_zero h⟩
  have hv : HasMean (fun _ => v) v := ⟨integrable_const _,by simp⟩
  have hr := (((hu.scale cX).add (hv.scale cY)).add ((h1.scale w₀).add (h2.scale w₁))).sub
    (h3.scale 0.116)
  have hl := hr.2
  rw [smul_zero,zero_add,smul_zero,sub_zero] at hl
  exact hl

theorem cG_mean (h : Law n) (hf : LipschitzWith 1 f) (hz : (∫ u, f u ∂ga n) = 0) :
    (∫ u, cG f u ∂ga n) = 0 := by
  have hp := lip_mem h (heat_lip h v₀ hf)
  have hq := lip_mem h (heat_lip h v₁ hf)
  have h1 := mean_lin hp hq w₀ (-w₁) ((heat_mean h v₀ (lip_mem h hf)).trans hz)
    ((heat_mean h v₁ (lip_mem h hf)).trans hz)
  rw [neg_smul,sub_neg_eq_add] at h1
  have h2 : MemLp (cH f) 2 (ga n) := (hp.const_smul w₀).add (hq.const_smul w₁)
  have h3 := mean_lin (law_mem h) h2 cY (-1) (law_zero h) h1
  rw [neg_smul,one_smul,sub_neg_eq_add] at h3
  exact h3

theorem heat_contract (h : Law n) (hf : LipschitzWith 1 f) (ht : t^2 ≤ 1) :
    pair (ga n) (heat t f) (heat t f) ≤ pair (ga n) f f := by
  have hu : (t^2)^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h1 := (lip_mem h hf).comp_measurePreserving (fst_m n)
  have h2 := (lip_mem h hf).comp_measurePreserving (mix_m h hu)
  have hc := pair_cauchy h1 h2 1 1
  rw [map_pair (fst_m n) (lip_mem h hf) (lip_mem h hf),
    map_pair (mix_m h hu) (lip_mem h hf) (lip_mem h hf)] at hc
  rw [heat_norm h ht hf,heat_pair h hu (lip_mem h hf) hf]
  linarith

theorem cG_sq (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ u, f (-u) = f u)
    (hv : pair (ga n) f f ≤ n) :
    (∫ u, ‖cG f u‖^2 ∂ga n) ≤ (n:ℝ) := by
  have hp := lip_mem h (heat_lip h v₀ hf)
  have hq := lip_mem h (heat_lip h v₁ hf)
  have hc := pair_cauchy hp hq 1 1
  have hk := (heat_contract h hf v₀).trans hv
  have hj := (heat_contract h hf v₁).trans hv
  have hi : MemLp (cH f) 2 (ga n) := (hp.const_smul w₀).add (hq.const_smul w₁)
  have hu : ∀ u, cH f (-u) = cH f u := by
    intro u
    simp only [cH,Pi.smul_apply,Pi.add_apply,heat_even h _ hf he]
  have ht : cG f = cY • vec n - (-1:ℝ) • cH f := by rw [neg_smul,one_smul,sub_neg_eq_add]; rfl
  have ha : cH f = w₀ • heat 0.26 f - (-w₁) • heat (-0.69) f := by rw [neg_smul,sub_neg_eq_add]; rfl
  rw [← pair_sq,ht,pair_white h hi hu,ha,pair_lin hp hq,cY,w₀,w₁]
  linarith [Nat.cast_nonneg (α := ℝ) n]

#print axioms cA_marginal
#print axioms cG_sq
end BU.AuxP
