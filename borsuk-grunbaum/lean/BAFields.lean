import BAEven
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f : E n → E n} {a b : ℝ}
set_option maxHeartbeats 800000

def w₀ : ℝ := 0.86*0.59
def w₁ : ℝ := 0.86*0.41
def cX : ℝ := 1-w₀*0.88-w₁*0.70
def cY : ℝ := -(w₀*0.26+w₁*(-0.69))

theorem uv₀ : (0.88:ℝ)^2+0.26^2 ≤ 1 := by norm_num
theorem uv₁ : (0.70:ℝ)^2+(-0.69)^2 ≤ 1 := by norm_num
theorem v₀ : (0.26:ℝ)^2 ≤ 1 := by norm_num
theorem v₁ : (-0.69:ℝ)^2 ≤ 1 := by norm_num

def cH (f : E n → E n) := w₀ • heat 0.26 f + w₁ • heat (-0.69) f
def cG (f : E n → E n) := cY • vec n + cH f
def cA (f : E n → E n) := lin₂ cX cY + (w₀ • lift₂ f 0.88 0.26 +
  w₁ • lift₂ f 0.70 (-0.69)) - (0.116:ℝ) • (f ∘ Prod.fst)

theorem linear_ok : (cX-0.65*cY)^2+cY^2 ≤ 0.06729 := by
  norm_num [cX,cY,w₀,w₁]

variable [IsProbabilityMeasure (ga n)]

theorem cG_mem (h : Law n) (hf : LipschitzWith 1 f) : MemLp (cG f) 2 (ga n) :=
  ((law_mem h).const_smul cY).add (((lip_mem h (heat_lip h v₀ hf)).const_smul w₀).add
    ((lip_mem h (heat_lip h v₁ hf)).const_smul w₁))

theorem cA_mem (h : Law n) (hf : LipschitzWith 1 f) : MemLp (cA f) 2 (ga₂ n) :=
  ((lin₂_mem h cX cY).add (((lift₂_mem h hf uv₀).const_smul w₀).add
    ((lift₂_mem h hf uv₁).const_smul w₁))).sub
      (((lip_mem h hf).comp_measurePreserving (fst_m n)).const_smul (0.116:ℝ))

theorem cG_cont (h : Law n) (hf : LipschitzWith 1 f) : Continuous (cG f) :=
  (continuous_id.const_smul cY).add (((heat_lip h v₀ hf).continuous.const_smul w₀).add
    ((heat_lip h v₁ hf).continuous.const_smul w₁))

theorem cA_cont (h : Law n) (hf : LipschitzWith 1 f) : Continuous (cA f) := by
  have hl : Continuous (lin₂ (n := n) cX cY) := by unfold lin₂; fun_prop
  exact (hl.add (((lift₂_cont h hf uv₀).const_smul w₀).add
    ((lift₂_cont h hf uv₁).const_smul w₁))).sub
      ((hf.continuous.comp continuous_fst).const_smul (0.116:ℝ))

theorem decompose (f : E n → E n) :
    (fun z => cA f z - (0.65:ℝ) • cG f z.1) = lin₂ (cX-0.65*cY) cY + poly5 f := by
  have he : lift₂ f 1 0 = f ∘ Prod.fst := by
    rw [lift₂_boundary f (by norm_num : (1:ℝ)^2+0^2=1)]
    funext z
    simp [lin₂]
  have hp : poly5 f =
      w₀ • lift₂ f 0.88 0.26 + w₁ • lift₂ f 0.70 (-0.69) + (-0.116:ℝ) • lift₂ f 1 0 +
      (-0.65*0.86*0.59:ℝ) • lift₂ f 0.26 0 + (-0.65*0.86*0.41:ℝ) • lift₂ f (-0.69) 0 := by
    simp [poly5,Fin.sum_univ_succ,cc,xx,yy,w₀,w₁,add_assoc]
  rw [hp,he,lift₂_fst,lift₂_fst]
  funext z
  simp only [cA,cG,cH,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,vec,id_eq,Function.comp_apply,
    lin₂,w₀,w₁]
  module

theorem cA_sq {m : E n} (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (hv : pair (ga n) f f ≤ (n:ℝ) - ‖m‖^2) (hnpos : 0 < n)
    (hw : (∑ i, ∑ j, cc i * cc j * covary f (xx i * xx j + yy i * yy j)) ≤
      0.14807 * pair (ga n) f f) :
    (∫ z, ‖cA f z - (0.65:ℝ) • cG f z.1‖^2 ∂ga₂ n) ≤
        (n:ℝ) * (0.06729 + 0.14807 * (1 - ‖m‖^2/n)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast hnpos
  change (∫ z, ‖(fun z => cA f z - (0.65:ℝ) • cG f z.1) z‖^2 ∂ga₂ n) ≤ _
  rw [decompose,← pair_sq,lin₂_poly5_sq h hf he]
  have hk := mul_le_mul_of_nonneg_right linear_ok hn.le
  have ht : (n:ℝ) * (0.06729 + 0.14807 * (1 - ‖m‖^2/n)) =
      0.06729*n + 0.14807*((n:ℝ)-‖m‖^2) := by field_simp
  rw [ht]
  exact add_le_add hk (hw.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))

#print axioms cA_sq
end BU.AuxP
