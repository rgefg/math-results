import BASplit
import BACenter
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} {f : E n → E n} {a b : ℝ}
set_option maxHeartbeats 600000

theorem xy_ok (i : Fin 5) : xx i ^ 2 + yy i ^ 2 ≤ 1 := by
  fin_cases i <;> norm_num [xx,yy]

def poly5 (f : E n → E n) :=
  ∑ i, cc i • lift₂ f (xx i) (yy i)

theorem pair_sum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type} [Fintype ι] {u : Ω → E n} {v : ι → Ω → E n}
    (hu : MemLp u 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    pair μ u (∑ i, v i) = ∑ i, pair μ u (v i) := by
  simp only [pair,Finset.sum_apply,inner_sum]
  exact integral_finset_sum _ (fun i _ => inner_int hu (hv i))

variable [IsProbabilityMeasure (ga n)]

theorem poly5_mem (h : Law n) (hf : LipschitzWith 1 f) :
    MemLp (poly5 f) 2 (ga₂ n) :=
  memLp_finset_sum' _ (fun i _ => (lift₂_mem h hf (xy_ok i)).const_smul (cc i))

theorem poly5_sq (h : Law n) (hf : LipschitzWith 1 f) :
    pair (ga₂ n) (poly5 f) (poly5 f) =
      (∑ i, ∑ j, cc i * cc j * covary f (xx i * xx j + yy i * yy j)) := by
  have hm : ∀ i, MemLp (cc i • lift₂ f (xx i) (yy i)) 2 (ga₂ n) :=
    fun i => (lift₂_mem h hf (xy_ok i)).const_smul (cc i)
  rw [show pair (ga₂ n) (poly5 f) (poly5 f) = _ from pair_sum (poly5_mem h hf) hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_comm,poly5,pair_sum (hm i) hm]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_mul_left,pair_mul_right,lift₂_pair h hf (xy_ok i) (xy_ok j),mul_assoc]

theorem poly5_even (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (z : E n × E n) : poly5 f (-z) = poly5 f z := by
  simp only [poly5,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lift₂_even h hf he (xy_ok i)]

theorem lin₂_mem (h : Law n) (a b : ℝ) : MemLp (lin₂ a b) 2 (ga₂ n) :=
  (((law_mem h).comp_measurePreserving (fst_m n)).const_smul a).add
    (((law_mem h).comp_measurePreserving (snd_m n)).const_smul b)

theorem lin₂_sq (h : Law n) (a b : ℝ) :
    pair (ga₂ n) (lin₂ a b) (lin₂ a b) = (a^2+b^2)*n := by
  let r := √(a^2+b^2)
  have hr : r^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  obtain ⟨x,y,hx,ha,hb⟩ := norm_pair _ _ hr.symm
  have he : lin₂ (n := n) a b = r • (vec n ∘ lin₂ x y) := by
    funext z
    simp only [Pi.smul_apply,Function.comp_apply,vec,id_eq,lin₂,smul_add,smul_smul,ha,hb]
  rw [he,pair_mul_left,pair_mul_right,map_pair (lin₂_m h hx) (law_mem h) (law_mem h),
    ← mul_assoc,← sq,hr,pair_sq]
  exact congrArg (fun t => (a^2+b^2)*t) h.moment

theorem lin₂_poly5 (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (a b : ℝ) : pair (ga₂ n) (lin₂ a b) (poly5 f) = 0 := by
  have hn : MeasurePreserving (fun z : E n × E n => -z) (ga₂ n) (ga₂ n) :=
    h.neg.prod h.neg
  have hi := inner_int (lin₂_mem h a b) (poly5_mem h hf)
  have hh := map_mean hn _ hi.aestronglyMeasurable
  have hx : ∀ z : E n × E n, lin₂ a b (-z) = -lin₂ a b z := by
    intro z
    simp only [lin₂,Prod.fst_neg,Prod.snd_neg,smul_neg,neg_add]
  simp only [poly5_even h hf he,hx,inner_neg_left] at hh
  rw [integral_neg] at hh
  unfold pair
  linarith

theorem lin₂_poly5_sq (h : Law n) (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (a b : ℝ) : pair (ga₂ n) (lin₂ a b + poly5 f) (lin₂ a b + poly5 f) =
      (a^2+b^2)*n + ∑ i, ∑ j, cc i * cc j * covary f (xx i * xx j + yy i * yy j) := by
  rw [pair_add_sq (lin₂_mem h _ _) (poly5_mem h hf),lin₂_sq h,poly5_sq h hf,lin₂_poly5 h hf he]
  ring

#print axioms lin₂_poly5_sq
end BU.AuxP
