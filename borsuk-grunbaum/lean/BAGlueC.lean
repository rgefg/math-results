import BAJacC
noncomputable section
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace BU.AuxT
variable {n : ℕ} {R : E n → E n}

def F (R : E n → E n) (v x : E n) := r • (x - sC • R x + v)
def G (R : E n → E n) (v x : E n) := F R v (-x)

theorem Fcont (hr : Reflect R) (v : E n) : Continuous (F R v) := by
  unfold F
  have := hr.lip.continuous
  fun_prop

theorem Femb (hr : Reflect R) (v : E n) : MeasurableEmbedding (F R v) := by
  apply (Fcont hr v).measurableEmbedding
  intro x y h
  have h1 := add_right_cancel (smul_right_injective (E n) rp.ne' h)
  have h2 : x-y = sC • (R x - R y) := by
    rw [smul_sub]
    calc
      _ = (x - sC • R x) - y + sC • R x := by abel
      _ = _ := by rw [h1]; abel
  have h3 := hr.lip.dist_le_mul x y
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at h3
  have h4 := congrArg norm h2
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ sC by norm_num [sC])] at h4
  unfold sC at h4
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [norm_nonneg (x-y)]

theorem Gemb (hr : Reflect R) (v : E n) : MeasurableEmbedding (G R v) :=
  (Femb hr v).comp (continuous_neg.measurableEmbedding neg_injective)

variable [IsProbabilityMeasure (ga n)]
private theorem combine (v : E n) (hr : Reflect R)
    (hi : Integrable (weight (F R v) (G R v)) (ga n))
    (D W : Set (E n)) (hm : MeasurableSet W) (hd : Disjoint D W)
    (h1 : (∫ x in D, weight (F R v) (G R v) x ∂ga n) ≤
      bC^n * ((ga n).real (F R v '' D) + (ga n).real (G R v '' D)))
    (h2 : (∫ x in W, weight (F R v) (G R v) x ∂ga n) ≤
      bC^n * ((ga n).real (F R v '' W) + (ga n).real (G R v '' W))) :
    (∫ x in D ∪ W, weight (F R v) (G R v) x ∂ga n) ≤
      bC^n * ((ga n).real (F R v '' (D ∪ W)) + (ga n).real (G R v '' (D ∪ W))) := by
  have hf := Femb hr v
  have hg := Gemb hr v
  rw [setIntegral_union hd hm hi.integrableOn hi.integrableOn, Set.image_union,Set.image_union,
    measureReal_union (Set.disjoint_image_of_injective hf.injective hd) (hf.measurableSet_image' hm),
    measureReal_union (Set.disjoint_image_of_injective hg.injective hd) (hg.measurableSet_image' hm)]
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem single (v : E n) (hr : Reflect R)
    (hi : Integrable (weight (F R v) (G R v)) (ga n))
    (D : Set (E n)) (hm : MeasurableSet D) (L : E n →ₗ[ℝ] E n) (hl : ∀ x ∈ D, R x = L x) :
    (∫ x in D, weight (F R v) (G R v) x ∂ga n) ≤
      bC^n * ((ga n).real (F R v '' D) + (ga n).real (G R v '' D)) := by
  rcases eq_or_lt_of_le (show 0 ≤ volume D from zero_le _) with h0|h
  · have hz : ga n D = 0 := (withDensity_absolutelyContinuous _ _ h0.symm)
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    exact mul_nonneg (pow_nonneg bp.le _) (add_nonneg measureReal_nonneg measureReal_nonneg)
  apply on_piece hm _ _ (Femb hr v) (Gemb hr v) hi (Jp L) (Jm L) (r • v) _ _
    (det_pair L (contract_piece hr hm h L hl))
  · intro x hx
    simp [F,hl x hx,Jp,smul_add]
  · intro x hx
    simp only [G,F,hr.even,hl x hx,Jm,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply]
    module

theorem piecewise (v : E n) (hr : Reflect R)
    (hi : Integrable (weight (F R v) (G R v)) (ga n))
    (D : Set (E n)) (hm : MeasurableSet D) :
    (∫ x in D, weight (F R v) (G R v) x ∂ga n) ≤
      bC^n * ((ga n).real (F R v '' D) + (ga n).real (G R v '' D)) := by
  classical
  obtain ⟨S,hS⟩ := hr.pieces
  have hsub : ∀ x ∈ D, ∃ L ∈ S, R x = L x := fun x _ => hS x
  clear hS
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have he : D = ∅ := Set.Subset.antisymm (fun x hx => by simpa using hsub x hx) (Set.empty_subset _)
    simp [he]
  | @insert L S _ ih =>
    let Q := {x | R x = L x}
    have hq : MeasurableSet Q := (isClosed_eq hr.lip.continuous L.continuous_of_finiteDimensional).measurableSet
    have hsub' : ∀ x ∈ D \ Q, ∃ T ∈ S, R x = T x := by
      intro x hx
      obtain ⟨T,hT,he⟩ := hsub x hx.1
      rcases Finset.mem_insert.mp hT with rfl|ht
      · exact (hx.2 he).elim
      exact ⟨T,ht,he⟩
    have he : D = (D \ Q) ∪ D ∩ Q := by ext; simp
    rw [he]
    apply combine v hr hi _ _ (hm.inter hq) _
      (ih _ (hm.diff hq) hsub') (single v hr hi _ (hm.inter hq) L (fun _ h => h.2))
    exact Set.disjoint_left.mpr (fun _ h h' => h.2 h'.2)

#print axioms piecewise
end BU.AuxT
