import DTop
open MeasureTheory Filter Set Topology Metric Module
open scoped RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Elliptic
set_option maxHeartbeats 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]


abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Realizable (n m : ℕ) : Prop :=
  ∃ (f : Rn n → Rn m) (d : ℝ), 0 < d ∧ ContinuousOn f (sphere (0 : Rn n) 1) ∧
    (∀ x : Rn n, ‖x‖ = 1 → f (-x) = f x) ∧
    (∀ x : Rn n, ‖x‖ = 1 → ∀ y : Rn n, ‖y‖ = 1 → dist (f x) (f y) ≤ d) ∧
    (∀ x : Rn n, ‖x‖ = 1 → ∀ y : Rn n, ‖y‖ = 1 → ⟪x,y⟫ = 0 → dist (f x) (f y) = d)

theorem Realizable.bound {n m : ℕ} (h : Realizable n m) :
    n * (n+1) ≤ 2*(m+1) := by
  obtain ⟨f,d,hp,hc,he,hb,ho⟩ := h
  simpa [Rn] using kalai f d hp hc he hb ho

theorem no_subquadratic (m : ℕ → ℕ) (h : ∀ᶠ n in atTop, Realizable n (m n)) :
    ¬ Tendsto (fun n : ℕ => (m n : ℝ)/(n : ℝ)^2) atTop (𝓝 0) := by
  intro hlim
  have he := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n,hn,hf,hl⟩ := ((eventually_ge_atTop 2).and (h.and he)).exists
  have lo : n^2 ≤ 2*m n := by
    have hp := hf.bound
    rw [Nat.mul_add, mul_one] at hp
    rw [pow_two]
    omega
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have lt := (div_lt_iff₀ (pow_pos pos 2)).mp hl
  have le : (n : ℝ)^2 ≤ 2*(m n:ℝ) := by exact_mod_cast lo
  linarith
#print axioms no_subquadratic

open Finset Real
namespace Upper
variable {n : ℕ}
abbrev J (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev A (n : ℕ) := Fin n ⊕ J n
abbrev Sym (n : ℕ) := EuclideanSpace ℝ (A n)

lemma triangle (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, f i i) + (∑ p : J n, 2*f p.val.1 p.val.2) = ∑ i, ∑ j, f i j := by
  have h : (∑ p : J n, f p.val.1 p.val.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    let S := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    rw [← sum_subtype (p:=fun p : Fin n × Fin n => p.1 < p.2) S (by simp [S]) (fun p => f p.1 p.2)]
    unfold S
    rw [sum_filter, Fintype.sum_prod_type]
  have h' : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf j i]
  have hd : (∑ i, f i i) = ∑ i, ∑ j, if i = j then f i j else 0 := by simp
  rw [← Finset.mul_sum,h,two_mul,hd]
  rw (config := {occs := .pos [2]}) [h']
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with a|a|a
  · simp [a,a.ne,not_lt.mpr a.le]
  · simp [a]
  · simp [a,a.ne',not_lt.mpr a.le]

lemma card (n : ℕ) : 2*Fintype.card (A n) = n*(n+1) := by
  have h := triangle (n:=n) (fun _ _ => 1) (by simp)
  simp [nsmul_eq_mul] at h
  have hs : n + Fintype.card (J n)*2 = n*n := by exact_mod_cast h
  rw [Fintype.card_sum,Fintype.card_fin,Nat.mul_add n n,Nat.mul_one]
  omega

def pack (x : Rn n) : Sym n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A n => ℝ)).symm
    (Sum.elim (fun i => x i*x i) fun p => √2 * (x p.val.1*x p.val.2))

def axis (n : ℕ) : Sym n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A n => ℝ)).symm
    (Sum.elim (fun _ => 1) fun _ => 0)

theorem packCont (n : ℕ) : Continuous (pack (n:=n)) := by
  apply Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A n => ℝ)).symm.continuous
  apply continuous_pi
  have h (i : Fin n) : Continuous (fun x : Rn n => x i) :=
    (EuclideanSpace.proj i).continuous
  rintro (i | p)
  · exact (h i).mul (h i)
  · exact continuous_const.mul ((h _).mul (h _))

lemma packNeg (x : Rn n) : pack (-x) = pack x := by
  unfold pack
  congr 1
  funext i
  cases i <;> simp [PiLp.neg_apply]

lemma axis_inner (x : Rn n) : ⟪axis n, pack x⟫ = ‖x‖^2 := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type,PiLp.norm_sq_eq_of_L2]
  change (∑ i : Fin n, ⟪(1:ℝ), x i*x i⟫) +
      (∑ p : J n, ⟪(0:ℝ), √2 * (x p.val.1*x p.val.2)⟫) = _
  simp [RCLike.inner_apply,Real.norm_eq_abs,sq_abs,pow_two]

lemma pack_inner (x y : Rn n) : ⟪pack x,pack y⟫ = ⟪x,y⟫^2 := by
  let f := fun i j => (x i*y i)*(x j*y j)
  have h := triangle f (by intro i j; unfold f; ring)
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  change (∑ i : Fin n, ⟪x i*x i, y i*y i⟫) +
      (∑ p : J n, ⟪√2 * (x p.val.1*x p.val.2), √2 * (y p.val.1*y p.val.2)⟫) = _
  have d (i : Fin n) : ⟪x i*x i, y i*y i⟫ = f i i := by simp [RCLike.inner_apply,f];ring
  have o (p : J n) :
      ⟪√2 * (x p.val.1*x p.val.2), √2 * (y p.val.1*y p.val.2)⟫ = 2*f p.val.1 p.val.2 := by
    simp [RCLike.inner_apply,f]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp_rw [d,o]
  rw [h,PiLp.inner_apply]
  simp only [f,← Finset.mul_sum,← Finset.sum_mul,RCLike.inner_apply,conj_trivial,pow_two]
  simp_rw [mul_comm (y _) (x _)]

theorem exact_dimension {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, Realizable n m ∧ 2*(m+1) = n*(n+1) := by
  let W := (Submodule.span ℝ {axis n})ᗮ
  have hnz : axis n ≠ 0 := by
    intro he
    have h : (axis n) (.inl (⟨0, by omega⟩ : Fin n)) = 0 := by rw [he];rfl
    exact one_ne_zero h
  refine ⟨finrank ℝ W,?_,?_⟩
  · let b : Rn n := EuclideanSpace.single (⟨0,by omega⟩ : Fin n) (1:ℝ)
    have hb : ‖b‖ = 1 := by simp [b]
    let L := (stdOrthonormalBasis ℝ W).repr
    let g (x : Rn n) := proj W pack (pack b) x
    have gcoe (x : Rn n) (hx : ‖x‖ = 1) : (g x : Sym n) = pack x - pack b := by
      apply coeProj
      rw [show W = (Submodule.span ℝ {axis n})ᗮ from rfl,
          Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
          axis_inner,axis_inner,hx,hb,sub_self]
    have he (x : Rn n) (hx : ‖x‖ = 1) (y : Rn n) (hy : ‖y‖ = 1) :
        dist (L (g x)) (L (g y)) ^ 2 = 2 - 2 * ⟪x,y⟫^2 := by
      rw [L.isometry.dist_eq]
      change dist (g x : Sym n) (g y : Sym n) ^ 2 = _
      rw [gcoe x hx,gcoe y hy,dist_sub_right,dist_eq_norm,norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (pack y),
        pack_inner,pack_inner,pack_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
        hx,hy]
      ring
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    refine ⟨fun x => L (g x),√2,by positivity,?_,?_,?_,?_⟩
    · exact (L.continuous.comp
        (W.orthogonalProjection.continuous.comp ((packCont n).sub continuous_const))).continuousOn
    · intro x _
      simp only [g,proj,packNeg]
    · intro x hx y hy
      nlinarith [he x hx y hy,Real.sqrt_nonneg 2,sq_nonneg ⟪x,y⟫]
    · intro x hx y hy hxy
      have hh := he x hx y hy
      rw [hxy] at hh
      nlinarith [Real.sqrt_nonneg 2,dist_nonneg (x:=L (g x)) (y:=L (g y))]
  · have h := (Submodule.span ℝ {axis n}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hnz] at h
    change 1 + finrank ℝ W = _ at h
    rw [Nat.add_comm,h]
    simpa [Sym] using card n

#print axioms exact_dimension
end Upper

theorem optimum {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {m : ℕ | Realizable n m} (n*(n+1)/2 - 1) := by
  obtain ⟨m,hm,e⟩ := Upper.exact_dimension hn
  refine ⟨?_,?_⟩
  · have h : n*(n+1)/2 - 1 = m := by omega
    rwa [h]
  · intro k hk
    have h := (show Realizable n k from hk).bound
    omega
#print axioms optimum
end Elliptic

namespace Elliptic
open Submodule
theorem projective_bound {n m : ℕ} (φ : Submodule ℝ (Rn n) → Rn m) (D : ℝ) (hd : 0 < D)
    (hc : ContinuousOn (fun x => φ (ℝ ∙ x)) (sphere (0 : Rn n) 1))
    (hb : ∀ x : Rn n, ‖x‖ = 1 → ∀ y : Rn n, ‖y‖ = 1 →
       dist (φ (ℝ ∙ x)) (φ (ℝ ∙ y)) ≤ D)
    (ho : ∀ x : Rn n, ‖x‖ = 1 → ∀ y : Rn n, ‖y‖ = 1 → ⟪x,y⟫ = 0 →
       dist (φ (ℝ ∙ x)) (φ (ℝ ∙ y)) = D) :
    n*(n+1) ≤ 2*(m+1) := by
  apply Realizable.bound
  refine ⟨fun x => φ (ℝ ∙ x),D,hd,hc,?_,hb,ho⟩
  intro x _
  apply congrArg φ
  apply le_antisymm
  · exact (span_singleton_le_iff_mem _ _).mpr ((ℝ ∙ x).neg_mem (mem_span_singleton_self x))
  · apply (span_singleton_le_iff_mem _ _).mpr
    simpa using (ℝ ∙ (-x)).neg_mem (mem_span_singleton_self (-x))
#print axioms projective_bound
end Elliptic
