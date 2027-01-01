import BASupport
import BAMarginal
import BACenter
import BBW
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU
open AuxP

theorem clip_model {n : ℕ} (hnpos : 0 < n) [IsProbabilityMeasure (ga n)] (h : Law n)
    {X : Set (E n)} {R : E n → E n} (hr : Reflect R)
    (hR : ∀ u, ∀ x ∈ X, |⟪u,x⟫| ≤ ⟪R u,x⟫) :
    ∃ (m : E n) (A : E n × E n → E n) (g : E n → E n),
      ‖m‖^2 ≤ n ∧ (∀ x ∈ X, 0 ≤ ⟪m,x⟫) ∧
      Continuous A ∧ MemLp A 2 (ga₂ n) ∧
      Continuous g ∧ MemLp g 2 (ga n) ∧
      (∫ u, g u ∂ga n) = 0 ∧
      (∀ v, (∫ u, A (u,v) ∂ga n) = g v) ∧
      (∫ u, ‖g u‖^2 ∂ga n) ≤ (n:ℝ) ∧
      (∫ z, ‖A z - (0.65:ℝ) • g z.1‖^2 ∂ga₂ n) ≤
        (n:ℝ) * (0.06729 + 0.14807 * (1 - ‖m‖^2/n)) ∧
      (∀ u v, ∀ x ∈ X, ⟪x,u - (0.116:ℝ) • R u + (0.116:ℝ) • m⟫ ≤
        ⟪x,A (u,v)⟫ + 0.86*⟪m,x⟫) ∧
      (∀ x, (∫ u, ⟪x,u - (0.116:ℝ) • R u + (0.116:ℝ) • m⟫ ∂ga n) = 0) ∧
      (∀ v : E n, Integrable (fun u => ‖u - (0.116:ℝ) • R u + ((0.116:ℝ) • m + v)‖^2) (ga n) ∧
        (∫ u, ‖u - (0.116:ℝ) • R u + ((0.116:ℝ) • m + v)‖^2 ∂ga n) ≤
          (n:ℝ) + (0.116:ℝ)^2 * ((n:ℝ)-‖m‖^2) + ‖v‖^2) := by
  obtain ⟨m,f,hm,hf,hl,hev,hz,hv,hmv⟩ := center_data h hr
  let T := (1:ℝ) • vec n - (0.116:ℝ) • f
  have hf2 := lip_mem h hl
  have hT2 : MemLp T 2 (ga n) :=
    ((law_mem h).const_smul _).sub (hf2.const_smul _)
  have hTz : (∫ x, T x ∂ga n) = 0 :=
    mean_lin (law_mem h) hf2 _ _ (law_zero h) hz
  have hTe : ∀ x, x - (0.116:ℝ) • R x + (0.116:ℝ) • m = T x := by
    intro x
    simp only [T,Pi.sub_apply,Pi.smul_apply,vec,id_eq,one_smul,hf,smul_sub]
    abel
  have hnn := hv.trans (sub_le_self _ (sq_nonneg _))
  refine ⟨m,cA f,cG f,hmv,?_,cA_cont h hl,cA_mem h hl,cG_cont h hl,cG_mem h hl,
    cG_mean h hl hz,cA_marginal h hl hz,cG_sq h hl hev hnn,
    cA_sq h hl hev hv hnpos (covary_bound h hl hev hz),?_,?_,?_⟩
  · intro x hx
    rw [hm,real_inner_comm,← integral_inner ((lip_mem h hr.lip).integrable (by norm_num))]
    apply integral_nonneg
    intro g
    change 0 ≤ ⟪x,R g⟫
    rw [real_inner_comm]
    exact (abs_nonneg _).trans (hR g x hx)
  · intro u v x hx
    have hd : ∀ y, ⟪x,y - m⟫ ≤ ⟪x,f y⟫ := by
      intro y
      rw [hf,inner_sub_right,inner_sub_right,real_inner_comm y,real_inner_comm (R y)]
      exact sub_le_sub_right ((le_abs_self _).trans (hR y x hx)) _
    rw [hTe]
    simpa only [T,Pi.sub_apply,Pi.smul_apply,vec,id_eq,one_smul]
      using cA_lower h hl m x hd u v
  · intro x
    simp_rw [hTe]
    rw [integral_inner (hT2.integrable (by norm_num)),hTz,inner_zero_right]
  · intro v
    have hTv : MemLp (T + (fun _ => v)) 2 (ga n) := hT2.add (memLp_const v)
    have eq : (fun g => g - (0.116:ℝ) • R g + ((0.116:ℝ) • m + v)) = T + (fun _ => v) := by
      funext g
      rw [← add_assoc,hTe]
      rfl
    have ee : (fun g => ‖g - (0.116:ℝ) • R g + ((0.116:ℝ) • m + v)‖^2) =
        (fun g => ‖(T + (fun _ => v) : E n → E n) g‖^2) := congrArg
          (fun F : E n → E n => fun g => ‖F g‖^2) eq
    rw [ee]
    refine ⟨(memLp_two_iff_integrable_sq_norm hTv.aestronglyMeasurable).mp hTv,?_⟩
    rw [← pair_sq,pair_shift hT2 hTz,pair_white h hf2 hev,one_pow,one_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) le_rfl

#print axioms clip_model
end BU
