import BCProp
import BACone
import BAClip
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type}
set_option maxHeartbeats 800000

lemma make_prop [Fintype ι] [Nonempty ι] (hn : 0 < n)
    (x : ι → E n) (hx : ∀ i, ‖x i‖ = 1) (hp : ∀ i j, 0 ≤ ⟪x i,x j⟫) :
    Nonempty (Proposal x) := by
  obtain ⟨R,hR,hX⟩ := cone_reflect (Set.range x) (Set.finite_range _)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact hp i j)
  have H : AuxP.Law n := ⟨ga_int n,ga_moment n,ga_iso n,ga_rot n⟩
  obtain ⟨m,A,g,hm,hp',ac,ai,gc,gi,gz,ag,gs,hs,hmaj,hc,hcost⟩ := clip_model hn H hR hX
  have hn' : 0 < (n:ℝ) := by positivity
  let h := ‖m‖^2/n
  have h0 : 0 ≤ h := by unfold h; positivity
  have h1 : h ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using hm)
  have hh : (n:ℝ)*h = ‖m‖^2 := mul_div_cancel₀ _ hn'.ne'
  have hf : ∃ f : E n, ‖f‖ = 1 ∧ (∀ i, 0 ≤ ⟪f,x i⟫) ∧ (√(n:ℝ)*√h) • f = m := by
    rw [← sqrt_mul hn'.le,hh,Real.sqrt_sq (norm_nonneg m)]
    by_cases he : m = 0
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨x i,hx i,hp i,by simp [he]⟩
    · have hm0 := norm_pos_iff.mpr he
      refine ⟨‖m‖⁻¹ • m,?_,?_,?_⟩
      · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hm0.ne']
      · intro i
        rw [real_inner_smul_left]
        exact mul_nonneg (by positivity) (hp' _ ⟨i,rfl⟩)
      · rw [smul_smul,mul_inv_cancel₀ hm0.ne',one_smul]
  obtain ⟨f,hf,hfn,ef⟩ := hf
  refine ⟨⟨R,m,f,A,g,h,h0,h1,hR,hf,hfn,ac,ai,gc,gi,gz,ag,gs,hs,?_,hc,?_⟩⟩
  · intro u v i
    rw [mul_assoc βC,← real_inner_smul_left,ef]
    exact hmaj u v _ ⟨i,rfl⟩
  · intro v
    refine ⟨(hcost v).1, (hcost v).2.trans ?_⟩
    apply le_of_eq
    unfold sC
    linear_combination (0.116:ℝ)^2*hh
#print axioms make_prop
end BU
