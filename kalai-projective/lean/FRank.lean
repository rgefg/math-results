import FEnd
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Module
open scoped RealInnerProductSpace
variable {κ : Type} [Fintype κ]

abbrev Eu (α : Type) := EuclideanSpace ℝ α
def vec {α : Type} (v : V α) : Eu α := (WithLp.equiv 2 (α → ℝ)).symm v
lemma vec_inner {α : Type} [Fintype α] (u v : V α) :
    ⟪vec u,vec v⟫ = dot u v := by
  rw [PiLp.inner_apply];apply sum_congr rfl;intro i _
  change v i * u i = u i * v i;ring
lemma vec_sq {α : Type} [Fintype α] (u : V α) :
    ‖vec u‖^2 = norm2 u := by
  rw [← real_inner_self_eq_norm_sq,vec_inner];simp [norm2,dot,sq]

lemma rank_frame (u : κ → Pv ι) :
    ∃ (k : ℕ) (a : Fin k → Pv ι), frame a ∧ mass a ≤ dn κ ∧
      ∀ i, ∑ j, (dot (a j) (u i))^2 = norm2 (u i) := by
  let Y := Submodule.span ℝ (Set.range fun i => vec (u i))
  let b := stdOrthonormalBasis ℝ Y
  let a := fun i => (WithLp.equiv 2 (Pair ι → ℝ)) ((b i).val)
  have he (i : Fin (finrank ℝ Y)) : vec (a i) = (b i).val := by simp [vec,a]
  have ho : Orthonormal ℝ (fun i => (b i).val) := by
    constructor
    · intro i;exact b.norm_eq_one i
    · intro i j h;exact b.orthonormal.2 h
  refine ⟨finrank ℝ Y,a,?_,?_,?_⟩
  · intro v
    have hk := ho.sum_inner_products_le (s:=univ) (vec v)
    have ht (i) : ‖⟪(b i).val,vec v⟫‖^2 = (dot (a i) v)^2 := by
      rw [← he,vec_inner,Real.norm_eq_abs,sq_abs]
    simp only [ht,vec_sq] at hk
    exact hk.trans (by linarith [norm2_nn v])
  · have hv (i) : norm2 (a i) = 1 := by
      rw [← vec_sq,he,← Submodule.coe_norm,b.norm_eq_one,one_pow]
    unfold mass;simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hi : finrank ℝ Y ≤ N κ := finrank_range_le_card (R:=ℝ) (fun i => vec (u i))
    unfold dn;exact_mod_cast hi
  · intro i
    let y : Y := ⟨vec (u i),Submodule.subset_span (Set.mem_range_self i)⟩
    have hi := b.sum_sq_norm_inner y
    have ht (j) : ‖⟪b j,y⟫‖^2 = (dot (a j) (u i))^2 := by
      rw [Submodule.coe_inner,← he];change ‖⟪vec (a j),vec (u i)⟫‖^2 = _
      rw [vec_inner,Real.norm_eq_abs,sq_abs]
    simp only [ht] at hi
    rw [hi,Submodule.coe_norm];exact vec_sq _

lemma Slack.notSmall (s : Slack ι κ) : ¬s.Small := by
  intro h
  obtain ⟨k,a,ha,hk,he⟩ := rank_frame (fun i => b2 (s.f i))
  apply s.obstruction h ha hk
  rw [s.global_ex,s.m2_eq]
  exact sum_congr rfl fun i _ => he i
#print axioms Slack.notSmall

