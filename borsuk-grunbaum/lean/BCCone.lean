import BCProp
import BALocalC

open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type} [Countable ι]
  {x : ι → E n} (P : Proposal x) {e : ι → ι → Prop}
set_option maxHeartbeats 400000

def Wins (x : ι → E n) (e : ι → ι → Prop) (S : Finset ι) (i : ι) :=
  {z : E n | ∀ j ∈ S, e i j → ⟪x j,z⟫ < ⟪x i,z⟫}

lemma wins_meas (x : ι → E n) (e : ι → ι → Prop) (S : Finset ι) (i : ι) :
    MeasurableSet (Wins x e S i) := by
  have h : Wins x e S i = ⋂ j, ⋂ _ : j ∈ S, ⋂ _ : e i j,
      {z : E n | ⟪x j,z⟫ < ⟪x i,z⟫} := by
    ext z
    simp [Wins]
  rw [h]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (mi measurable_const measurable_id) (mi measurable_const measurable_id)

lemma Proposal.lip (z w : E n) :
    ‖shift P.R P.m z - shift P.R P.m w‖ ≤ 2*‖z-w‖ := by
  have t := P.hR.lip.dist_le_mul z w
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at t
  have a : ‖sC • (P.R z - P.R w)‖ ≤ ‖z - w‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num [sC] : 0 ≤ sC)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num [sC])).trans t
  rw [shift,shift,add_sub_add_right_eq_sub,sub_sub_sub_comm,←smul_sub]
  exact (norm_sub_le _ _).trans (by linarith)

lemma Proposal.jump (z w : E n) (v : E n) (hv : ‖v‖ = 1) :
    ⟪v,shift P.R P.m z⟫ - ⟪v,shift P.R P.m w⟫ ≤ 2*‖z-w‖ := by
  rw [←inner_sub_right]
  exact (real_inner_le_norm _ _).trans (by rw [hv,one_mul];exact P.lip _ _)

lemma Proposal.maxlip (i : ι) (g : E n → ι) (hi : ‖x i‖ = 1) (h : ∀ z, ‖x (g z)‖ = 1)
    (hm : ∀ z w, ⟪x (g z),shift P.R P.m w⟫ ≤ ⟪x (g w),shift P.R P.m w⟫)
    (c : ℝ) : LipschitzWith 10 (fun z =>
      ⟪x (g z),shift P.R P.m z⟫ - ⟪x i,shift P.R P.m z⟫ - c) := by
  let F := fun z => ⟪x (g z),shift P.R P.m z⟫ - ⟪x i,shift P.R P.m z⟫ - c
  have hF (z w) : F z - F w ≤ 10*‖z-w‖ := by
    have h₁ := P.jump w z _ hi
    rw [norm_sub_rev] at h₁
    unfold F
    linarith only [h₁,P.jump z w _ (h z),hm z w,norm_nonneg (z-w)]
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  change dist (F z) (F w) ≤ _
  simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_ofNat]
  apply abs_le.mpr
  exact ⟨by have j := hF w z; rw [norm_sub_rev] at j; linarith only [j],hF z w⟩

lemma win_iso (x : ι → E n) (e : ι → ι → Prop) (S : Finset ι) (i : ι)
    (hi : ∀ j ∈ S, ¬e i j) : (1:ℝ) / (2*bC^n) ≤ (ga n).real (Wins x e S i) := by
  have h : Wins x e S i = Set.univ := Set.eq_univ_of_forall (fun _ j hj he => False.elim (hi j hj he))
  rw [h]
  have e0 : 1 ≤ bC^n := one_le_pow₀ (by norm_num [bC])
  simpa using (div_le_one_of_le₀ (show (1:ℝ) ≤ 2*bC^n by linarith) (show (0:ℝ) ≤ 2*bC^n by linarith))
#print axioms Proposal.maxlip
end BU
