import BUDef
import Mathlib.Analysis.InnerProductSpace.Projection
noncomputable section
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace BU
variable {n : ℕ}

/-- Project onto the dual cone, which contains X. -/
private def dualX (X : Set (E n)) := {p : E n | ∀ x ∈ X, 0 ≤ ⟪p,x⟫}

private theorem nearest_dual (X : Set (E n)) :
    ∃ P : E n → E n, ∀ g, P g ∈ dualX X ∧
      ∀ w ∈ dualX X, ⟪g - P g,w - P g⟫ ≤ 0 := by
  have h0 : (0 : E n) ∈ dualX X := fun x _ => by simp
  have hcl : IsClosed (dualX X) := by
    rw [show dualX X = ⋂ x ∈ X, {p : E n | 0 ≤ ⟪p,x⟫} by ext; simp [dualX]]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hco : Convex ℝ (dualX X) := by
    intro x hx y hy a b ha hb _ z hz
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))
  choose P hP hm using exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩ hcl.isComplete hco
  exact ⟨P, fun g => ⟨hP g, (norm_eq_iInf_iff_real_inner_le_zero hco (hP g)).mp (hm g)⟩⟩

private def flatX (Y : Set (E n)) : Submodule ℝ (E n) where
  carrier := {w | ∀ y ∈ Y, ⟪w,y⟫ = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro a b ha hb y hy
    rw [inner_add_left, ha y hy, hb y hy, add_zero]
  smul_mem' := by
    intro r a ha y hy
    rw [real_inner_smul_left, ha y hy, mul_zero]

private def faceMap (Y : Set (E n)) : E n →ₗ[ℝ] E n :=
  (flatX Y).subtype.comp (flatX Y).orthogonalProjection.toLinearMap

private def activeX (X : Set (E n)) (p : E n) := {y ∈ X | ⟪p,y⟫ = 0}

private theorem active_proj {X : Set (E n)} (hf : X.Finite) (g p : E n) (hp : p ∈ dualX X)
    (hm : ∀ w ∈ dualX X, ⟪g - p,w - p⟫ ≤ 0) : p = faceMap (activeX X p) g := by
  have hstep (d : E n) (hd : d ∈ flatX (activeX X p)) : ⟪g - p,d⟫ ≤ 0 := by
    have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ X, 0 ≤ ⟪p + t • d, y⟫ := by
      apply hf.eventually_all.mpr
      intro y hy
      rcases (hp y hy).eq_or_lt with e|h
      · exact Eventually.of_forall (fun t => by
          rw [inner_add_left, real_inner_smul_left, hd y ⟨hy,e.symm⟩, ← e, mul_zero, add_zero])
      · have hc : Continuous (fun t : ℝ => ⟪p + t • d,y⟫) := by fun_prop
        exact (hc.continuousAt.eventually (le_mem_nhds (by simpa using h)))
    have he' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,ht'⟩ := (he'.and (he.filter_mono nhdsWithin_le_nhds)).exists
    have h := hm (p + t • d) ht'
    rw [add_sub_cancel_left,real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h ht
  symm
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (K := flatX (activeX X p)) (fun y hy => hy.2)
  intro d hd
  have hn := hstep (-d) ((flatX _).neg_mem hd)
  rw [inner_neg_right] at hn
  exact le_antisymm (hstep d hd) (neg_nonpos.mp hn)

private theorem proj_reflect_bound {X : Set (E n)} (P : E n → E n)
    (hp : ∀ g, P g ∈ dualX X ∧ ∀ w ∈ dualX X, ⟪g - P g,w - P g⟫ ≤ 0)
    (g h : E n) : ‖(2:ℝ) • (P g - P h) - (g - h)‖ ≤ ‖g - h‖ := by
  have h1 := (hp g).2 _ (hp h).1
  have h2 := (hp h).2 _ (hp g).1
  rw [← neg_sub (P g) (P h), inner_neg_right, inner_sub_left] at h1
  rw [inner_sub_left] at h2
  have h3 : ‖P g - P h‖ ^ 2 ≤ ⟪P g - P h,g - h⟫ := by
    rw [← real_inner_self_eq_norm_sq, real_inner_comm _ (P g - P h), inner_sub_left,
      real_inner_comm (g - h), inner_sub_left]
    linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    real_inner_smul_left]
  linarith

private theorem proj_reflect_lip {X : Set (E n)} (P : E n → E n)
    (hp : ∀ g, P g ∈ dualX X ∧ ∀ w ∈ dualX X, ⟪g - P g,w - P g⟫ ≤ 0) :
    LipschitzWith 1 (fun g => P g + P (-g)) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have h1 := proj_reflect_bound P hp g h
  have h2 := proj_reflect_bound P hp (-g) (-h)
  rw [← neg_sub', norm_neg] at h2
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [show (2:ℝ) • (P g - P h) - (g - h) + ((2:ℝ) • (P (-g) - P (-h)) - -(g - h)) =
    (2:ℝ) • (P g + P (-g) - (P h + P (-h))) by simp only [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h3
  linarith

theorem cone_reflect {n : ℕ} (X : Set (E n)) (hf : X.Finite)
    (ha : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ ⟪x,y⟫) :
    ∃ R : E n → E n, Reflect R ∧ ∀ g, ∀ x ∈ X, |⟪g,x⟫| ≤ ⟪R g,x⟫ := by
  classical
  obtain ⟨P,hp⟩ := nearest_dual X
  have hP (g : E n) := active_proj hf g (P g) (hp g).1 (hp g).2
  have h0 : P 0 = 0 := (hP 0).trans (map_zero _)
  have hge (g : E n) (x : E n) (hx : x ∈ X) : ⟪g,x⟫ ≤ ⟪P g,x⟫ := by
    have hd : P g + x ∈ dualX X := by
      intro y hy
      rw [inner_add_left]
      exact add_nonneg ((hp g).1 y hy) (ha x hx y hy)
    have h := (hp g).2 _ hd
    rw [add_sub_cancel_left,inner_sub_left] at h
    exact sub_nonpos.mp h
  refine ⟨fun g => P g + P (-g), ⟨by simp [h0],fun x => by simp [add_comm],
    proj_reflect_lip P hp, ?_⟩, ?_⟩
  · let S := hf.powerset.image2 (fun Y Z => faceMap Y - faceMap Z) hf.powerset
    refine ⟨S.toFinset, fun g => ⟨faceMap (activeX X (P g)) - faceMap (activeX X (P (-g))), ?_, ?_⟩⟩
    · exact S.mem_toFinset.mpr ⟨_, fun _ h => h.1, _, fun _ h => h.1,rfl⟩
    · rw [LinearMap.sub_apply, ← hP g, sub_eq_add_neg, ← map_neg, ← hP (-g)]
  · intro g x hx
    rw [inner_add_left]
    have h := hge (-g) x hx
    rw [inner_neg_left] at h
    exact abs_le.mpr ⟨by linarith [(hp g).1 x hx], by linarith [hge g x hx, (hp (-g)).1 x hx]⟩
#print axioms cone_reflect
end BU
