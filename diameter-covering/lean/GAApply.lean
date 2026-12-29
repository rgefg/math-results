import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
noncomputable section
open Real Metric Filter
namespace Piercing
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Cover (ε C : ℝ) (n : ℕ) : Prop :=
  ∀ S : Set (E n), Bornology.IsBounded S → diam S = 1 →
    ∃ k : ℕ, (k:ℝ) ≤ C ∧ ∃ Y : Fin k → E n,
    ∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2-ε

variable {n : ℕ} {ε C : ℝ} {S : Set (E n)}
theorem scale {D : ℝ} (hd : 0 < D) (hs : diam S = D) (hb : Bornology.IsBounded S)
    (hc : Cover ε C n) :
    ∃ P : Finset (E n), (P.card:ℝ) ≤ C ∧ ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ D*(1/2-ε) := by
  classical
  let f := fun x : E n => D⁻¹ • x
  have hdist (x y : E n) : dist (f x) (f y) = D⁻¹ * dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show f x - f y = D⁻¹ • (x-y) from (smul_sub _ _ _).symm,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  have hbound (x : E n) (hx : x ∈ f '' S) (y : E n) (hy : y ∈ f '' S) : dist x y ≤ 1 := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb',rfl⟩ := hy
    rw [hdist,inv_mul_le_iff₀ hd,mul_one,←hs]
    exact dist_le_diam_of_mem hb ha hb'
  have hb' : Bornology.IsBounded (f '' S) :=
    Metric.isBounded_iff.mpr ⟨1,fun x hx y hy => hbound x hx y hy⟩
  have h1 : diam (f '' S) = 1 := by
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_one hbound) ?_
    have hle : diam S ≤ D * diam (f '' S) := by
      apply diam_le_of_forall_dist_le (mul_nonneg hd.le diam_nonneg)
      intro a ha b hb
      have h := dist_le_diam_of_mem hb' (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
      rwa [hdist,inv_mul_le_iff₀ hd] at h
    apply le_of_mul_le_mul_left _ hd
    rwa [mul_one,←hs] at * 
  obtain ⟨k,hk,Y,hY⟩ := hc _ hb' h1
  refine ⟨Finset.univ.image (fun j => D • Y j),?_,?_⟩
  · refine le_trans ?_ hk
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin k)))
  intro x hx
  obtain ⟨j,hj⟩ := hY _ (Set.mem_image_of_mem f hx)
  refine ⟨D • Y j,Finset.mem_image_of_mem _ (Finset.mem_univ j),?_⟩
  have hf : f (D • Y j) = Y j := by
    rw [show f _ = D⁻¹ • (D • Y j) from rfl, smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  rwa [←hf,hdist,inv_mul_le_iff₀ hd] at hj

theorem cover_le {D : ℝ} (hd : 0 ≤ D) (he : 0 ≤ 1/2-ε) (hC : 1 ≤ C)
    (hc : Cover ε C n) (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∃ P : Finset (E n), (P.card:ℝ) ≤ C ∧ ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ D*(1/2-ε) := by
  have hb : Bornology.IsBounded S := Metric.isBounded_iff.mpr ⟨D,fun x hx y hy => hS x hx y hy⟩
  have hm := diam_le_of_forall_dist_le hd hS
  by_cases hp : 0 < diam S
  · obtain ⟨P,hp,h⟩ := scale hp rfl hb hc
    refine ⟨P,hp,?_⟩
    intro x hx
    obtain ⟨y,hy,hl⟩ := h _ hx
    exact ⟨y,hy,hl.trans (mul_le_mul_of_nonneg_right hm he)⟩
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · exact ⟨∅,by simp;linarith,by simp [h]⟩
  exact ⟨{y},by simpa using hC,fun x hx =>
    ⟨y,Finset.mem_singleton_self _,(dist_le_diam_of_mem hb hx hy).trans
      ((not_lt.mp hp).trans (mul_nonneg hd he))⟩⟩
end Piercing
