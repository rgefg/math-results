import SABMBase
noncomputable section
open Set MeasureTheory Real Filter
namespace SL.Grid
variable {n : ℕ} {a b c d : F n} {t : ℝ}
set_option maxHeartbeats 650000

private theorem scalar {a b c d z : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : a < b) (hc : c < d)
    (hz : (1-t)*a+t*c < z ∧ z ≤ (1-t)*b+t*d) :
    ∃ x ∈ Ioc a b, ∃ y ∈ Ioc c d, (1-t)*x+t*y=z := by
  have h0 : 0 < 1-t := sub_pos.mpr ht'
  have hp : 0 < (1-t)*(b-a) + t*(d-c) :=
    add_pos (mul_pos h0 (sub_pos.mpr ha)) (mul_pos ht (sub_pos.mpr hc))
  let r := (z-((1-t)*a+t*c))/((1-t)*(b-a) + t*(d-c))
  have h1 : 0 < r := div_pos (sub_pos.mpr hz.1) hp
  have h2 : r ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hz.2])
  refine ⟨a+r*(b-a),⟨lt_add_of_pos_right _ (mul_pos h1 (sub_pos.mpr ha)),?_⟩,
    c+r*(d-c),⟨lt_add_of_pos_right _ (mul_pos h1 (sub_pos.mpr hc)),?_⟩,?_⟩
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr ha.le) h2]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hc.le) h2]
  · have h : r*((1-t)*(b-a) + t*(d-c)) = z-((1-t)*a+t*c) :=
      div_mul_cancel₀ _ hp.ne'
    linarith

theorem box_bound (ht : 0 < t) (ht' : t < 1)
    (ha : ∀ i, a i < b i) (hc : ∀ i, c i < d i) {C : Set (F n)} (hf : volume C ≠ ⊤)
    (hm : ∀ x ∈ box a b, ∀ y ∈ box c d, mix t x y ∈ C) :
    vol (box a b)^(1-t) * vol (box c d)^t ≤ vol C := by
  have h0 : 0 < 1-t := sub_pos.mpr ht'
  have he : box (mix t a c) (mix t b d) ⊆ C := by
    intro z hz
    have hl (i : Fin n) := scalar ht ht' (ha i) (hc i) (inbox.mp hz i)
    choose x hx y hy hxy using hl
    have hm' := hm x (inbox.mpr hx) y (inbox.mpr hy)
    rwa [show mix t x y = z from funext hxy] at hm'
  have h₁ : mix t a c ≤ mix t b d :=
    fun i => add_le_add (mul_le_mul_of_nonneg_left (ha i).le h0.le)
      (mul_le_mul_of_nonneg_left (hc i).le ht.le)
  have hp (i : Fin n) (_ : i ∈ Finset.univ) := sub_nonneg.mpr (ha i).le
  have hq (i : Fin n) (_ : i ∈ Finset.univ) := sub_nonneg.mpr (hc i).le
  have hab : a ≤ b := fun i => (ha i).le
  have hcd : c ≤ d := fun i => (hc i).le
  apply le_trans _ (show vol (box (mix t a c) (mix t b d)) ≤ vol C from measureReal_mono he hf)
  rw [vbox hab,vbox hcd,vbox h₁,← finset_prod_rpow _ _ hp,
      ← finset_prod_rpow _ _ hq,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    exact mul_nonneg (Real.rpow_nonneg (hp i hi) _) (Real.rpow_nonneg (hq i hi) _)
  · intro i hi
    exact (Real.geom_mean_le_arith_mean2_weighted h0.le ht.le (hp i hi) (hq i hi)
      (by ring)).trans_eq (by simp [mix]; ring)

end SL.Grid
