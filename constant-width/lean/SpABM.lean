import SpAPanel
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Pointwise BigOperators Classical
noncomputable section
namespace SL
set_option maxHeartbeats 850000

theorem panelBM : SpBM := by
  intro bm n k hn hk c hc A _ s t hs ht
  let z := fun i => (s i,t i)
  by_cases h : ∀ i, z i ∈ panelRegion c A
  · have kk : (0:ℝ) < k := by exact_mod_cast hk
    let b := ∑ i, (k:ℝ)⁻¹ • z i
    have hb : b.1 ≤ 1+1/(n:ℝ)^2 := by
      simp only [b,z,Prod.fst_sum,Prod.smul_fst,smul_eq_mul]
      rw [← Finset.mul_sum,inv_mul_le_iff₀ kk]
      exact hs
    have hb' : b.2 ≤ 1/(n:ℝ)^2 := by
      simp only [b,z,Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
      rw [← Finset.mul_sum,inv_mul_le_iff₀ kk]
      exact ht
    have hp : ∀ i, 0 < volume.real (Panel c A (s i) (t i)) := h
    have hx := panel_log bm hn hc A
    have hw : ∑ _i : Fin k, (k:ℝ)⁻¹ = 1 := by simp [kk.ne']
    have hz : 0 < volume.real (panelSet c A b) :=
      hx.1.sum_mem (fun _ _ => (inv_pos.mpr kk).le) hw (fun i _ => h i)
    have hy := hx.le_map_sum (t:=Finset.univ)
      (fun _ _ => (inv_pos.mpr kk).le) hw (fun i _ => h i)
    change ∑ i, (k:ℝ)⁻¹ * log (volume.real (Panel c A (s i) (t i))) ≤
      log (volume.real (panelSet c A b)) at hy
    rw [← Finset.mul_sum,inv_mul_le_iff₀ kk] at hy
    have hu : volume.real (panelSet c A b) ≤
        volume.real (Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2)) :=
      measureReal_mono (panel_monotone hb hb') (panelCompact _ _ _ _).measure_lt_top.ne
    apply le_trans _ (pow_le_pow_left₀ hz.le hu k)
    rw [←Real.log_le_log_iff (Finset.prod_pos (fun i _ => hp i)) (pow_pos hz _),
      Real.log_prod _ _ (fun i _ => (hp i).ne'),Real.log_pow]
    exact hy
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have he : volume.real (Panel c A (s i) (t i)) = 0 :=
      le_antisymm (not_lt.mp hi) measureReal_nonneg
    rw [Finset.prod_eq_zero (mem_univ i) he]
    exact pow_nonneg measureReal_nonneg _

#print axioms panelBM
#print axioms panelCompact
end SL
