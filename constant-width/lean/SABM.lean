import SABMOpen
noncomputable section
open MeasureTheory Real Filter
namespace SL
open Grid
theorem bm : BM := by
  intro n _ A B C ha hb hc _ _ _ _ _ t ht ht' hm
  let e : E n ≃L[ℝ] F n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hV {X : Set (E n)} (hx : IsCompact X) : vol (e '' X) = volume.real X := by
    have mp : MeasurePreserving e.symm := PiLp.volume_preserving_equiv_symm (Fin n)
    have he : e '' X = e.symm ⁻¹' X := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · exact fun hy => ⟨e.symm x,hy,e.apply_symm_apply x⟩
    rw [he,vol,measureReal_def,mp.measure_preimage hx.measurableSet.nullMeasurableSet]
    rfl
  rw [← hV ha,← hV hb,← hV hc]
  refine compact_bound (ha.image e.continuous) (hb.image e.continuous) (hc.image e.continuous)
    ht ht' ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,hm x hx y hy,by simp [mix]⟩
#print axioms bm
end SL
