import ACharFibres
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Set MeasureTheory
open scoped BigOperators ComplexConjugate
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
variable [MeasurableSpace G] [BorelSpace G] [AddCommGroup D]
variable (μ:Measure G) [μ.IsAddLeftInvariant] (r:G→+D) (A:Set D)
private theorem pre_trans {k:G} (h:r k=0) :
    (fun x:G => k+x) ⁻¹' (r ⁻¹' A) = r ⁻¹' A := by
  ext x; simp [h]
theorem coset_translation {k:G} (hk:r k=0) (f:G→ℂ) :
    (∫ x in r ⁻¹' A,f (k+x) ∂μ) = ∫ x in r ⁻¹' A,f x ∂μ := by
  have h := (measurePreserving_add_left μ k).setIntegral_preimage_emb (MeasurableEquiv.addLeft k).measurableEmbedding f (r ⁻¹' A)
  rw [pre_trans r A hk] at h
  exact h
theorem different_sectors_orthogonal (c d:Char G) (ne:res c r.ker≠res d r.ker) :
    (∫ x in r ⁻¹' A,d.val x * conj (c.val x) ∂μ)=0 := by
  classical
  obtain ⟨z,hz⟩ : ∃ z:r.ker,c.val z ≠ d.val z := by
    by_contra! h;apply ne;apply Subtype.ext;apply ContinuousMap.ext;exact h
  let f := fun x:G => d.val x * conj (c.val x)
  have neq : f z ≠ 1 := by
    intro e;apply hz
    have h := congrArg (fun a:ℂ => a * c.val z) e
    change (d.val z*conj (c.val z))*c.val z=1*c.val z at h
    rw [mul_assoc,RCLike.conj_mul,c.prop.2] at h
    simpa using h.symm
  have e := coset_translation μ r A z.prop f
  have mult (x:G) : f (z+x)=f z*f x := by dsimp [f];rw [d.prop.1,c.prop.1,map_mul];ring
  simp_rw [mult] at e;rw [integral_const_mul] at e
  exact (mul_eq_zero.mp (show (f z-1)*(∫ x in r ⁻¹' A,f x ∂μ)=0 by rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr neq)
variable (onto:Function.Surjective r)
include onto in
theorem fiber_mass (a:D) : μ (r ⁻¹' {a}) = μ (r ⁻¹' {0}) := by
  obtain ⟨k,hk⟩ := onto a
  have e : (fun x:G => k+x) ⁻¹' (r ⁻¹' {a}) = r ⁻¹' {0} := by
    ext x;simp [hk]
  rw [←measure_preimage_add μ k (r ⁻¹' {a}),e]
variable [MeasurableSpace D] [MeasurableSingletonClass D]
theorem finite_cell_integral {r:G→+D} (hr:Measurable r) (onto:Function.Surjective r)
    (A:Finset D) (f:D→ℂ) (hf:Integrable f (Measure.map r μ)) :
    (∫ x in r ⁻¹' (↑A:Set D), f (r x) ∂μ) =
    (μ.real (r ⁻¹' {0})) • (∑ a∈A, f a) := by
  rw [←setIntegral_map A.measurableSet hf.aestronglyMeasurable hr.aemeasurable,integral_finset A f hf.integrableOn]
  simp only [measureReal_def,Measure.map_apply hr (measurableSet_singleton _),fiber_mass μ r onto]
  rw [Finset.smul_sum]
#print axioms finite_cell_integral
#print axioms different_sectors_orthogonal
end
end AIndependent.Fug.Analysis
