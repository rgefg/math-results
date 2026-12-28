import ASectorDensity
import ADigitIntegrals
open Set Submodule MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G D J:Type} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup D]
variable [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype J]
private lemma same_inner (d c e :Char G) (x:G) :
 (times d e).val x * conj ((times d c).val x) = e.val x * conj (c.val x) := by
 change (d.val x*e.val x)*conj (d.val x*c.val x)=_
 rw [map_mul]
 calc d.val x*e.val x*(conj (d.val x)*conj (c.val x)) =
       (d.val x*conj (d.val x))*(e.val x*conj (c.val x)) := by ring
  _ = _ := by rw [RCLike.mul_conj,d.prop.2];norm_num
/-- Standard L² Fourier basis of a finite union of cosets. μ can be any Haar normalization
on a compact group with the selected set assigned measure one. -/
theorem finite_to_l2_basis (r:G→+D) (hr:Measurable r) (onto:Function.Surjective r)
 (A:Finset D) (μ:Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ]
 [IsProbabilityMeasure (μ.restrict (r ⁻¹' (↑A:Set D)))] [(μ.restrict (r ⁻¹' (↑A:Set D))).WeaklyRegular]
 (sep : ∀ x y:G,x≠y → ∃ c:Char G,c.val x≠c.val y)
 (choose : Char r.ker→Char G) (hchoose : ∀ τ,res (choose τ) r.ker=τ)
 (b:Basis J ℂ (A→ℂ)) (φ:J→Char G) (v:J→D→ℂ)
 (hφ:∀ j x,(φ j).val x = v j (r x)) (base:∀ j (a:A),b j a=v j a)
 (one:∀ j,v j 0=1)
 (gram:∀ j k:J,j≠k→ ∑ x∈A,v k x * conj (v j x)=0)
 (integr:∀ j k:J,Integrable (fun x => v k x * conj (v j x)) (Measure.map r μ)) :
 ∃ B : HilbertBasis (Char r.ker × J) ℂ (Lp ℂ 2 (μ.restrict (r ⁻¹' (↑A:Set D)))),
   (⇑B)= fun tj => toL2 _ (times (choose tj.1) (φ tj.2)) := by
 classical
 let ν := μ.restrict (r ⁻¹' (↑A:Set D))
 let ψ := fun tj:Char r.ker×J => times (choose tj.1) (φ tj.2)
 have support : ∀ᵐ x ∂ν,r x∈A := ae_restrict_mem (hr A.measurableSet)
 have dense := sector_density r onto (↑A) ν support sep choose hchoose b φ (fun j x h => (hφ j x).trans (base j ⟨r x,h⟩).symm)
 have orth : Orthonormal ℂ (fun i => toL2 ν (ψ i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [ContinuousMap.inner_toLp ν (maps (ψ i)) (maps (ψ j))]
  split_ifs with h
  · subst j
    have U (x:G) : maps (ψ i) x * conj (maps (ψ i) x) = 1 := by
      change (ψ i).val x * conj ((ψ i).val x) = 1; rw [RCLike.mul_conj,(ψ i).prop.2];norm_num
    simp_rw [U];simp [ν]
  · by_cases T : i.1=j.1
    · have ne : i.2≠j.2 := fun e => h (Prod.ext T e)
      change (∫ x in r ⁻¹' (↑A:Set D), (times (choose j.1) (φ j.2)).val x * conj ((times (choose i.1) (φ i.2)).val x) ∂μ)=0
      simp_rw [T, same_inner,hφ]
      rw [finite_cell_integral μ hr onto A (fun x=>v j.2 x*conj (v i.2 x)) (integr i.2 j.2),gram i.2 j.2 ne,smul_zero]
    · apply different_sectors_orthogonal μ r (↑A) (ψ i) (ψ j)
      have same (k : Char r.ker×J) : res (ψ k) r.ker = k.1 := by
        rw [← hchoose k.1]; apply Subtype.ext;apply ContinuousMap.ext;intro x
        change (choose k.1).val x * (φ k.2).val x=(choose k.1).val x
        rw [hφ,x.prop,one,mul_one]
      rw [same,same];exact T
 exact ⟨HilbertBasis.mk orth dense.ge,HilbertBasis.coe_mk _ _⟩
#print axioms finite_to_l2_basis
end
end AIndependent.Fug.Analysis
