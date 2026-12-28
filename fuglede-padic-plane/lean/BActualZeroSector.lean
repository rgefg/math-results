import BCellIntegrals
open Set MeasureTheory AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
variable [AddCommGroup D] [MeasurableSpace D] [MeasurableSingletonClass D] {J:Type}
abbrev restricted (r:G→+D) (A:Finset D) (μ:Measure G) := μ.restrict (r ⁻¹' (A:Set D))
theorem massEq (r:G→+D) (h:Measurable r) (onto:Function.Surjective r)
    (A:Finset D) (μ:Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
    (a:D) : (μ.real (r ⁻¹' {a}):ℂ)*(A.card:ℂ)=1 := by
  have eq:=finite_cell_integral μ h onto A (fun _=> (1:ℂ)) (integrable_const _)
  have h0 : μ.real (r ⁻¹' {a})=μ.real (r ⁻¹' {0}) := by unfold Measure.real;rw [fiber_mass μ r onto a]
  rw [h0]; simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at eq
  change (∫ _ :G,(1:ℂ) ∂(restricted r A μ))=_ at eq
  simpa [Complex.real_smul] using eq.symm
theorem zeroSectorCard (r:G→+D) (h:Measurable r) (hop:∀ S:Set D,IsOpen (r ⁻¹' S))
    (onto:Function.Surjective r) (A:Finset D) (na:A.Nonempty) (μ:Measure G)
    [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
    (b:HilbertBasis J ℂ (Lp ℂ 2 (restricted r A μ))) (φ:J→Char G) (hb:∀ j,b j=toL2 _ (φ j)) :
    Finite {j:J // zeroSec r (φ j)} ∧ Nat.card {j:J // zeroSec r (φ j)}=A.card := by
  classical
  obtain ⟨a,ha⟩:=na;obtain ⟨t,tt⟩:=onto a
  let c:=μ.real (r ⁻¹' {a})
  let δ:=ContinuousMap.toLp 2 (restricted r A μ) ℂ (delta r hop a)
  have size : (c:ℂ)*A.card=1:=massEq r h onto A μ a
  have nz : (c:ℂ)≠0 := by intro e;rw [e,zero_mul] at size;exact zero_ne_one size
  apply oneCellCount b δ {j|zeroSec r (φ j)} (c:ℂ) A.card nz size (innerDeltaSelf r hop μ A a ha)
  intro j
  rw [←inner_conj_symm (b j) δ]
  have e : ⟪δ,b j⟫_ℂ=∫ x in r ⁻¹' {a},(φ j).val x ∂μ := by
    rw [hb];exact innerDelta r hop μ A a ha _
  rw [e]
  by_cases sec:zeroSec r (φ j)
  · rw [Set.indicator_of_mem (show j∈{j|zeroSec r (φ j)} from sec),onSector r hop μ a t tt (φ j) sec]
    change (c:ℂ)*(φ j).val t * conj ((c:ℂ)*(φ j).val t)=(c:ℂ)^2
    rw [RCLike.mul_conj,norm_mul,(φ j).prop.2,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤c from ENNReal.toReal_nonneg)]
    try norm_cast
  · rw [Set.indicator_of_not_mem (show j∉{j|zeroSec r (φ j)} from sec),offSector r μ a (φ j) sec,zero_mul]
#print axioms zeroSectorCard
end BReverse
