import BOneCellCount
open Set MeasureTheory AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G D:Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
variable [AddCommGroup D] [MeasurableSpace D] [MeasurableSingletonClass D]
def oneChar : Char G := ⟨1,by intro x y;simp,by intro x;simp⟩
def zeroSec (r:G→+D) (c:Char G) := res c r.ker = res (oneChar : Char G) r.ker
def delta (r:G→+D) (hop:∀ S:Set D,IsOpen (r ⁻¹' S)) (a:D) : C(G,ℂ) := by
  classical
  refine ⟨fun x=>if r x=a then 1 else 0,continuous_def.mpr (fun s _=>hop {d | (if d=a then (1:ℂ) else 0)∈s})⟩
variable (r:G→+D) (hop:∀ S:Set D,IsOpen (r ⁻¹' S)) (μ:Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasure μ]
variable (A:Finset D)
theorem innerDelta (a:D) (ha:a∈A) (g:C(G,ℂ)) :
    ⟪ContinuousMap.toLp 2 (μ.restrict (r ⁻¹' (↑A:Set D))) ℂ (delta r hop a),ContinuousMap.toLp 2 (μ.restrict (r ⁻¹' (↑A:Set D))) ℂ g⟫_ℂ = ∫ x in r ⁻¹' {a},g x ∂μ := by
  classical
  rw [ContinuousMap.inner_toLp]
  have ed(x:G) : g x*conj (delta r hop a x)=(r ⁻¹' {a}).indicator g x := by
    by_cases h:r x=a <;> simp [delta,Set.indicator,h]
  simp_rw [ed];rw [integral_indicator (hop {a}).measurableSet,Measure.restrict_restrict_of_subset]
  intro x hx;change r x∈A;rw [show r x=a from hx];exact ha
theorem innerDeltaSelf (a:D) (ha:a∈A) :
    ⟪ContinuousMap.toLp 2 (μ.restrict (r ⁻¹' (↑A:Set D))) ℂ (delta r hop a),ContinuousMap.toLp 2 (μ.restrict (r ⁻¹' (↑A:Set D))) ℂ (delta r hop a)⟫_ℂ =
    (μ.real (r ⁻¹' {a}):ℂ) := by
  classical
  rw [innerDelta r hop μ A a ha]
  have h : ∀ᵐ x ∂μ.restrict (r ⁻¹' {a}),delta r hop a x=1 := by
    filter_upwards [ae_restrict_mem (μ:=μ) (hop {a}).measurableSet] with x hx
    exact if_pos (show r x=a from hx)
  rw [integral_congr_ae h];simp [Measure.real,measureReal_def]
theorem offSector (a:D) (c:Char G) (ne:¬zeroSec r c) :
    (∫ x in r ⁻¹' {a}, c.val x ∂μ)=0 := by
  have h:=different_sectors_orthogonal μ r {a} oneChar c (fun e=>ne e.symm)
  simpa [oneChar] using h
include hop in
theorem onSector (a:D) (t:G) (ta:r t=a) (c:Char G) (sec:zeroSec r c) :
    (∫ x in r ⁻¹' {a}, c.val x ∂μ) = (μ.real (r ⁻¹' {a}):ℂ)*c.val t := by
  have e : ∀ᵐ x ∂μ.restrict (r ⁻¹' {a}), c.val x=c.val t := by
    filter_upwards [ae_restrict_mem (μ:=μ) (hop {a}).measurableSet] with x hx
    have z := constant_ratio r c oneChar sec ((show r x=a from hx).trans ta.symm)
    simpa [oneChar] using z
  rw [integral_congr_ae e];simp [Measure.real,measureReal_def,Complex.real_smul]
#print axioms innerDeltaSelf
#print axioms onSector
#print axioms offSector
end BReverse
