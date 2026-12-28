import BActualZeroSector
open Set MeasureTheory AIndependent.Fug.Analysis
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {G D:Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup D]
def down (r:G→+D) (onto:Function.Surjective r) (c:Char G) (sec:zeroSec r c) : AddChar D ℂ := by
  classical
  choose t ht using onto
  have eq (x y:G) (q:r x=r y) : c.val x=c.val y := by simpa [oneChar] using constant_ratio r c oneChar sec q
  refine ⟨fun a=> c.val (t a),?_,?_⟩
  · change c.val (t 0)=1
    rw [eq (t 0) 0 ((ht 0).trans (map_zero r).symm)]
    exact congrArg (fun v:Additive Circle=>v.toMul.val) ((circleHom c).map_zero)
  · intro a b;change c.val (t (a+b))=c.val (t a)*c.val (t b);rw [eq (t (a+b)) (t a+t b) (by rw [ht,map_add,ht,ht]),c.prop.1]
theorem downVal (r:G→+D) (onto:Function.Surjective r) (c:Char G) (sec:zeroSec r c) (x:G) :
    down r onto c sec (r x)=c.val x := by
  classical
  change c.val (Classical.choose (onto (r x)))=c.val x
  simpa [oneChar] using constant_ratio r c oneChar sec (Classical.choose_spec (onto (r x)))
section Finite
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
theorem outerGram {J:Type} (r:G→+D) (hr:Measurable r) (onto:Function.Surjective r) (A:Finset D) (μ:Measure G)
    [μ.IsAddLeftInvariant] [IsFiniteMeasure μ] [IsProbabilityMeasure (restricted r A μ)]
    (b:HilbertBasis J ℂ (Lp ℂ 2 (restricted r A μ))) (φ:J→Char G) (hb:∀ j,b j=toL2 _ (φ j))
    {i j:J} (ij:i≠j) (hi:zeroSec r (φ i)) (hj:zeroSec r (φ j)) :
    ∑ a∈A,down r onto (φ j) hj a * conj (down r onto (φ i) hi a)=0 := by
  let ψ (a:D):=down r onto (φ j) hj a * conj (down r onto (φ i) hi a)
  have U (a:D):‖ψ a‖=1 := by
    obtain ⟨x,rfl⟩:=onto a
    simp [ψ,downVal,norm_mul,(φ j).prop.2,(φ i).prop.2]
  have ig : Integrable ψ (Measure.map r μ) := by
    exact (integrable_const (μ:=Measure.map r μ) (1:ℝ)).mono' (measurable_of_countable ψ).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun a=>(U a).le))
  have gram := b.orthonormal.inner_eq_zero ij
  rw [hb i,hb j] at gram
  change ⟪ContinuousMap.toLp 2 (restricted r A μ) ℂ (maps (φ i)),ContinuousMap.toLp 2 (restricted r A μ) ℂ (maps (φ j))⟫_ℂ=0 at gram
  rw [ContinuousMap.inner_toLp] at gram
  have lift (x:G) : (maps (φ j)) x * conj ((maps (φ i)) x) = ψ (r x) := by simp [ψ,downVal,maps]
  simp_rw [lift] at gram
  change (∫ x in r ⁻¹' (↑A:Set D),ψ (r x) ∂μ)=0 at gram
  rw [finite_cell_integral μ hr onto A ψ ig] at gram
  have size:=massEq r hr onto A μ 0
  have nz : (μ.real (r ⁻¹' {0}):ℂ)≠0 := by intro h;rw [h,zero_mul] at size;exact zero_ne_one size
  rw [Complex.real_smul] at gram
  exact (mul_eq_zero.mp gram).resolve_left nz
end Finite
#print axioms downVal
#print axioms outerGram
end BReverse
