import APadicPositive
open Set MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G P:Type} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup P] [TopologicalSpace P]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
def bounded (c:Char P) : P →ᵇ ℂ :=
 BoundedContinuousFunction.mkOfBound c.val 2 fun x y => by
  calc dist (c.val x) (c.val y) ≤ ‖c.val x‖ + ‖c.val y‖ := dist_le_norm_add_norm _ _
       _ = 2 := by rw [c.prop.2,c.prop.2];norm_num
abbrev boundedL2 (μ:Measure P) [IsFiniteMeasure μ] (c:Char P) : Lp ℂ 2 μ :=
 BoundedContinuousFunction.toLp (E:=ℂ) 2 μ ℂ (bounded c)
variable [CompactSpace G]
theorem lift_basis_by_map (f:G→P) (hf:Measurable f) (μ:Measure G) [IsFiniteMeasure μ]
 {J:Type} (b:HilbertBasis J ℂ (Lp ℂ 2 μ)) (χ:J→Char G) (hb:∀ j,b j=toL2 μ (χ j))
 (γ:J→Char P) (hγ:∀ j x,(γ j).val (f x)=(χ j).val x) :
 ∃ b':HilbertBasis J ℂ (Lp ℂ 2 (Measure.map f μ)), ∀ j,b' j=boundedL2 _ (γ j) := by
  classical
  let ν:=Measure.map f μ
  have mp:MeasurePreserving f μ ν:=⟨hf,rfl⟩
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ f mp
  have entry (j:J) : T (boundedL2 ν (γ j))=b j := by
    rw [hb];apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (boundedL2 ν (γ j)) mp
    have h2 := mp.quasiMeasurePreserving.ae (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (bounded (γ j)))
    have h3: (toL2 μ (χ j)) =ᵐ[μ] (χ j).val := (maps (χ j)).coeFn_toLp (p:=2) (𝕜:=ℂ) μ
    filter_upwards [h1,h2,h3] with x hx hy hz
    exact hx.trans (hy.trans ((hγ j x).trans hz.symm))
  have onto:Function.Surjective T := by
    have hle : Submodule.span ℂ (Set.range b) ≤ LinearMap.range T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩; exact ⟨_,entry i⟩
    have hc : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
    have hfull := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hle hc
    rw [b.dense_span] at hfull
    intro y; exact hfull (Submodule.mem_top : y∈(⊤:Submodule ℂ _))
  let e := LinearIsometryEquiv.ofSurjective T onto
  let B := HilbertBasis.ofRepr (e.trans b.repr)
  refine ⟨B,?_⟩;intro j;apply e.injective
  change e (e.symm (b.repr.symm (lp.single 2 j 1)))=T (boundedL2 ν (γ j))
  rw [e.apply_symm_apply,entry];rfl
#print axioms lift_basis_by_map
end
end AIndependent.Fug.Analysis
