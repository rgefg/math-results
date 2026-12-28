import ARectSeparate
open Set MeasureTheory Submodule BReverse
open scoped InnerProductSpace
namespace AIndependent.Fug.Analysis
noncomputable section
variable {E F :Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
private theorem closed_from_basis {J:Type} (b:HilbertBasis J ℂ E) (L:E→L[ℂ]F)
 (W:Submodule ℂ F) (CW:IsClosed (W:Set F)) (cells:∀j,L (b j)∈W) (x:E):L x∈W:=by
 let K:=W.comap L.toLinearMap
 have closed:IsClosed (K:Set E):=CW.preimage L.continuous
 have S:Submodule.span ℂ (Set.range b) ≤ K := by
   apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩;exact cells j
 have inc:=(Submodule.span ℂ (Set.range b)).topologicalClosure_minimal S closed
 rw [b.dense_span] at inc
 exact inc (Submodule.mem_top : x∈(⊤:Submodule ℂ E))
variable {G H:Type} [MeasurableSpace G] [MeasurableSpace H] {μ:Measure G} {ν:Measure H}
 [IsFiniteMeasure μ] [IsFiniteMeasure ν]
theorem product_hilbert {J K:Type} (b:HilbertBasis J ℂ (Lp ℂ 2 μ)) (c:HilbertBasis K ℂ (Lp ℂ 2 ν)) :
 ∃ B:HilbertBasis (J×K) ℂ (Lp ℂ 2 (μ.prod ν)),∀ z,B z=tensor (b z.1) (c z.2) := by
 classical
 let E:=Lp ℂ 2 (μ.prod ν)
 let v: J×K → E:=fun z=>tensor (b z.1) (c z.2)
 let S:=Submodule.span ℂ (Set.range v)
 let W:=S.topologicalClosure
 have cl:IsClosed (W:Set E):=S.isClosed_topologicalClosure
 have cells (i:J) (j:K) : tensor (b i) (c j)∈W := S.le_topologicalClosure (Submodule.subset_span ⟨(i,j),rfl⟩)
 have row (i:J) (g:Lp ℂ 2 ν):tensor (b i) g∈W:=closed_from_basis c (tensorRight (b i)) W cl (cells i) g
 have all (f:Lp ℂ 2 μ) (g:Lp ℂ 2 ν):tensor f g∈W:=closed_from_basis b (tensorLeft g) W cl (fun i=>row i g) f
 have bot:Wᗮ=⊥:=by
   apply eq_bot_iff.mpr
   intro z hz;change z=0
   apply rectangle_sep z;intro s hs t ht
   rw [← L2.inner_indicatorConstLp_one (hs.prod ht) (measure_ne_top _ _),←indicator_tensor s t hs ht]
   exact hz _ (all _ _)
 have full: W=⊤:=Submodule.orthogonal_eq_bot_iff.mp bot
 have orth:Orthonormal ℂ v:=by
   rw [orthonormal_iff_ite];rintro ⟨i,j⟩ ⟨k,l⟩
   change ⟪tensor (b i) (c j),tensor (b k) (c l)⟫_ℂ = _
   rw [tensor_inner,(orthonormal_iff_ite.mp b.orthonormal),(orthonormal_iff_ite.mp c.orthonormal)]
   by_cases e:i=k <;> by_cases e':j=l <;> simp [Prod.ext_iff,e,e']
 exact ⟨HilbertBasis.mk orth full.ge,fun i=>congrFun (HilbertBasis.coe_mk _ _) i⟩
#print axioms product_hilbert
end
end AIndependent.Fug.Analysis
