import ACharFibres
open Set Submodule MeasureTheory Topology
open scoped BigOperators ENNReal
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G D J : Type} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] [AddCommGroup D] [Fintype J]
/-- In genuine L² for any measure supported on the selected digit cosets, an algebraic
finite Fourier basis spans every vertical sector, hence is complete. There is no
assumption of a Hilbert basis of the result and no tensor-product or Parseval axiom. -/
theorem sector_density (r:G →+ D) (onto:Function.Surjective r) (A:Set D)
    (μ:Measure G) [IsFiniteMeasure μ] [μ.WeaklyRegular] (support : ∀ᵐ x ∂μ, r x∈A)
    (sep : ∀ x y:G,x≠y → ∃ c:Char G,c.val x≠c.val y)
    (choose : Char r.ker → Char G) (hr : ∀ τ, res (choose τ) r.ker = τ)
    (b : Basis J ℂ (A→ℂ)) (φ:J→Char G)
    (hφ : ∀ (j:J) (x:G) (hx:r x∈A), (φ j).val x = b j ⟨r x,hx⟩) :
    (span ℂ (range (fun tj:Char r.ker×J => toL2 μ (times (choose tj.1) (φ tj.2))))).topologicalClosure=⊤ := by
  classical
  let W:=span ℂ (range (fun tj:Char r.ker×J => toL2 μ (times (choose tj.1) (φ tj.2))))
  apply top_unique
  rw [←l2_total μ sep]
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro _ ⟨c,rfl⟩
  let τ:=res c r.ker
  let d:=choose τ
  obtain ⟨q,hq⟩:=ratio_factors r onto c d (hr τ).symm
  let v : A→ℂ := fun i => q i.val
  let a : J→ℂ := fun j => b.repr v j
  let F : C(G,ℂ) := ∑ j:J, a j • (times d (φ j)).val
  have e (x:G) (hx:r x∈A) : c.val x = F x := by
    have E := congrFun (b.sum_repr v) (⟨r x,hx⟩ : A)
    change c.val x = (∑ j:J,a j • (times d (φ j)).val) x
    rw [hq x]
    change _ = (ContinuousMap.evalCLM ℂ x : C(G,ℂ) →L[ℂ] ℂ) (∑ j:J, a j • (times d (φ j)).val)
    rw [map_sum]
    simp only [map_smul]
    change _ = ∑ j:J,a j*(d.val x*(φ j).val x)
    simp_rw [hφ _ x hx,mul_left_comm _ (d.val x),← Finset.mul_sum]
    congr 1; simpa [Finset.sum_apply,Pi.smul_apply,a,v,smul_eq_mul] using E.symm
  have eqLp : toL2 μ c = ContinuousMap.toLp (E:=ℂ) 2 μ ℂ F := by
    apply Lp.ext
    filter_upwards [(maps c).coeFn_toLp (p:=2) (𝕜:=ℂ) μ,F.coeFn_toLp (p:=2) (𝕜:=ℂ) μ,support] with x h1 h2 hx
    exact h1.trans ((e x hx).trans h2.symm)
  rw [eqLp]; unfold F; rw [map_sum]
  apply W.sum_mem;intro j hj;rw [map_smul];apply W.smul_mem
  exact subset_span ⟨(τ,j),rfl⟩
#print axioms sector_density
end
end AIndependent.Fug.Analysis
