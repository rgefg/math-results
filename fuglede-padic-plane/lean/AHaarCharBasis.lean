import ACompactCharacters
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace AIndependent.Fug.Analysis
noncomputable section
variable {G:Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalAddGroup G]
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
variable (μ:Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
private theorem unit_id (c:Char G) (x:G) : c.val x * conj (c.val x) = 1 := by
  rw [RCLike.mul_conj,c.prop.2];norm_num
theorem haar_orthonormal : Orthonormal ℂ (toL2 μ) := by
  classical
  rw [orthonormal_iff_ite]
  intro c d
  rw [ContinuousMap.inner_toLp μ (maps c) (maps d)]
  split_ifs with h
  · subst d
    change (∫ x, c.val x * conj (c.val x) ∂μ)=1
    simp_rw [unit_id]; simp
  · obtain ⟨z,hz⟩ : ∃ z:G,c.val z ≠ d.val z := by
      by_contra! hh; exact h (Subtype.ext (ContinuousMap.ext hh))
    let f : G→ℂ := fun x => d.val x * conj (c.val x)
    have neq : f z ≠ 1 := by
      intro e;apply hz
      have hh := congrArg (fun a:ℂ => a*c.val z) e
      dsimp [f] at hh
      rw [mul_assoc,mul_comm (conj (c.val z)) (c.val z),unit_id,mul_one,one_mul] at hh
      exact hh.symm
    have mul (x:G) : f (z+x)=f z*f x := by
      dsimp [f]; rw [d.prop.1,c.prop.1,map_mul];ring
    have e := integral_add_left_eq_self (μ:=μ) f z
    simp_rw [mul] at e
    rw [integral_const_mul] at e
    change (∫ x, f x ∂μ)=0
    exact (mul_eq_zero.mp (show (f z-1)*(∫ x,f x ∂μ)=0 by rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr neq)
variable [μ.WeaklyRegular]
theorem complete_basis_as_characters (sep : ∀ x y:G,x≠y → ∃ c:Char G, c.val x≠c.val y) :
    ∃ B : HilbertBasis (Char G) ℂ (Lp ℂ 2 μ), (⇑B) = toL2 μ := by
  let h := haar_orthonormal μ
  have ht : ⊤≤(Submodule.span ℂ (Set.range (toL2 μ))).topologicalClosure := (l2_total μ sep).ge
  exact ⟨HilbertBasis.mk h ht,HilbertBasis.coe_mk _ _⟩
#print axioms complete_basis_as_characters
end
end AIndependent.Fug.Analysis
