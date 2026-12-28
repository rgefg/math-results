import BLineVector
open Set MeasureTheory Submodule Finset
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
namespace BReverse
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {C:Type} [Fintype C] (I:C→Type) (w:∀ c,I c→H)
theorem bessel_saturation (k:ℕ) (hct:Fintype.card C≤k)
 (orth:∀ c,Orthonormal ℂ (w c)) (unit:∃x:H,‖x‖=1)
 (sat:∀x:H,(∑ c:C,∑' j:I c,‖⟪w c j,x⟫_ℂ‖^2)=(k:ℝ)*‖x‖^2) :
 Fintype.card C=k ∧ ∀ c:C,∃ b:HilbertBasis (I c) ℂ H,(⇑b)=w c := by
 classical
 let E (x:H) (c:C) := ∑' j:I c,‖⟪w c j,x⟫_ℂ‖^2
 have bnd (x:H) (c:C) : E x c≤‖x‖^2 := (orth c).tsum_inner_products_le x
 obtain ⟨x,hx⟩:=unit
 have total := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>bnd x c)
 change (∑ c:C,∑' j:I c,‖⟪w c j,x⟫_ℂ‖^2) ≤ _ at total
 rw [sat,hx] at total
 simp at total
 have ck:Fintype.card C=k:=le_antisymm hct (by exact_mod_cast total)
 refine ⟨ck,?_⟩
 have each (y:H) (c:C) : E y c=‖y‖^2 := by
   apply (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _=>bnd y i)).mp _ c (Finset.mem_univ _)
   change (∑ i:C,∑' j:I i,‖⟪w i j,y⟫_ℂ‖^2)=_
   rw [sat];simp [ck]
 intro c
 have span0:(Submodule.span ℂ (Set.range (w c)))ᗮ=⊥ := by
   apply le_antisymm _ bot_le;intro y hy
   have van (j:I c):⟪w c j,y⟫_ℂ=0 := (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨j,rfl⟩)
   have z:=each y c
   simp [E,van] at z
   exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])
 exact ⟨HilbertBasis.mkOfOrthogonalEqBot (orth c) span0,HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩
#print axioms bessel_saturation
end BReverse
