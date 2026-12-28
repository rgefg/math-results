import UniversalSquareFinal
open scoped BigOperators
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

abbrev ProductSquareG := SquareG p L × SquareG p L

def productPhase (x f:ProductSquareG p L) : ZG p L :=
  squarePhase p L x.1 f.1 + squarePhase p L x.2 f.2

def productCharSum (χ:PrimChar (p^4*L) K) (A:Finset (ProductSquareG p L)) (f:ProductSquareG p L) : K :=
  ∑ x∈A,χ.eval (productPhase p L x f)

def ProductSpectrum (χ:PrimChar (p^4*L) K) (A B:Finset (ProductSquareG p L)) : Prop :=
  A.card=B.card ∧ ∀ x∈B,∀ y∈B,x≠y→productCharSum p L χ A (x-y)=0

noncomputable def diagonalSpectrum : Finset (ProductSquareG p L) :=
  Finset.univ.image (fun z:SquareG p L=>(z,z))

theorem diag_inj : Function.Injective (fun z:SquareG p L=>(z,z)) := by
  intro a b h;exact congrArg Prod.fst h

theorem square_phase_add (x y f:SquareG p L) :
    squarePhase p L (x+y) f=squarePhase p L x f+squarePhase p L y f := by
  unfold squarePhase;simp only [Prod.fst_add,Prod.snd_add];ring

theorem square_full_sum_zero (χ:PrimChar (p^4*L) K) (f:SquareG p L) (hf:f≠0) :
    ∑ x:SquareG p L,χ.eval (squarePhase p L x f)=0 := by
  by_cases h:f.1=0
  · have h₂:f.2≠0 := by intro he;exact hf (Prod.ext h he)
    apply char_sum_zero_of_shift χ (fun x=>squarePhase p L x f) f.2 h₂ (Equiv.addRight (0,1))
    intro x
    change squarePhase p L (x+(0,1)) f = squarePhase p L x f+f.2
    rw [square_phase_add]
    simp [squarePhase]
  · apply char_sum_zero_of_shift χ (fun x=>squarePhase p L x f) f.1 h (Equiv.addRight (1,0))
    intro x
    change squarePhase p L (x+(1,0)) f = squarePhase p L x f+f.1
    rw [square_phase_add]
    simp [squarePhase]

theorem square_tile_card (A C:Finset (SquareG p L)) (h:SquareTilePair p L A C) :
    A.card*C.card=Fintype.card (SquareG p L) := by
  have H:=Fintype.card_congr (Equiv.ofBijective _ h)
  simpa [Fintype.card_prod,Fintype.card_coe] using H

theorem tiling_diag_sum (χ:PrimChar (p^4*L) K) (A C:Finset (SquareG p L))
    (ht:SquareTilePair p L A C) (f:SquareG p L) :
    productCharSum p L χ (A.product C) (f,f)=∑ g:SquareG p L,χ.eval (squarePhase p L g f) := by
  classical
  unfold productCharSum
  refine Finset.sum_bij (fun x _=>x.1+x.2) (fun _ _=>Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' := Finset.mem_product.mp ha
    have hb' := Finset.mem_product.mp hb
    have H:((⟨a.1,ha'.1⟩,⟨a.2,ha'.2⟩):(↑A:Set (SquareG p L))×(↑C:Set (SquareG p L)))=
      (⟨b.1,hb'.1⟩,⟨b.2,hb'.2⟩) := ht.1 hab
    exact Prod.ext (congrArg (fun z:(↑A:Set (SquareG p L))×(↑C:Set (SquareG p L))=>z.1.val) H)
      (congrArg (fun z:(↑A:Set (SquareG p L))×(↑C:Set (SquareG p L))=>z.2.val) H)
  · intro x _
    obtain ⟨⟨⟨a,ha⟩,⟨c,hc⟩⟩,he⟩:=ht.2 x
    exact ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,he⟩
  · intro x _
    unfold productPhase
    rw [square_phase_add]

/-- Finite diagonal characterization's forward direction (Somlai 2024):
an actual translational tiling produces a genuine orthogonal spectrum
of the Cartesian product by taking the full diagonal of the dual. -/
theorem tile_product_spectral (χ:PrimChar (p^4*L) K) (A C:Finset (SquareG p L))
    (ht:SquareTilePair p L A C) :
    ProductSpectrum p L χ (A.product C) (diagonalSpectrum p L) := by
  classical
  constructor
  · have hcard : (A.product C).card=A.card*C.card := Finset.card_product A C
    rw [hcard,square_tile_card p L A C ht]
    unfold diagonalSpectrum
    rw [Finset.card_image_of_injective _ (diag_inj p L),Finset.card_univ]
  · intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hy
    have huv:u-v≠0 := by
      intro h
      have he:=sub_eq_zero.mp h
      exact hxy (congrArg (fun z:SquareG p L=>(z,z)) he)
    change productCharSum p L χ (A.product C) (u-v,u-v)=0
    rw [tiling_diag_sum p L χ _ _ ht]
    exact square_full_sum_zero p L χ _ huv

/-- Actual counterexample to the product-spectrum implication for
every prime, with two two-dimensional finite digit factors, and
no additional hypotheses on the actual sets. -/
theorem universal_square_product_counterexample (p:ℕ) [Fact p.Prime] :
    ∃ A C:Finset (SquareG p (p^15)), A.Nonempty ∧ C.Nonempty ∧
      SquareTilePair p (p^15) A C ∧
      (∀ B:Finset (SquareG p (p^15)),¬SquareSpectrum p (p^15)
        (complexCharacter (p^4*p^15)) A B) ∧
      ProductSpectrum p (p^15) (complexCharacter (p^4*p^15))
        (A.product C) (diagonalSpectrum p (p^15)) := by
  letI : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
  obtain ⟨A,C,_,hA,ht,hs⟩:=universal_square_TS p
  have hC:C.Nonempty := by
    obtain ⟨⟨a,c⟩,_⟩:=ht.2 0
    exact ⟨c.val,c.property⟩
  exact ⟨A,C,hA,hC,ht,hs,tile_product_spectral p _ (complexCharacter (p^4*p^15)) A C ht⟩

#print axioms tile_product_spectral
#print axioms universal_square_product_counterexample
end UniversalFuglede
