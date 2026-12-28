import UniversalOrthoCard
open scoped BigOperators
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]
variable {n:ℕ} {J:Type*} [AddCommGroup J]

def productPair (phase:J→J→+ZMod n) (x:ZMod n×J) : (ZMod n×J)→+ZMod n where
  toFun f := x.1*f.1+phase x.2 f.2
  map_zero' := by simp
  map_add' f g := by simp only [Prod.fst_add,Prod.snd_add,mul_add,map_add];abel

theorem product_factor (χ:PrimChar n K) (phase:J→J→+ZMod n)
    (A:Finset (ZMod n)) (B:Finset J) (f:ZMod n×J) :
    pairedSum χ (productPair phase) (A.product B) f=
      cyclicCharSum χ A f.1*pairedSum χ phase B f.2 := by
  classical
  unfold pairedSum cyclicCharSum
  calc
    _ = ∑ x∈A,∑ y∈B,χ.eval (x*f.1+phase y f.2) := Finset.sum_product' A B (fun x y=>χ.eval (x*f.1+phase y f.2))
    _ = _ := by simp_rw [χ.map_add,← Finset.mul_sum,← Finset.sum_mul]

variable (p m:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem cyclic_char_nonempty_zero (χ:PrimChar (p^m) K) (A:Finset (ZMod (p^m))) (hA:A.Nonempty) :
    cyclicCharSum χ A 0≠0 := by
  rw [← cyclic_paired_sum,paired_zero_freq]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'

/-- A cyclic prime-power factor is characterized by a Fourier-orthogonal
family and a partition into exactly as many non-orthogonal colors. -/
theorem cyclic_ortho_coloring (χ:PrimChar (p^m) K) (A:Finset (ZMod (p^m))) :
    ∃ (C:Finset (ZMod (p^m))) (color:ZMod (p^m)→ZMod (p^m)),
      (∀ x,color x∈C) ∧
      (∀ x y,x≠y→color x=color y→cyclicCharSum χ A (x-y)≠0) ∧
      PairedOrtho χ cyclicPair A C := by
  classical
  let R (o:ℕ):Prop := ∃ f:ZMod (p^m),addOrderOf f=o ∧ cyclicCharSum χ A f=0
  have hR (f:ZMod (p^m)):R (addOrderOf f)↔cyclicCharSum χ A f=0 := by
    constructor
    · rintro ⟨g,hg,hz⟩
      exact (cyclic_zero_radial χ A g f hg).mp hz
    · intro hz;exact ⟨f,rfl,hz⟩
  obtain ⟨C,c,hc,hcolor,hclique⟩:=radial_clique_coloring p R m
  refine ⟨C,c,hc,?_,?_⟩
  · intro x y hxy he hz
    exact hcolor x y hxy he ((hR _).mpr hz)
  · intro x hx y hy hxy
    rw [cyclic_paired_sum]
    exact (hR _).mp (hclique x hx y hy hxy)

/-- Positive product-spectral boundary. The second factor may be any finite
additive group with an additive character pairing into the same cyclic modulus.
With ordinary pairings it applies to a cyclic p-power group times an arbitrary
number of cyclic factors. No product-form assumption on the given spectrum. -/
theorem cyclic_product_factors (χ:PrimChar (p^m) K)
    (phase:J→J→+ZMod (p^m)) (A:Finset (ZMod (p^m))) (B:Finset J)
    (hA:A.Nonempty) (hB:B.Nonempty) (S:Finset (ZMod (p^m)×J))
    (hS:PairedSpectrum χ (productPair phase) (A.product B) S) :
    (∃ C:Finset (ZMod (p^m)),PairedSpectrum χ cyclicPair A C) ∧
    (∃ D:Finset J,PairedSpectrum χ phase B D) := by
  classical
  obtain ⟨C,c,hc,hcolor,hC⟩:=cyclic_ortho_coloring p m χ A
  have hcA:=paired_ortho_card χ cyclicPair A C hA hC
  have hSCard:S.card=A.card*B.card:=hS.1.symm.trans (Finset.card_product A B)
  let U (t:ZMod (p^m)) := S.filter (fun z=>c z.1=t)
  let D (t:ZMod (p^m)) := (U t).image Prod.snd
  have hmem (t:ZMod (p^m)) (x:ZMod (p^m)×J) :
      x∈U t↔x∈S∧c x.1=t := by simp [U]
  have hcompat (t:ZMod (p^m)) (x y:ZMod (p^m)×J) (hx:x∈U t) (hy:y∈U t) (hxy:x≠y) :
      pairedSum χ phase B (x.2-y.2)=0 := by
    have hx':=(hmem t x).mp hx
    have hy':=(hmem t y).mp hy
    have hfirst:cyclicCharSum χ A (x.1-y.1)≠0 := by
      by_cases h:x.1=y.1
      · rw [h,sub_self];exact cyclic_char_nonempty_zero p m χ A hA
      · exact hcolor x.1 y.1 h (hx'.2.trans hy'.2.symm)
    have H:=hS.2 x hx'.1 y hy'.1 hxy
    rw [product_factor] at H
    change cyclicCharSum χ A (x.1-y.1)*pairedSum χ phase B (x.2-y.2)=0 at H
    exact (mul_eq_zero.mp H).resolve_left hfirst
  have hinj (t:ZMod (p^m)) : Set.InjOn Prod.snd (↑(U t):Set (ZMod (p^m)×J)) := by
    intro x hx y hy he
    by_contra hxy
    have H:=hcompat t x y hx hy hxy
    rw [he,sub_self,paired_zero_freq] at H
    exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne') H
  have hD (t:ZMod (p^m)):PairedOrtho χ phase B (D t) := by
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
    exact hcompat t u v hu hv (fun h=>hxy (congrArg Prod.snd h))
  have hDcard (t:ZMod (p^m)) : (D t).card=(U t).card := Finset.card_image_of_injOn (hinj t)
  have hUbound (t:ZMod (p^m)) : (U t).card≤B.card := by
    rw [← hDcard]
    exact paired_ortho_card χ phase B (D t) hB (hD t)
  have hsum:∑ t∈C,(U t).card=S.card := by
    unfold U
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have H : S.filter (fun z=>c z.1∈C)=S := Finset.filter_eq_self.mpr (fun x _=>hc x.1)
    rw [H]
  have hbound:S.card≤C.card*B.card := by
    rw [← hsum]
    calc
      _ ≤ ∑ _t∈C,B.card := Finset.sum_le_sum (fun t _=>hUbound t)
      _ = _ := by simp
  have hAB := Finset.card_pos.mpr hB
  have hAeq:A.card=C.card := by
    rw [hSCard] at hbound
    exact le_antisymm (Nat.le_of_mul_le_mul_right hbound hAB) hcA
  refine ⟨⟨C,hAeq,hC⟩,?_⟩
  have hpos:C.card>0 := hAeq ▸ Finset.card_pos.mpr hA
  have hsat:∃ t∈C,(U t).card=B.card := by
    by_contra! H
    have hlt (t:ZMod (p^m)) (ht:t∈C):(U t).card<B.card := lt_of_le_of_ne (hUbound t) (H t ht)
    have hh : S.card ≤ C.card*(B.card-1) := by
      rw [← hsum]
      calc
        _ ≤ ∑ _t∈C,(B.card-1) := Finset.sum_le_sum (fun t ht=>by have H:=hlt t ht;omega)
        _ = _ := by simp
    rw [hSCard,hAeq] at hh
    have Hlt : C.card*(B.card-1)<C.card*B.card := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    omega
  obtain ⟨t,ht,he⟩:=hsat
  refine ⟨D t,?_,hD t⟩
  rw [hDcard,he]

/-- Ordinary vector Fourier pairing with d coordinates. -/
def vectorPair (d:ℕ) (x:Fin d→ZMod (p^m)) : (Fin d→ZMod (p^m))→+ZMod (p^m) where
  toFun f := ∑ i,x i*f i
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- The exact ordinary complex-Fourier positive boundary for an arbitrary
prime and finite cyclic p-power first factor and any vector second factor. -/
theorem complex_cyclic_vector_product_factors (d:ℕ)
    (A:Finset (ZMod (p^m))) (B:Finset (Fin d→ZMod (p^m)))
    (hA:A.Nonempty) (hB:B.Nonempty) (S:Finset (ZMod (p^m)×(Fin d→ZMod (p^m))))
    (hS:PairedSpectrum (complexCharacter (p^m)) (productPair (vectorPair p m d)) (A.product B) S) :
    (∃ C:Finset (ZMod (p^m)),PairedSpectrum (complexCharacter (p^m)) cyclicPair A C) ∧
    (∃ D:Finset (Fin d→ZMod (p^m)),PairedSpectrum (complexCharacter (p^m)) (vectorPair p m d) B D) :=
  cyclic_product_factors p m (complexCharacter (p^m)) (vectorPair p m d) A B hA hB S hS

#print axioms cyclic_ortho_coloring
#print axioms cyclic_product_factors
#print axioms complex_cyclic_vector_product_factors
end UniversalFuglede
