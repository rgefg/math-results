import UniversalRadial
open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

def cyclicLow (m:ℕ) : ZMod (p^(m+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (by omega)) _
def cyclicHigh (m:ℕ) : ZMod (p^m) →+ ZMod (p^(m+1)) :=
  scaleHom (p^m) p (p^(m+1)) (by rw [pow_succ])
def cyclicJoin (m:ℕ) (t:ZMod p) (x:ZMod (p^m)) : ZMod (p^(m+1)) :=
  cyclicHigh p m x+(t.val:ZMod (p^(m+1)))

theorem cyclicHigh_apply (m:ℕ) (x:ZMod (p^m)) :
    cyclicHigh p m x=(p:ZMod (p^(m+1)))*(x.val:ZMod (p^(m+1))) := scale_apply _ _ _ _ _
theorem cyclicHigh_inj (m:ℕ) : Function.Injective (cyclicHigh p m) :=
  scale_inj _ _ _ _ (Fact.out:p.Prime).pos

theorem cyclicLow_join (m:ℕ) (t:ZMod p) (x:ZMod (p^m)) :
    cyclicLow p m (cyclicJoin p m t x)=t := by
  rw [cyclicJoin,map_add,cyclicHigh_apply,map_mul,map_natCast,ZMod.natCast_self,zero_mul,
    zero_add,map_natCast,ZMod.natCast_zmod_val]

theorem cyclicJoin_inj (m:ℕ) : Function.Injective
    (fun u:ZMod p×ZMod (p^m)=>cyclicJoin p m u.1 u.2) := by
  intro ⟨t,x⟩ ⟨s,y⟩ h
  change cyclicJoin p m t x=cyclicJoin p m s y at h
  have ht:=congrArg (cyclicLow p m) h
  rw [cyclicLow_join,cyclicLow_join] at ht
  subst s
  exact Prod.ext rfl (cyclicHigh_inj p m (add_right_cancel h))

noncomputable def cyclicJoinEquiv (m:ℕ) : (ZMod p×ZMod (p^m)) ≃ ZMod (p^(m+1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨cyclicJoin_inj p m,by simp [Fintype.card_prod,ZMod.card,pow_succ,Nat.mul_comm]⟩)

theorem cyclicJoin_same_order (m:ℕ) (t:ZMod p) (x y:ZMod (p^m)) :
    addOrderOf (cyclicJoin p m t x-cyclicJoin p m t y)=addOrderOf (x-y) := by
  have H:cyclicJoin p m t x-cyclicJoin p m t y=cyclicHigh p m (x-y) := by
    unfold cyclicJoin;rw [map_sub];abel
  rw [H,addOrderOf_injective _ (cyclicHigh_inj p m)]

theorem cyclic_order_of_low (m:ℕ) (z:ZMod (p^(m+1))) (hz:cyclicLow p m z≠0) :
    addOrderOf z=p^(m+1) := by
  have hp : p.Coprime z.val := by
    rw [(Fact.out:p.Prime).coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
    intro h;apply hz;apply ZMod.val_injective p
    rw [cyclicLow,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,h,ZMod.val_zero]
  have H:Nat.gcd (p^(m+1)) z.val=1 := (hp.pow_left _)
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.addOrderOf_coe (n0:=pow_ne_zero _ (Fact.out:p.Prime).ne_zero),H,Nat.div_one]

theorem cyclicJoin_cross_order (m:ℕ) (t s:ZMod p) (x y:ZMod (p^m)) (ht:t≠s) :
    addOrderOf (cyclicJoin p m t x-cyclicJoin p m s y)=p^(m+1) := by
  apply cyclic_order_of_low p m
  rw [map_sub,cyclicLow_join,cyclicLow_join]
  exact sub_ne_zero.mpr ht

/-- For any order-radial difference relation, a cyclic p-group has a
clique and a coloring into that clique, with no adjacency within any
color. This is the recursive join/union of its residue-class blocks. -/
theorem radial_clique_coloring (R:ℕ→Prop) (m:ℕ) :
    ∃ (C:Finset (ZMod (p^m))) (color:ZMod (p^m)→ZMod (p^m)),
      (∀ x,color x∈C) ∧
      (∀ x y,x≠y→color x=color y→¬R (addOrderOf (x-y))) ∧
      (∀ x∈C,∀ y∈C,x≠y→R (addOrderOf (x-y))) := by
  classical
  induction m with
  | zero =>
    letI : Subsingleton (ZMod (p^0)) := ⟨fun x y=>by
      apply ZMod.val_injective _
      have hx:=ZMod.val_lt x
      have hy:=ZMod.val_lt y
      simp only [pow_zero] at hx hy
      omega⟩
    refine ⟨{0},fun _=>0,fun _=>Finset.mem_singleton_self _,?_,?_⟩
    · intro x y hxy
      exact (hxy (Subsingleton.elim x y)).elim
    · intro x _ y _ hxy
      exact (hxy (Subsingleton.elim x y)).elim
  | succ m ih =>
    obtain ⟨C,c,hc,hcolor,hclique⟩:=ih
    let e := cyclicJoinEquiv p m
    have he (t:ZMod p) (x:ZMod (p^m)) : e (t,x)=cyclicJoin p m t x := rfl
    by_cases hR:R (p^(m+1))
    · -- A join of p mutually complete blocks.
      let D:Finset (ZMod (p^(m+1))) := (Finset.univ.product C).image e
      let col (z:ZMod (p^(m+1))) := e ((e.symm z).1,c (e.symm z).2)
      refine ⟨D,col,?_,?_,?_⟩
      · intro x
        apply Finset.mem_image.mpr
        exact ⟨((e.symm x).1,c (e.symm x).2),Finset.mem_product.mpr ⟨Finset.mem_univ _,hc _⟩,rfl⟩
      · intro x y hxy hcol
        obtain ⟨⟨t,a⟩,rfl⟩:=e.surjective x
        obtain ⟨⟨s,b⟩,rfl⟩:=e.surjective y
        have H : (t,c a)=(s,c b) := by
          apply e.injective
          simpa [col] using hcol
        have ht:t=s:=congrArg Prod.fst H
        subst s
        have hab:a≠b:=fun h=>hxy (congrArg (fun u=>e (t,u)) h)
        rw [he,he,cyclicJoin_same_order]
        exact hcolor a b hab (congrArg Prod.snd H)
      · intro x hx y hy hxy
        obtain ⟨⟨t,a⟩,ha,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨⟨s,b⟩,hb,rfl⟩:=Finset.mem_image.mp hy
        rw [he,he]
        by_cases ht:t=s
        · subst s
          rw [cyclicJoin_same_order]
          exact hclique a (Finset.mem_product.mp ha).2 b (Finset.mem_product.mp hb).2
            (fun h=>hxy (congrArg (fun u=>e (t,u)) h))
        · rw [cyclicJoin_cross_order p m t s a b ht]
          exact hR
    · -- A disjoint union of p blocks.
      let D:Finset (ZMod (p^(m+1))):= C.image (fun a=>e (0,a))
      let col (z:ZMod (p^(m+1))) := e (0,c (e.symm z).2)
      refine ⟨D,col,?_,?_,?_⟩
      · intro x
        exact Finset.mem_image.mpr ⟨c (e.symm x).2,hc _,rfl⟩
      · intro x y hxy hcol
        obtain ⟨⟨t,a⟩,rfl⟩:=e.surjective x
        obtain ⟨⟨s,b⟩,rfl⟩:=e.surjective y
        rw [he,he]
        by_cases ht:t=s
        · subst s
          rw [cyclicJoin_same_order]
          have H : ((0:ZMod p),c a)=((0:ZMod p),c b) := by
            apply e.injective
            simpa [col] using hcol
          exact hcolor a b (fun h=>hxy (congrArg (fun u=>e (t,u)) h)) (congrArg Prod.snd H)
        · rw [cyclicJoin_cross_order p m t s a b ht]
          exact hR
      · intro x hx y hy hxy
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
        rw [he,he,cyclicJoin_same_order]
        exact hclique a ha b hb (fun h=>hxy (congrArg (fun u=>e (0,u)) h))

#print axioms radial_clique_coloring
end UniversalFuglede
