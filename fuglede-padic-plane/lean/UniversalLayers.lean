import UniversalDigits
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

abbrev ZG := ZMod (p^4*L)
abbrev G := ZG p L × V p
abbrev LayerId := ZMod L

def embL : U p →+ ZG p L := scaleHom (p^4) L (p^4*L) rfl
def projL : ZG p L →+* U p := ZMod.castHom (dvd_mul_right _ _) _
def layerIndex : ZG p L →+* LayerId L := ZMod.castHom (dvd_mul_left _ _) _
def embH (x:H p) : G p L := (embL p L x.1,x.2)
def projH (f:G p L) : H p := (projL p L f.1,f.2)
def liftUnit (a:U p) : ZG p L := a.val
def freqShift : LayerId L →+ ZG p L := scaleHom L (p^4) (p^4*L) (by ring)
def layerPt (l:LayerId L) (x:H p) : G p L := (embL p L x.1+(l.val:ZG p L),x.2)
def freqPt (t:LayerId L) (b:H p) : G p L := (liftUnit p L b.1+freqShift p L t,b.2)

theorem embL_apply (x:U p) : embL p L x = (L:ZG p L)*(x.val:ZG p L) := scale_apply _ _ _ _ _
theorem embL_inj : Function.Injective (embL p L) := scale_inj _ _ _ _ (NeZero.pos L)
theorem freqShift_inj : Function.Injective (freqShift p L) :=
  scale_inj _ _ _ _ (pow_pos (Fact.out:p.Prime).pos _)

@[simp] theorem layerIndex_embL (x:U p) : layerIndex p L (embL p L x)=0 := by
  rw [embL_apply,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
@[simp] theorem layerIndex_layerPt (l:LayerId L) (x:H p) : layerIndex p L (layerPt p L l x).1=l := by
  simp [layerPt,map_add,ZMod.natCast_zmod_val]
@[simp] theorem projL_liftUnit (x:U p) : projL p L (liftUnit p L x)=x := by
  unfold liftUnit; rw [map_natCast,ZMod.natCast_zmod_val]
@[simp] theorem projL_freqShift (t:LayerId L) : projL p L (freqShift p L t)=0 := by
  rw [freqShift,scale_apply,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
@[simp] theorem projH_freqPt (t:LayerId L) (b:H p) : projH p L (freqPt p L t b)=b := by
  cases b;simp [projH,freqPt,map_add]

theorem layerPt_inj : Function.Injective (fun z:LayerId L×H p=>layerPt p L z.1 z.2) := by
  intro ⟨l,x⟩ ⟨j,y⟩ h
  change layerPt p L l x=layerPt p L j y at h
  have hj := congrArg (fun z:G p L=>layerIndex p L z.1) h
  simp only [layerIndex_layerPt] at hj
  subst j
  have hx := congrArg Prod.fst h
  have hxy : x.1=y.1 := embL_inj p L (add_right_cancel hx)
  have hyy : x.2=y.2 := congrArg (fun z:G p L=>z.2) h
  exact Prod.ext rfl (Prod.ext hxy hyy)

theorem layerPt_bijective : Function.Bijective (fun z:LayerId L×H p=>layerPt p L z.1 z.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨layerPt_inj p L,by simp [Fintype.card_prod,ZMod.card];ring⟩
theorem freqPt_inj : Function.Injective (fun z:LayerId L×H p=>freqPt p L z.1 z.2) := by
  intro ⟨t,b⟩ ⟨s,c⟩ h
  change freqPt p L t b=freqPt p L s c at h
  have he:=congrArg (projH p L) h
  simp only [projH_freqPt] at he
  subst c
  have hs:=freqShift_inj p L (add_left_cancel (congrArg Prod.fst h))
  subst s
  rfl
theorem freqPt_bijective : Function.Bijective (fun z:LayerId L×H p=>freqPt p L z.1 z.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨freqPt_inj p L,by simp [Fintype.card_prod,ZMod.card];ring⟩

theorem freq_retrieval (f:G p L) : ∃ t:LayerId L,f=freqPt p L t (projH p L f) := by
  obtain ⟨⟨t,b⟩,h⟩:=(freqPt_bijective p L).2 f
  change freqPt p L t b=f at h
  use t
  rw [← h,projH_freqPt]

theorem embL_projL (x:ZG p L) : embL p L (projL p L x)=(L:ZG p L)*x := by
  rw [embL_apply]
  have h : (projL p L x).val=x.val%p^4 := by
    rw [projL,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [h,← Nat.cast_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change L*(x.val%p^4)%(p^4*L)=L*x.val%(p^4*L)
  have H (n:ℕ) : L*(n%p^4)%(p^4*L)=L*n%(p^4*L) := by
    rw [Nat.mul_comm (p^4) L,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact H x.val

theorem embL_mul (x:U p) (f:ZG p L) : embL p L x*f=embL p L (x*projL p L f) := by
  calc
    _ = (L:ZG p L)*((x.val:ZG p L)*f) := by rw [embL_apply];ring
    _ = embL p L (projL p L ((x.val:ZG p L)*f)) := (embL_projL p L _).symm
    _ = _ := by rw [map_mul,map_natCast,ZMod.natCast_zmod_val]

def upperG (k:P p) : ZG p L := embL p L (shiftU p k)
def phaseG (x f:G p L) : ZG p L :=
  x.1*f.1+(L:ZG p L)*(p:ZG p L)*(x.2.val:ZG p L)*(f.2.val:ZG p L)
theorem phaseG_layer (l:LayerId L) (x:H p) (f:G p L) :
    phaseG p L (layerPt p L l x) f =
      embL p L (phase p x (projH p L f))+(l.val:ZG p L)*f.1 := by
  unfold phaseG layerPt phase projH
  simp only [Prod.fst,Prod.snd]
  have H : (L:ZG p L)*(p:ZG p L)*(x.2.val:ZG p L)*(f.2.val:ZG p L)=
      embL p L ((p:U p)*liftVU p x.2*liftVU p f.2) := by
    calc
      _ = (L:ZG p L)*((p:ZG p L)*(x.2.val:ZG p L)*(f.2.val:ZG p L)) := by ring
      _ = embL p L (projL p L ((p:ZG p L)*(x.2.val:ZG p L)*(f.2.val:ZG p L))) := (embL_projL p L _).symm
      _ = _ := by simp only [map_mul,map_natCast,liftVU]
  rw [map_add,← embL_mul,H]
  ring

theorem embH_add (x y:H p) : embH p L (x+y)=embH p L x+embH p L y := by
  apply Prod.ext <;> simp [embH,map_add]
theorem layer_add (l:LayerId L) (x y:H p) :
    layerPt p L l (x+y)=layerPt p L l x+embH p L y := by
  apply Prod.ext
  · simp [layerPt,embH,map_add];ring
  · rfl
theorem projH_sub (x y:G p L) : projH p L (x-y)=projH p L x-projH p L y := by
  simp [projH,map_sub]

noncomputable def layerSet (T:LayerId L→Finset (H p)) : Finset (G p L) :=
  (Finset.univ.biUnion (fun l=> (T l).image (layerPt p L l)))
noncomputable def freqSet (B:Finset (H p)) : Finset (G p L) :=
  ((Finset.univ : Finset (LayerId L)) ×ˢ B).image (fun z:LayerId L×H p=>freqPt p L z.1 z.2)
noncomputable def embedSet (B:Finset (H p)) : Finset (G p L) := B.image (embH p L)

theorem layerSet_mem (T:LayerId L→Finset (H p)) (y:G p L) :
    y∈layerSet p L T ↔ ∃ l:LayerId L,∃ x∈T l,y=layerPt p L l x := by
  classical
  simp only [layerSet,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨l,x,hx,he⟩; exact ⟨l,x,hx,he.symm⟩
  · rintro ⟨l,x,hx,he⟩; exact ⟨l,x,hx,he.symm⟩

theorem freqSet_mem (B:Finset (H p)) (y:G p L) :
    y∈freqSet p L B ↔ ∃ t:LayerId L,∃ b∈B,y=freqPt p L t b := by
  classical
  simp only [freqSet,Finset.mem_image,Finset.mem_product,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨t,b⟩,hb,he⟩;exact ⟨t,b,hb,he.symm⟩
  · rintro ⟨t,b,hb,he⟩;exact ⟨(t,b),hb,he.symm⟩

theorem freqSet_card (B:Finset (H p)) : (freqSet p L B).card=L*B.card := by
  classical
  unfold freqSet
  rw [Finset.card_image_of_injective _ (freqPt_inj p L),Finset.card_product,Finset.card_univ,ZMod.card]

theorem layerSet_card (T:LayerId L→Finset (H p)) :
    (layerSet p L T).card=∑ l:LayerId L,(T l).card := by
  classical
  unfold layerSet
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    apply Finset.card_image_of_injective
    intro x y he
    have HH : (l,x)=(l,y) := layerPt_inj p L he
    exact congrArg Prod.snd HH
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro y hi hj
    obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hi
    obtain ⟨v,hv,hf⟩:=Finset.mem_image.mp hj
    have HH : (i,u)=(j,v) := layerPt_inj p L (he.trans hf.symm)
    exact hne (congrArg Prod.fst HH)

#print axioms layerPt_bijective
#print axioms freqPt_bijective
#print axioms phaseG_layer
#print axioms layerSet_card
end UniversalFuglede
