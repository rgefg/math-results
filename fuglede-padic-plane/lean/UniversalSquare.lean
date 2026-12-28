import UniversalTSComplex
import UniversalUniformExponent
open scoped BigOperators
namespace UniversalFuglede

variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

abbrev SquareG := ZG p L × ZG p L
abbrev SquareIndex := ZMod (p*L)

def squareEmbY : V p →+ ZG p L := scaleHom (p^3) (p*L) (p^4*L) (by ring)
def squareProjY : ZG p L →+* V p := ZMod.castHom (show p^3∣p^4*L by use p*L;ring) _
def squareIndex : ZG p L →+* SquareIndex p L :=
  ZMod.castHom (show p*L∣p^4*L by use p^3;ring) _
def squareEmbed : G p L →+ SquareG p L where
  toFun x := (x.1,squareEmbY p L x.2)
  map_zero' := by simp
  map_add' x y := by simp

theorem squareEmbY_apply (y:V p) :
    squareEmbY p L y=(p*L:ℕ)*(y.val:ZG p L) := scale_apply _ _ _ _ _

theorem squareEmbY_inj : Function.Injective (squareEmbY p L) :=
  scale_inj _ _ _ _ (Nat.mul_pos (Fact.out:p.Prime).pos (NeZero.pos L))

theorem squareEmbed_inj : Function.Injective (squareEmbed p L) := by
  intro x y h
  have h1 := congrArg (fun z:SquareG p L=>z.1) h
  have h2 := congrArg (fun z:SquareG p L=>z.2) h
  exact Prod.ext h1 (squareEmbY_inj p L h2)

theorem squareIndex_embY (x:V p) : squareIndex p L (squareEmbY p L x)=0 := by
  rw [squareEmbY_apply,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

def squareLayerPt (t:SquareIndex p L) (x:G p L) : SquareG p L :=
  (x.1,squareEmbY p L x.2+(t.val:ZG p L))

@[simp] theorem squareIndex_layer (t:SquareIndex p L) (x:G p L) :
    squareIndex p L (squareLayerPt p L t x).2=t := by
  simp [squareLayerPt,map_add,squareIndex_embY]

theorem squareLayer_inj : Function.Injective (fun z:SquareIndex p L×G p L=>squareLayerPt p L z.1 z.2) := by
  intro ⟨t,x⟩ ⟨s,y⟩ h
  change squareLayerPt p L t x=squareLayerPt p L s y at h
  have H:=congrArg (fun z:SquareG p L=>squareIndex p L z.2) h
  simp only [squareIndex_layer] at H
  subst s
  have h1 : x.1=y.1 := congrArg (fun z:SquareG p L=>z.1) h
  have h2 : x.2=y.2 := squareEmbY_inj p L (add_right_cancel (congrArg Prod.snd h))
  exact Prod.ext rfl (Prod.ext h1 h2)

theorem squareLayer_bijective :
    Function.Bijective (fun z:SquareIndex p L×G p L=>squareLayerPt p L z.1 z.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨squareLayer_inj p L,by simp [Fintype.card_prod,ZMod.card];ring⟩

theorem squareLayer_zero (x:G p L) : squareLayerPt p L 0 x=squareEmbed p L x := by
  simp [squareLayerPt,squareEmbed]

theorem squareLayer_add (t:SquareIndex p L) (x y:G p L) :
    squareEmbed p L x+squareLayerPt p L t y=squareLayerPt p L t (x+y) := by
  apply Prod.ext
  · rfl
  · change squareEmbY p L x.2+(squareEmbY p L y.2+(t.val:ZG p L))=squareEmbY p L (x.2+y.2)+(t.val:ZG p L)
    rw [map_add,add_assoc]

theorem squareEmbed_mem_kernel (z:SquareG p L) (hz:squareIndex p L z.2=0) :
    ∃ x:G p L,squareEmbed p L x=z := by
  obtain ⟨⟨t,x⟩,h⟩:=(squareLayer_bijective p L).2 z
  change squareLayerPt p L t x=z at h
  have H:=congrArg (fun z:SquareG p L=>squareIndex p L z.2) h
  change squareIndex p L (squareLayerPt p L t x).2=squareIndex p L z.2 at H
  rw [squareIndex_layer,hz] at H
  subst t
  rw [squareLayer_zero] at h
  exact ⟨x,h⟩

noncomputable def squareSet (A:Finset (G p L)) : Finset (SquareG p L) := A.image (squareEmbed p L)
noncomputable def squareComp (C:Finset (G p L)) : Finset (SquareG p L) :=
  Finset.univ.biUnion (fun t:SquareIndex p L=>C.image (squareLayerPt p L t))

theorem squareComp_mem (C:Finset (G p L)) (v:SquareG p L) :
    v∈squareComp p L C ↔ ∃ t:SquareIndex p L,∃ c∈C,v=squareLayerPt p L t c := by
  classical
  simp only [squareComp,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨t,c,hc,h⟩;exact ⟨t,c,hc,h.symm⟩
  · rintro ⟨t,c,hc,h⟩;exact ⟨t,c,hc,h.symm⟩

def SquareTilePair (A C:Finset (SquareG p L)) : Prop :=
  Function.Bijective (fun x:(↑A:Set (SquareG p L))×(↑C:Set (SquareG p L))=>x.1.val+x.2.val)

theorem square_tile_lift (A C:Finset (G p L)) (h:TilePairG p L A C) :
    SquareTilePair p L (squareSet p L A) (squareComp p L C) := by
  classical
  constructor
  · intro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩ he
    change u+v=x+y at he
    rw [Finset.mem_coe,squareSet,Finset.mem_image] at hu hx
    rw [Finset.mem_coe,squareComp_mem] at hv hy
    obtain ⟨a,ha,rfl⟩:=hu
    obtain ⟨b,hb,rfl⟩:=hx
    obtain ⟨t,c,hc,rfl⟩:=hv
    obtain ⟨s,d,hd,rfl⟩:=hy
    rw [squareLayer_add,squareLayer_add] at he
    have H : (t,a+c)=(s,b+d) := squareLayer_inj p L he
    have hts:t=s:=congrArg Prod.fst H
    subst s
    have Hsum:a+c=b+d:=congrArg Prod.snd H
    have Hpair:((⟨a,ha⟩,⟨c,hc⟩):(↑A:Set (G p L))×(↑C:Set (G p L)))=(⟨b,hb⟩,⟨d,hd⟩):=h.1 Hsum
    have hab:a=b:=congrArg (fun z:(↑A:Set (G p L))×(↑C:Set (G p L))=>z.1.val) Hpair
    have hcd:c=d:=congrArg (fun z:(↑A:Set (G p L))×(↑C:Set (G p L))=>z.2.val) Hpair
    subst b;subst d;rfl
  · intro z
    obtain ⟨⟨t,u⟩,hz⟩:=(squareLayer_bijective p L).2 z
    obtain ⟨⟨⟨a,ha⟩,⟨c,hc⟩⟩,he⟩:=h.2 u
    refine ⟨(⟨squareEmbed p L a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩,
      ⟨squareLayerPt p L t c,(squareComp_mem p L C _).2 ⟨t,c,hc,rfl⟩⟩),?_⟩
    change squareEmbed p L a+squareLayerPt p L t c=z
    rw [squareLayer_add]
    change a+c=u at he
    rw [he]
    exact hz

theorem square_tile_restrict (A:Finset (G p L)) (C:Finset (SquareG p L))
    (h:SquareTilePair p L (squareSet p L A) C) :
    ∃ D:Finset (G p L),TilePairG p L A D := by
  classical
  let D:Finset (G p L):=Finset.univ.filter (fun d=>squareEmbed p L d∈C)
  have hD (d:G p L) : d∈D ↔ squareEmbed p L d∈C := by simp [D]
  use D
  constructor
  · intro ⟨⟨a,ha⟩,⟨c,hc⟩⟩ ⟨⟨b,hb⟩,⟨d,hd⟩⟩ he
    change a+c=b+d at he
    have he' : squareEmbed p L a+squareEmbed p L c=squareEmbed p L b+squareEmbed p L d := by rw [← map_add,← map_add,he]
    have H : ((⟨squareEmbed p L a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩,⟨squareEmbed p L c,(hD c).mp hc⟩):
       (↑(squareSet p L A):Set (SquareG p L))×(↑C:Set (SquareG p L)))=
       (⟨squareEmbed p L b,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,⟨squareEmbed p L d,(hD d).mp hd⟩):=h.1 he'
    have hab:a=b:=squareEmbed_inj p L (congrArg (fun z:(↑(squareSet p L A):Set (SquareG p L))×(↑C:Set (SquareG p L))=>z.1.val) H)
    have hcd:c=d:=squareEmbed_inj p L (congrArg (fun z:(↑(squareSet p L A):Set (SquareG p L))×(↑C:Set (SquareG p L))=>z.2.val) H)
    subst b;subst d;rfl
  · intro u
    obtain ⟨⟨⟨x,hx⟩,⟨c,hc⟩⟩,he⟩:=h.2 (squareEmbed p L u)
    change x+c=squareEmbed p L u at he
    rw [Finset.mem_coe,squareSet,Finset.mem_image] at hx
    obtain ⟨a,ha,rfl⟩:=hx
    have H:=congrArg (fun z:SquareG p L=>squareIndex p L z.2) he
    change squareIndex p L (squareEmbY p L a.2+c.2)=squareIndex p L (squareEmbY p L u.2) at H
    rw [map_add,squareIndex_embY,zero_add,squareIndex_embY] at H
    obtain ⟨d,rfl⟩:=squareEmbed_mem_kernel p L c H
    refine ⟨(⟨a,ha⟩,⟨d,(hD d).mpr hc⟩),?_⟩
    change a+d=u
    apply squareEmbed_inj p L
    rw [map_add,he]

#print axioms square_tile_lift
#print axioms square_tile_restrict
end UniversalFuglede
