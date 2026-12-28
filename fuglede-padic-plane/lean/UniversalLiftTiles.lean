import UniversalAllComplements
import UniversalLayers

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

noncomputable def countG (A:Finset (G p L)) (f:G p L) (t:ZG p L) : ℕ :=
  (A.filter (fun x=>phaseG p L x f=t)).card
def CycloZeroG (A:Finset (G p L)) (f:G p L) : Prop :=
  ∀ t:ZG p L, ∀ k:P p,countG p L A f t=countG p L A f (t+upperG p L k)
def TilePairG (A B:Finset (G p L)) : Prop :=
  Function.Bijective (fun x:(↑A:Set (G p L))×(↑B:Set (G p L))=>x.1.val+x.2.val)
def SpectralG (A B:Finset (G p L)) : Prop :=
  A.card=B.card ∧ ∀ x∈B,∀ y∈B,x≠y → CycloZeroG p L A (x-y)

theorem embedSet_mem (B:Finset (H p)) (x:G p L) :
    x∈embedSet p L B ↔ ∃ b∈B,x=embH p L b := by
  classical
  constructor
  · intro hx
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hx
    exact ⟨b,hb,he.symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨b,hb,rfl⟩

theorem tile_layers (B:Finset (H p)) (T:LayerId L→Finset (H p))
    (ht:∀ l,TilePair p B (T l)) :
    TilePairG p L (layerSet p L T) (embedSet p L B) := by
  classical
  constructor
  · intro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩ he
    change a+b=x+y at he
    rw [Finset.mem_coe,layerSet_mem] at ha hx
    rw [Finset.mem_coe,embedSet_mem] at hb hy
    obtain ⟨l,u,hu,rfl⟩:=ha
    obtain ⟨j,v,hv,rfl⟩:=hx
    obtain ⟨s,hs,rfl⟩:=hb
    obtain ⟨t,hh,rfl⟩:=hy
    rw [← layer_add,← layer_add] at he
    have HH : (l,u+s)=(j,v+t) := layerPt_inj p L he
    have hl : l=j := congrArg Prod.fst HH
    subst j
    have H2 : u+s=v+t := congrArg Prod.snd HH
    have H3 : ((⟨s,hs⟩,⟨u,hu⟩) : (↑B:Set (H p))×(↑(T l):Set (H p)))=(⟨t,hh⟩,⟨v,hv⟩) := (ht l).1 (by change s+u=t+v;rw [add_comm s u,add_comm t v,H2])
    have HS : s=t := congrArg (fun z:(↑B:Set (H p))×(↑(T l):Set (H p))=>z.1.val) H3
    have HU : u=v := congrArg (fun z:(↑B:Set (H p))×(↑(T l):Set (H p))=>z.2.val) H3
    subst t;subst v
    rfl
  · intro target
    obtain ⟨⟨l,z⟩,hz⟩ := (layerPt_bijective p L).2 target
    obtain ⟨⟨⟨b,hb⟩,⟨x,hx⟩⟩,he⟩ := (ht l).2 z
    use (⟨layerPt p L l x,(layerSet_mem p L T _).2 ⟨l,x,hx,rfl⟩⟩,
      ⟨embH p L b,(embedSet_mem p L B _).2 ⟨b,hb,rfl⟩⟩)
    change layerPt p L l x+embH p L b=target
    rw [← layer_add, add_comm]
    change b+x=z at he
    rw [he]
    exact hz

theorem no_spectrum_of_forbidden_lift (A:Finset (G p L)) (ha:A.card=L*p^4)
    (HN:∀ f:G p L,F p (projH p L f)→¬ CycloZeroG p L A f) :
    ¬ ∃ B:Finset (G p L),SpectralG p L A B := by
  classical
  rintro ⟨B,hB⟩
  let Q:=B.image (projH p L)
  have Hsub : B ⊆ freqSet p L Q := by
    intro f hf
    obtain ⟨t,he⟩:=freq_retrieval p L f
    exact (freqSet_mem p L Q f).2 ⟨t,projH p L f,Finset.mem_image.mpr ⟨f,hf,rfl⟩,he⟩
  have Hcard:=Finset.card_le_card Hsub
  rw [freqSet_card,← hB.1,ha] at Hcard
  have hQ:p^4≤Q.card := Nat.le_of_mul_le_mul_left Hcard (NeZero.pos L)
  obtain ⟨P',hP,hPc⟩:=Finset.exists_subset_card_eq hQ
  apply no_large_diff_free p P' hPc
  intro u hu v hv hne
  have hu' := hP hu
  have hv' := hP hv
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hu'
  obtain ⟨y,hy,hf⟩:=Finset.mem_image.mp hv'
  intro hh
  have hxy:x≠y := by intro H;subst y;exact hne (he.symm.trans hf)
  apply HN (x-y) (by rw [projH_sub,he,hf];exact hh)
  exact hB.2 x hx y hy hxy

#print axioms tile_layers
#print axioms no_spectrum_of_forbidden_lift
end UniversalFuglede
