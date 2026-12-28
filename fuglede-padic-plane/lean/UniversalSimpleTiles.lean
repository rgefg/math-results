import UniversalExceptionSupport

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

def simplePt (c:P p) (g:R p→P p→P p) (a:R p) (t s:P p) : HH p :=
  (liftRV p a+topV p s,(p:V p)*liftV p t+topV p (c*s+g a t))
noncomputable def simpleSet (c:P p) (g:R p→P p→P p) : Finset (HH p) :=
  Finset.univ.image (fun x:R p×P p×P p => simplePt p c g x.1 x.2.1 x.2.2)

@[simp] theorem simple_ylo (c:P p) (g:R p→P p→P p) (a:R p) (t s:P p) :
    toRV p (simplePt p c g a t s).2=(p:R p)*lift p t := by
  simp [simplePt,map_add,map_mul,map_natCast,toRV_topV]
@[simp] theorem simple_xlo (c:P p) (g:R p→P p→P p) (a:R p) (t s:P p) :
    toRV p (simplePt p c g a t s).1=a := by
  simp [simplePt,map_add,toRV_topV]
@[simp] theorem simple_red (c:P p) (g:R p→P p→P p) (a:R p) (t s:P p) :
    redV p (simplePt p c g a t s).2=0 := by
  simp [simplePt,ZMod.natCast_self,redV_topV]

theorem simplePt_inj (c:P p) (g:R p→P p→P p) :
    Function.Injective (fun x:R p×P p×P p => simplePt p c g x.1 x.2.1 x.2.2) := by
  intro ⟨a,t,s⟩ ⟨b,u,v⟩ he
  change simplePt p c g a t s=simplePt p c g b u v at he
  have hab := congrArg (fun x:HH p=>toRV p x.1) he
  simp only [simple_xlo] at hab
  subst b
  have ht := congrArg (fun x:HH p=>toRV p x.2) he
  simp only [simple_ylo] at ht
  have ht' : t=u := digit_injective p 0 (by change lift p 0+(p:R p)*lift p t=lift p 0+(p:R p)*lift p u;rw [ht])
  subst u
  have hs := congrArg Prod.fst he
  change liftRV p a+topV p s=liftRV p a+topV p v at hs
  have hsv:=topV_inj p (add_left_cancel hs)
  subst v
  rfl

theorem simple_mem_iff (c:P p) (g:R p→P p→P p) (x:HH p) :
    x∈simpleSet p c g ↔ ∃ a:R p,∃ t s:P p,x=simplePt p c g a t s := by
  classical
  constructor
  · intro hx;obtain ⟨⟨a,t,s⟩,_,he⟩:=Finset.mem_image.mp hx
    exact ⟨a,t,s,he.symm⟩
  · rintro ⟨a,t,s,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,t,s),Finset.mem_univ _,rfl⟩

def lineBase (i:P p) (a:R p) (t:P p) : V p :=
  liftRV p a-(si p i:V p)*((p:V p)*liftV p t)
def dP (i:P p) : P p := (di p i:P p)

theorem simple_line (c:P p) (g:R p→P p→P p) (a:R p) (t s i:P p) :
    rLine p i (simplePt p c g a t s)=lineBase p i a t+
      topV p ((1-dP p i*c)*s-dP p i*g a t) := by
  unfold rLine simplePt lineBase
  calc
    _ = liftRV p a-(si p i:V p)*((p:V p)*liftV p t)+
        (topV p s-(si p i:V p)*topV p (c*s+g a t)) := by ring
    _ = _ := by
      rw [top_mul_left,← map_sub,si_red]
      congr 2
      unfold dP
      ring

theorem simple_line_low (c:P p) (g:R p→P p→P p) (a:R p) (t s i:P p) :
    toRV p (rLine p i (simplePt p c g a t s))=
    a-(si p i:R p)*((p:R p)*lift p t) := by
  simp [rLine,map_sub,map_mul,map_natCast,simple_xlo,simple_ylo]

theorem good_simple (c:P p) (hc:c≠1) (g:R p→P p→P p) : GoodSlice p (simpleSet p c g) := by
  classical
  intro i r
  refine ⟨0,?_,?_⟩
  · intro ⟨x,hx⟩ _
    obtain ⟨a,t,s,rfl⟩:=(simple_mem_iff p c g x).1 hx
    exact simple_red p c g a t s
  · intro y hy
    obtain ⟨t,ht⟩:=red_zero_repr p y hy
    let a := toRV p r+(si p i:R p)*((p:R p)*lift p t)
    have hbase : toRV p (lineBase p i a t)=toRV p r := by unfold lineBase a;simp
    obtain ⟨k,hk⟩:=upperV_range p (r-lineBase p i a t) (by rw [map_sub,hbase,sub_self])
    rw [upperV_topV] at hk
    have hcoef : 1-dP p i*c≠0 := by
      unfold dP di
      by_cases hi:i=0
      · simp [hi]
      · simp [hi,sub_ne_zero,Ne.symm hc]
    let s := (k+dP p i*g a t)/(1-dP p i*c)
    have Hs : (1-dP p i*c)*s-dP p i*g a t=k := by
      unfold s
      rw [mul_comm,div_mul_cancel₀ _ hcoef]
      ring
    let x: ↑(simpleSet p c g) := ⟨simplePt p c g a t s,(simple_mem_iff p c g _).2 ⟨a,t,s,rfl⟩⟩
    have hx : rLine p i x.val=r := by
      change rLine p i (simplePt p c g a t s)=r
      rw [simple_line,Hs,hk]
      abel
    refine ⟨x,⟨hx,by change toRV p (simplePt p c g a t s).2=y; rw [simple_ylo,ht]⟩,?_⟩
    intro ⟨X,hX⟩ hXr
    obtain ⟨a',t',s',rfl⟩:=(simple_mem_iff p c g X).1 hX
    have hT:=hXr.2
    change toRV p (simplePt p c g a' t' s').2=y at hT
    rw [simple_ylo,ht] at hT
    have htt : t'=t := digit_injective p 0 (by change lift p 0+(p:R p)*lift p t'=lift p 0+(p:R p)*lift p t;rw [hT])
    subst t'
    have hr := hXr.1
    change rLine p i (simplePt p c g a' t s')=r at hr
    have hrlo := congrArg (toRV p) hr
    rw [simple_line_low] at hrlo
    have ha : a'=a := by unfold a;linear_combination hrlo
    subst a'
    rw [simple_line] at hr
    have Hk : topV p ((1-dP p i*c)*s'-dP p i*g a t)=topV p k := by
      rw [hk]
      linear_combination hr
    have he := topV_inj p Hk
    have hss:s'=s := by
      apply mul_left_cancel₀ hcoef
      linear_combination he-Hs
    subst s'
    rfl

theorem tile_simple (c:P p) (hc:c≠1) (g:R p→P p→P p) :
    TilePair p (base p) (sliceTile p (simpleSet p c g)) :=
  tile_good_slice p _ (good_simple p c hc g)

theorem simpleSlice_nonempty (c:P p) (g:R p→P p→P p) :
    (sliceTile p (simpleSet p c g)).Nonempty := by
  classical
  use embedSlice p (simplePt p c g 0 0 0)
  exact (slice_mem_iff p _ _).2 ⟨⟨simplePt p c g 0 0 0,(simple_mem_iff p _ _ _).2 ⟨0,0,0,rfl⟩⟩,rfl⟩

theorem F3_nonunit_support (f:H p) (u:P p) (w:R p)
    (hu:u≠0) (hw:red p w=0)
    (hx:f.1=shiftU p u) (hy:f.2=(p:V p)*liftRV p w) :
    ∃ T:Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  let g:R p→P p→P p:=fun _ _=>0
  refine ⟨sliceTile p (simpleSet p 0 g),tile_simple p 0 zero_ne_one g,?_⟩
  apply not_cyclo_unique p _ f (simpleSlice_nonempty p 0 g)
  have hz (x:H p) (hxA:x∈sliceTile p (simpleSet p 0 g)) : phase p x f=0 := by
    obtain ⟨⟨w',hw'⟩,rfl⟩:=(slice_mem_iff p _ _).1 hxA
    obtain ⟨a,t,s,rfl⟩:=(simple_mem_iff p _ _ _).1 hw'
    rw [phase_slice,hx,hy,toV_shiftU,mul_zero,zero_add]
    obtain ⟨k,hk⟩:=red_zero_repr p w hw
    have H : (p:V p)*liftRV p w = topV p k := by
      change (p:V p)*(w.val:V p)=topV p k
      rw [← embV_apply,hk,embV_top]
    rw [H,top_mul_left,simple_red,zero_mul,map_zero,map_zero]
  intro x hx y hy _
  rw [hz x hx,hz y hy]

#print axioms tile_simple
#print axioms F3_nonunit_support
end UniversalFuglede
