import UniversalSliceTiles
import UniversalSpectra

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

def coeffC (i:P p) : P p := (p-1-i.val:ℕ)
theorem coeffC_ne (i:P p) (hi:i≠0) : 1+coeffC p i ≠ 0 := by
  have hlt:=ZMod.val_lt i
  have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h=>hi ((ZMod.val_eq_zero _).1 h))
  intro h
  have h' : ((p-i.val:ℕ):P p)=0 := by unfold coeffC at h;rw [show p-i.val=1+(p-1-i.val) by omega,Nat.cast_add,Nat.cast_one,h]
  have hh := congrArg ZMod.val h'
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
  omega

theorem si_V (i:P p) (hi:i≠0) : (si p i:V p) =
    1+2*(p:V p)+(p:V p)^2*liftV p (coeffC p i) := by
  unfold si coeffC liftV
  rw [if_neg hi,ZMod.val_natCast_of_lt]
  · push_cast;ring
  · have H:=ZMod.val_lt i
    omega

theorem upperV_topV (k:P p) : upperV p k=topV p k := rfl

theorem mul_p2_redV (y:V p) : (p:V p)^2*y=topV p (redV p y) := by
  rw [topV_apply,liftV,redV_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change p^2*y.val%p^3=p^2*(y.val%p)%p^3
  have general (n:ℕ) : p^2*n%p^3=p^2*(n%p)%p^3 := by
    rw [show p^3=p^2*p by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact general y.val

theorem ts_topV_mul (r:P p) (y:V p) :
    (p:V p)^2*liftV p r*y=topV p (r*redV p y) := by
  rw [mul_assoc,mul_p2_redV,map_mul,redV_liftV]

def inv1p : V p := 1-(p:V p)+(p:V p)^2
@[simp] theorem onep_inv : (1+(p:V p))*inv1p p=1 := by
  calc _ = 1+(p:V p)^3 := by unfold inv1p;ring
       _ = 1 := by simp
@[simp] theorem inv_onep : inv1p p*(1+(p:V p))=1 := by rw [mul_comm,onep_inv]

def exR (Pfn:R p→Equiv.Perm (P p)) (R0 b:R p) : V p :=
  liftRV p R0 + topV p (Pfn R0 (red p b))
def exV (R0 b:R p) : R p := R0-(1+(p:R p))*b
def exS (h:R p→P p) (R0 b:R p) : V p :=
  liftRV p (exV p R0 b)+topV p (h (exV p R0 b)-red p b)
def exY (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) : V p :=
  inv1p p*(exR p Pfn R0 b-exS p h R0 b)
def exPt (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) : HH p :=
  ((p:V p)*exY p Pfn h R0 b+exR p Pfn R0 b,exY p Pfn h R0 b)
noncomputable def exSet (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) : Finset (HH p) :=
  Finset.univ.image (fun z:R p×R p => exPt p Pfn h z.1 z.2)

@[simp] theorem exY_toR (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) :
    toRV p (exY p Pfn h R0 b)=b := by
  unfold exY exR exS
  simp only [map_mul,map_sub,map_add,toRV_liftRV,toRV_topV,add_zero,exV]
  simp only [sub_self,add_zero,sub_sub_cancel]
  have E := congrArg (toRV p) (inv_onep p)
  simp only [map_mul,map_add,map_one,map_natCast] at E
  rw [← mul_assoc,E,one_mul]
@[simp] theorem exPt_ylo (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) :
    toRV p (exPt p Pfn h R0 b).2=b := exY_toR p Pfn h R0 b
@[simp] theorem exPt_red (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) :
    redV p (exPt p Pfn h R0 b).2=red p b := by
  rw [← red_toRV,exPt_ylo]

theorem ex_line0 (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) :
    rLine p 0 (exPt p Pfn h R0 b)=exR p Pfn R0 b := by
  simp [rLine,si,exPt]

theorem ex_star (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (R0 b:R p) :
    (exPt p Pfn h R0 b).1-(1+2*(p:V p))*(exPt p Pfn h R0 b).2=exS p h R0 b := by
  change (p:V p)*exY p Pfn h R0 b+exR p Pfn R0 b-
    (1+2*(p:V p))*exY p Pfn h R0 b=_
  calc
    _ = exR p Pfn R0 b-(1+(p:V p))*exY p Pfn h R0 b := by ring
    _ = _ := by rw [exY,← mul_assoc,onep_inv,one_mul];ring

theorem ex_linenonzero (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p)
    (R0 b:R p) (i:P p) (hi:i≠0) :
    rLine p i (exPt p Pfn h R0 b) =
      liftRV p (exV p R0 b)+topV p (h (exV p R0 b)-(1+coeffC p i)*red p b) := by
  unfold rLine
  rw [si_V p i hi]
  calc
    _ = ((exPt p Pfn h R0 b).1-(1+2*(p:V p))*(exPt p Pfn h R0 b).2) -
      (p:V p)^2*liftV p (coeffC p i)*(exPt p Pfn h R0 b).2 := by ring
    _ = _ := by
      rw [ex_star,ts_topV_mul,exPt_red,exS,add_sub_assoc,← map_sub]
      congr 2
      ring

theorem ex_mem_iff (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) (x:HH p) :
    x∈exSet p Pfn h ↔ ∃ R0 b:R p,x=exPt p Pfn h R0 b := by
  classical
  constructor
  · intro hx
    obtain ⟨⟨R0,b⟩,_,he⟩:=Finset.mem_image.mp hx
    exact ⟨R0,b,he.symm⟩
  · rintro ⟨R0,b,rfl⟩
    exact Finset.mem_image.mpr ⟨(R0,b),Finset.mem_univ _,rfl⟩

theorem digit2top_inj (R0:R p) {j k:P p}
    (h:liftRV p R0+topV p j=liftRV p R0+topV p k) : j=k :=
  topV_inj p (add_left_cancel h)

theorem good_ex (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) :
    GoodSlice p (exSet p Pfn h) := by
  classical
  intro i r
  obtain ⟨a,ha⟩:=spec_digitV p r
  let R0:=toRV p r
  by_cases hi:i=0
  · subst i
    let t:=(Pfn R0).symm a
    have H (s b:R p) (hs:rLine p 0 (exPt p Pfn h s b)=r) : s=R0 ∧ red p b=t := by
      rw [ex_line0,exR,ha] at hs
      have hh:=congrArg (toRV p) hs
      simp [toRV_topV,R0] at hh
      subst s
      have Hh := digit2top_inj p R0 hs
      exact ⟨rfl,(Pfn R0).injective (Hh.trans ((Pfn R0).apply_symm_apply a).symm)⟩
    refine ⟨t,?_,?_⟩
    · intro ⟨x,hx⟩ hr
      obtain ⟨s,b,rfl⟩:=(ex_mem_iff p Pfn h x).1 hx
      rw [exPt_red]
      exact (H s b hr).2
    · intro y hy
      let x:=(⟨exPt p Pfn h R0 y,(ex_mem_iff p Pfn h _).2 ⟨R0,y,rfl⟩⟩ : ↑(exSet p Pfn h))
      have hx : rLine p 0 x.val=r := by
        change rLine p 0 (exPt p Pfn h R0 y)=r
        rw [ex_line0,exR,ha,hy]
        simp [t,R0]
      refine ⟨x,⟨hx,exPt_ylo p Pfn h R0 y⟩,?_⟩
      intro ⟨X,hX⟩ hXr
      obtain ⟨s,b,rfl⟩:=(ex_mem_iff p Pfn h X).1 hX
      have hb := hXr.2
      change toRV p (exPt p Pfn h s b).2=y at hb
      rw [exPt_ylo] at hb
      have hS := (H s b hXr.1).1
      subst s;subst b
      rfl
  · let t:=(h R0-a)/(1+coeffC p i)
    have hc : 1+coeffC p i≠0 := coeffC_ne p i hi
    have Hmul : (1+coeffC p i)*t=h R0-a := by unfold t; rw [mul_comm,div_mul_cancel₀ _ hc]
    have H (s b:R p) (hs:rLine p i (exPt p Pfn h s b)=r) :
        exV p s b=R0 ∧ red p b=t := by
      rw [ex_linenonzero p Pfn h s b i hi,ha] at hs
      have hh := congrArg (toRV p) hs
      simp [toRV_topV,R0] at hh
      have Hh : h R0-(1+coeffC p i)*red p b=a := by
        rw [hh] at hs
        exact digit2top_inj p R0 hs
      refine ⟨hh,?_⟩
      apply mul_left_cancel₀ hc
      rw [Hmul]
      linear_combination -Hh
    refine ⟨t,?_,?_⟩
    · intro ⟨x,hx⟩ hr
      obtain ⟨s,b,rfl⟩:=(ex_mem_iff p Pfn h x).1 hx
      rw [exPt_red]
      exact (H s b hr).2
    · intro y hy
      let s:=R0+(1+(p:R p))*y
      have hs : exV p s y=R0 := by unfold exV s;ring
      let x:=(⟨exPt p Pfn h s y,(ex_mem_iff p Pfn h _).2 ⟨s,y,rfl⟩⟩ : ↑(exSet p Pfn h))
      have hx : rLine p i x.val=r := by
        change rLine p i (exPt p Pfn h s y)=r
        rw [ex_linenonzero p Pfn h s y i hi,hs,ha,hy,Hmul]
        congr 1
        congr 1
        ring
      refine ⟨x,⟨hx,exPt_ylo p Pfn h s y⟩,?_⟩
      intro ⟨X,hX⟩ hXr
      obtain ⟨s',b,rfl⟩:=(ex_mem_iff p Pfn h X).1 hX
      have hb := hXr.2
      change toRV p (exPt p Pfn h s' b).2=y at hb
      rw [exPt_ylo] at hb
      have hS := (H s' b hXr.1).1
      subst b
      have he : s'=s := by unfold exV at hS; unfold s; linear_combination hS
      subst s'
      rfl

theorem tile_exception (Pfn:R p→Equiv.Perm (P p)) (h:R p→P p) :
    TilePair p (base p) (sliceTile p (exSet p Pfn h)) :=
  tile_good_slice p _ (good_ex p Pfn h)

#print axioms tile_exception
end UniversalFuglede
