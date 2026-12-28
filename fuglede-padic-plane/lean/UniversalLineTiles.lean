import UniversalTilesBasic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Abel

open scoped BigOperators
namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def linePoint (c : V p) (x : U p) : H p := (x,c*toV p x)
noncomputable def line (c:V p) : Finset (H p) := Finset.univ.image (linePoint p c)
def linProj (c:V p) (x:H p) : V p := x.2-c*toV p x.1

theorem linProj_add (c:V p) (x y:H p) :
    linProj p c (x+y)=linProj p c x+linProj p c y := by
  simp [linProj,map_add,mul_add]
  ring
@[simp] theorem linProj_line (c:V p) (x:U p) : linProj p c (linePoint p c x)=0 := by
  simp [linProj,linePoint]

theorem basePoint_inj : Function.Injective (fun t:P p×P p×P p => basePoint p t.1 t.2.1 t.2.2) := by
  intro x y h
  exact (base_y_bijective p).1 (congrArg Prod.snd h)

theorem base_mem_iff (x:H p) : x ∈ base p ↔ ∃ i j k:P p,x=basePoint p i j k := by
  classical
  constructor
  · intro hx
    obtain ⟨⟨i,j,k⟩,_,he⟩ := Finset.mem_image.mp hx
    exact ⟨i,j,k,he.symm⟩
  · rintro ⟨i,j,k,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩

theorem line_mem_iff (c:V p) (x:H p) : x ∈ line p c ↔ ∃ u:U p,x=linePoint p c u := by
  classical
  constructor
  · intro hx
    obtain ⟨u,_,he⟩ := Finset.mem_image.mp hx
    exact ⟨u,he.symm⟩
  · rintro ⟨u,rfl⟩
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩

theorem tile_line_of_proj (c:V p)
    (h:Function.Bijective (fun t:P p×P p×P p => linProj p c (basePoint p t.1 t.2.1 t.2.2))) :
    TilePair p (base p) (line p c) := by
  classical
  constructor
  · intro ⟨⟨a,ha⟩,⟨s,hs⟩⟩ ⟨⟨b,hb⟩,⟨t,ht⟩⟩ he
    change a+s=b+t at he
    rw [Finset.mem_coe,base_mem_iff] at ha hb
    rw [Finset.mem_coe,line_mem_iff] at hs ht
    obtain ⟨i,j,k,rfl⟩ := ha
    obtain ⟨i',j',k',rfl⟩ := hb
    obtain ⟨x,rfl⟩ := hs
    obtain ⟨y,rfl⟩ := ht
    have hh := congrArg (linProj p c) he
    simp only [linProj_add,linProj_line,add_zero] at hh
    have he' : (i,j,k)=(i',j',k') := h.1 hh
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he'
    have e' : linePoint p c x=linePoint p c y := add_left_cancel he
    exact Prod.ext rfl (Subtype.ext e')
  · intro z
    obtain ⟨⟨i,j,k⟩,hi⟩:=h.2 (linProj p c z)
    let a := basePoint p i j k
    let x := z.1-a.1
    use (⟨a,(base_mem_iff p a).2 ⟨i,j,k,rfl⟩⟩,
         ⟨linePoint p c x,(line_mem_iff p c _).2 ⟨x,rfl⟩⟩)
    apply Prod.ext
    · change a.1+(z.1-a.1)=z.1
      abel
    · change a.2+c*toV p (z.1-a.1)=z.2
      change a.2-c*toV p a.1=z.2-c*toV p z.1 at hi
      rw [map_sub,mul_sub]
      calc
        a.2+(c*toV p z.1-c*toV p a.1)= (a.2-c*toV p a.1)+c*toV p z.1 := by ring
        _ = z.2 := by rw [hi]; ring

theorem tile_horizontal : TilePair p (base p) (line p 0) := by
  apply tile_line_of_proj p
  simpa [linProj] using base_y_bijective p

def embVU : V p →+ U p := scaleHom (p^3) p (p^4) (by ring)
theorem embVU_apply (x:V p) : embVU p x = (p:U p)*liftVU p x := scale_apply _ _ _ _ _
theorem embVU_toV (x:U p) : embVU p (toV p x) = (p:U p)*x := by
  rw [embVU_apply]
  unfold liftVU
  have h : (toV p x).val = x.val % p^3 := by
    rw [toV,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [h,← Nat.cast_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change p*(x.val % p^3)%p^4 = p*x.val%p^4
  have general (n:ℕ) : p*(n % p^3) % p^4 = p*n % p^4 := by
    rw [show p^4=p*(p^3) by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact general x.val

theorem phase_line (c:V p) (x:U p) (f:H p) :
    phase p (linePoint p c x) f = x*(f.1+embVU p (c*f.2)) := by
  have hmul (a b:V p) : (p:U p)*liftVU p a*liftVU p b = embVU p (a*b) := by
    calc
      _ = (p:U p)*(liftVU p a*liftVU p b) := by ring
      _ = embVU p (toV p (liftVU p a*liftVU p b)) := (embVU_toV p _).symm
      _ = _ := by simp only [map_mul,toV_liftVU]
  have h1 : (p:U p)*liftVU p (c*toV p x)*liftVU p f.2 =
      embVU p ((c*toV p x)*f.2) := hmul _ _
  have h2 : embVU p ((c*toV p x)*f.2) = x*embVU p (c*f.2) := by
    calc
      _ = embVU p (toV p (x*liftVU p c*liftVU p f.2)) := by
        simp only [map_mul,toV_liftVU]
        congr 1
        ring
      _ = (p:U p)*(x*liftVU p c*liftVU p f.2) := embVU_toV p _
      _ = x*((p:U p)*liftVU p c*liftVU p f.2) := by ring
      _ = _ := by rw [hmul]
  change x*f.1+(p:U p)*liftVU p (c*toV p x)*liftVU p f.2 = _
  rw [h1,h2];ring

theorem shiftU_one_ne : shiftU p (1:P p) ≠ 0 := by
  intro h
  have h' := congrArg ZMod.val h
  unfold shiftU liftU at h'
  rw [ZMod.val_one, Nat.cast_one, mul_one,← Nat.cast_pow, ZMod.val_natCast_of_lt, ZMod.val_zero] at h'
  · exact (pow_ne_zero _ (Fact.out: p.Prime).ne_zero) h'
  · have hp : 1<p := (Fact.out:p.Prime).one_lt
    rw [show p^4=p^3*p by ring]
    exact lt_mul_of_one_lt_right (pow_pos (Fact.out:p.Prime).pos _) hp

theorem not_cyclo_line (c:V p) (f:H p) (hf : f.1+embVU p (c*f.2)=0) :
    ¬ CycloZero p (line p c) f := by
  classical
  intro h
  have hz : ∀ x ∈ line p c,phase p x f=0 := by
    intro x hx; obtain ⟨u,rfl⟩ := (line_mem_iff p c x).1 hx
    rw [phase_line,hf,mul_zero]
  have he : countPhase p (line p c) f 0 = (line p c).card := by
    unfold countPhase
    rw [Finset.filter_true_of_mem hz]
  have he' : countPhase p (line p c) f (shiftU p (1:P p))=0 := by
    unfold countPhase
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hx
    exact shiftU_one_ne p (hh.symm.trans (hz x hm))
  have hcard : 0 < (line p c).card := by
    apply Finset.card_pos.mpr
    exact ⟨linePoint p c 0,(line_mem_iff p c _).2 ⟨0,rfl⟩⟩
  have H := h 0 (1:P p)
  rw [zero_add,he,he'] at H
  omega

theorem horizontal_support (f:H p) (h:Fv p f) : ¬ CycloZero p (line p 0) f := by
  apply not_cyclo_line p
  simp [h.1]

#print axioms tile_horizontal
#print axioms horizontal_support
end UniversalFuglede
