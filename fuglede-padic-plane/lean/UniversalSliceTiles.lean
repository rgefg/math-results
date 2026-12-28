import UniversalDiagonalTile

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

abbrev HH := V p × V p
def embedSlice (x:HH p) : H p := (embVU p x.1,x.2)
noncomputable def sliceTile (T:Finset (HH p)) : Finset (H p) := T.image (embedSlice p)

def rLine (i:P p) (x:HH p) : V p := x.1-(si p i:V p)*x.2

/-- On each line every element of one residue class occurs exactly once as a lower y digit. -/
def GoodSlice (T:Finset (HH p)) : Prop :=
  ∀ i:P p, ∀ r:V p, ∃ t:P p,
    (∀ x:T,rLine p i x.val=r → redV p x.val.2=t) ∧
    (∀ y:R p,red p y=t → ∃! x:T,rLine p i x.val=r ∧ toRV p x.val.2=y)

@[simp] theorem redU_embVU (x:V p) : redU p (embVU p x)=0 := by
  simp [embVU_apply,liftVU,ZMod.natCast_self]
theorem embVU_inj : Function.Injective (embVU p) :=
  scale_inj _ _ _ _ (Fact.out:p.Prime).pos
theorem embVU_range (x:U p) (hx:redU p x=0) : ∃ z:V p,embVU p z=x := by
  apply scale_range (p^3) p (p^4) (by ring) (Fact.out:p.Prime).pos
  have H:=congrArg ZMod.val hx
  rw [ZMod.val_zero,redU,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] at H
  exact H

def upperV : P p →+ V p := scaleHom p (p^2) (p^3) (by ring)
theorem upperV_apply (k:P p) : upperV p k = (p:V p)^2*liftV p k := by
  rw [upperV,scale_apply,Nat.cast_pow]; rfl
theorem upperV_range (x:V p) (h:toRV p x=0) : ∃ k:P p,upperV p k=x := by
  apply scale_range p (p^2) (p^3) (by ring) (pow_pos (Fact.out:p.Prime).pos _)
  have hv:=congrArg ZMod.val h
  rw [ZMod.val_zero,toRV,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] at hv
  exact hv

theorem si_red (i:P p) : redV p (si p i:V p)=(di p i:P p) := by
  by_cases hi:i=0
  · subst i; simp [si,di,ZMod.natCast_self]
  · simp [si,di,hi,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self]

theorem base_x_line (i j k:P p) :
    (basePoint p i j k).1 = Xi p i + embVU p ((si p i:V p)*(basePoint p i j k).2) := by
  unfold basePoint
  have H : (si p i:V p)*((Ydigits p i j:V p)+(p:V p)^2*liftV p k) =
      toV p ((si p i:U p)*(Ydigits p i j:U p)+(p:U p)^2*(si p i:U p)*liftU p k) := by
    simp only [map_add,map_mul,map_pow,map_natCast,toV_liftU]
    ring
  rw [H,embVU_toV]
  have He : (p:U p)^3*((si p i:U p)*liftU p k) =
      (p:U p)^3*((di p i:U p)*liftU p k) := by
    rw [cube_red,cube_red]
    congr 1
    have Hsi : redU p (si p i:U p)=(di p i:P p) := by
      rw [← redV_toV, map_natCast,si_red]
    simp [Hsi,redU_lift]
  calc
    _ = Xi p i+(p:U p)*(si p i:U p)*(Ydigits p i j:U p)+(p:U p)^3*((di p i:U p)*liftU p k) := by ring
    _ = Xi p i+(p:U p)*(si p i:U p)*(Ydigits p i j:U p)+(p:U p)^3*((si p i:U p)*liftU p k) := by rw [He]
    _ = _ := by ring

theorem slice_mem_iff (T:Finset (HH p)) (x:H p) : x ∈ sliceTile p T ↔ ∃ t:T, x=embedSlice p t.val := by
  classical
  constructor
  · intro hx
    obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hx
    exact ⟨⟨t,ht⟩,he.symm⟩
  · rintro ⟨t,rfl⟩
    exact Finset.mem_image.mpr ⟨t.val,t.property,rfl⟩

theorem tile_good_slice (T:Finset (HH p)) (h:GoodSlice p T) :
    TilePair p (base p) (sliceTile p T) := by
  classical
  constructor
  · intro ⟨⟨a,ha⟩,⟨s,hs⟩⟩ ⟨⟨b,hb⟩,⟨t,ht⟩⟩ he
    change a+s=b+t at he
    rw [Finset.mem_coe,base_mem_iff] at ha hb
    rw [Finset.mem_coe,slice_mem_iff] at hs ht
    obtain ⟨i,j,k,rfl⟩:=ha
    obtain ⟨i',j',k',rfl⟩:=hb
    obtain ⟨u,rfl⟩:=hs
    obtain ⟨v,rfl⟩:=ht
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change (basePoint p i j k).1+embVU p u.val.1 = (basePoint p i' j' k').1+embVU p v.val.1 at hx
    change (basePoint p i j k).2+u.val.2 = (basePoint p i' j' k').2+v.val.2 at hy
    have hi := congrArg (redU p) hx
    simp at hi
    subst i'
    rw [base_x_line,base_x_line,add_assoc,add_assoc,← map_add,← map_add] at hx
    have Hx := embVU_inj p (add_left_cancel hx)
    have Hr : rLine p i u.val=rLine p i v.val := by
      unfold rLine
      calc
        _ = (si p i:V p)*(basePoint p i j k).2+u.val.1-(si p i:V p)*((basePoint p i j k).2+u.val.2) := by ring
        _ = _ := by rw [Hx,hy];ring
    obtain ⟨r,hr,Hruniq⟩:=h i (rLine p i u.val)
    have hu := hr u rfl
    have hv := hr v Hr.symm
    have Hj := congrArg (redV p) hy
    rw [map_add,map_add,hu,hv,base_y_digit,base_y_digit,digitV_red,digitV_red] at Hj
    have hj : j=j' := add_right_cancel Hj
    subst j'
    have Hlow:=congrArg (toRV p) hy
    rw [map_add,map_add,base_y_digit,base_y_digit,digitV_toR,digitV_toR] at Hlow
    have heq := add_left_cancel Hlow
    obtain ⟨x,hx,huq⟩ := Hruniq (toRV p u.val.2) (by simpa using hu)
    have HE : u=v := (huq u ⟨rfl,rfl⟩).trans (huq v ⟨Hr.symm,heq.symm⟩).symm
    subst v
    have Hby := add_right_cancel hy
    rw [base_y_digit,base_y_digit] at Hby
    have Hk : (j,j-i,k)=(j,j-i,k') := digitV_injective p Hby
    have hk : k=k' := congrArg (fun x:(P p×P p×P p)=>x.2.2) Hk
    subst k'
    rfl
  · intro target
    let i := redU p target.1
    obtain ⟨z,hz⟩ := embVU_range p (target.1-Xi p i) (by simp [i])
    let r := z-(si p i:V p)*target.2
    obtain ⟨t,hr,huq⟩:=h i r
    let j := redV p target.2-t
    let y := toRV p target.2-toRV p (basePoint p i j 0).2
    have hy:red p y=t := by
      unfold y
      rw [map_sub,red_toRV,red_toRV,base_y_digit,digitV_red]
      simp [j]
    obtain ⟨u,hu,_⟩:=huq y hy
    let zhigh := target.2-u.val.2-(basePoint p i j 0).2
    have hzlow : toRV p zhigh = 0 := by
      unfold zhigh;rw [map_sub,map_sub,hu.2]
      simp [y]
    obtain ⟨k,hk⟩ := upperV_range p zhigh hzlow
    have Hy : (basePoint p i j k).2+u.val.2=target.2 := by
      have H : (basePoint p i j k).2 = (basePoint p i j 0).2 + upperV p k := by
        rw [base_y_digit,base_y_digit,upperV_apply];simp [digitV,liftV]
      rw [H,hk]
      unfold zhigh
      abel
    have Hx : (basePoint p i j k).1+embVU p u.val.1=target.1 := by
      have H : (si p i:V p)*(basePoint p i j k).2+u.val.1=z := by
        have HH := hu.1
        unfold rLine r at HH
        calc
          _ = (u.val.1-(si p i:V p)*u.val.2)+(si p i:V p)*((basePoint p i j k).2+u.val.2) := by ring
          _ = _ := by rw [HH,Hy];ring
      rw [base_x_line,add_assoc,← map_add,H,hz]
      abel
    use (⟨basePoint p i j k,(base_mem_iff p _).2 ⟨i,j,k,rfl⟩⟩,
         ⟨embedSlice p u.val,(slice_mem_iff p T _).2 ⟨u,rfl⟩⟩)
    exact Prod.ext Hx Hy

#print axioms tile_good_slice
end UniversalFuglede
