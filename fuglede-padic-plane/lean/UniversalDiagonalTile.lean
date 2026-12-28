import UniversalSlopedTiles

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩
local instance : Fact (1<p) := ⟨(Fact.out:p.Prime).one_lt⟩

def carryDigit (i r:P p) : P p := if p ≤ i.val+r.val then 1 else 0
def diagHigh (i r:P p) : P p := if i=0 then r else -i-carryDigit p i r

theorem lift_add_carry (i r:P p) :
    lift p (i+r) = lift p i + lift p r - (p:R p)*lift p (carryDigit p i r) := by
  unfold lift carryDigit
  split
  · rename_i h
    rw [ZMod.val_add_of_le h, ZMod.val_one, Nat.cast_one, mul_one, Nat.cast_sub h,Nat.cast_add]
  · rename_i h
    rw [ZMod.val_add_of_lt (by omega), ZMod.val_zero, Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add]

theorem diagHigh_inj (r:P p) : Function.Injective (fun i => diagHigh p i r) := by
  intro i j h
  have hp := (Fact.out:p.Prime).one_lt
  have hi' := ZMod.val_lt i
  have hj' := ZMod.val_lt j
  have hr' := ZMod.val_lt r
  have val_nonzero (x:P p) (hx:x≠0) :
      (diagHigh p x r).val =
        if p ≤ x.val+r.val then p-x.val-1 else p-x.val := by
    have hlt := ZMod.val_lt x
    letI : NeZero x := ⟨hx⟩
    unfold diagHigh carryDigit
    simp only [if_neg hx]
    split <;> rename_i ht
    · rw [ZMod.val_sub, ZMod.val_neg_of_ne_zero x, ZMod.val_one]
      rw [ZMod.val_one, ZMod.val_neg_of_ne_zero x]
      omega
    · rw [sub_zero,ZMod.val_neg_of_ne_zero x]
  change diagHigh p i r = diagHigh p j r at h
  have d0 : diagHigh p 0 r=r := by simp [diagHigh]
  have hv:=congrArg ZMod.val h
  by_cases hi0 : i=0
  · subst i
    by_cases hj0 : j=0
    · exact hj0.symm
    · have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 ((ZMod.val_eq_zero _).1 h))
      rw [d0,val_nonzero j hj0] at hv
      split at hv <;> omega
  · have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 ((ZMod.val_eq_zero _).1 h))
    by_cases hj0 : j=0
    · subst j
      rw [val_nonzero i hi0,d0] at hv
      split at hv <;> omega
    · have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 ((ZMod.val_eq_zero _).1 h))
      rw [val_nonzero i hi0,val_nonzero j hj0] at hv
      apply ZMod.val_injective p
      split at hv <;> split at hv <;> omega

theorem diagLow_formula (i r k:P p) :
    toRV p (linProj p 1 (basePoint p i (i+r) k)) =
      lift p r + (p:R p)*lift p (diagHigh p i r) := by
  have hj : i+r-i=r := by ring
  rw [linProj,one_mul,map_sub,toRV_toV,base_y_digit,digitV_toR,hj]
  have HX : toR p (basePoint p i (i+r) k).1 =
      if i=0 then 0 else lift p i+(p:R p)*lift p (i+r) := by
    unfold basePoint Xi
    simp only [map_add,map_mul,map_pow,map_natCast]
    have hzero2 : (p:R p)^2=0 := by rw [pow_two,p_sq_zero]
    have hzero : (p:R p)^3=0 := by rw [pow_succ,hzero2,zero_mul]
    have hzero4 : (p:R p)^4=0 := by rw [pow_succ,hzero,zero_mul]
    rw [hzero,zero_mul,zero_mul,add_zero]
    have hh (x:P p) : toR p (liftU p x)=lift p x := by unfold liftU lift;rw [map_natCast]
    have H : (Ydigits p i (i+r):R p)= lift p (i+r)+(p:R p)*lift p r := by
      simp [Ydigits,hj,lift,Nat.cast_add,Nat.cast_mul]
    rw [H]
    by_cases hi:i=0
    · subst i
      simp [Xi,si,hzero,hzero2,pow_two,p_sq_zero]
    · rw [if_neg hi]
      simp [Xi,hi,hh,hzero,hzero2,si,pow_two,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      have hif : toR p (if i=1 then (p:U p)^3 else 0)=0 := by
        split <;> simp [hzero]
      rw [hif]
      ring_nf
      simp [hzero,hzero2,hzero4]
  rw [HX]
  by_cases hi:i=0
  · subst i; simp [diagHigh]
  · rw [if_neg hi,diagHigh,if_neg hi]
    have hs : (p:R p)*(lift p r-lift p (i+r))=(p:R p)*lift p (-i) := by
      apply mul_eq_of_red_eq p
      simp [red_lift]
    have ht : (p:R p)*(lift p (-i)-lift p (carryDigit p i r)) =
        (p:R p)*lift p (-i-carryDigit p i r) := by
      apply mul_eq_of_red_eq p
      simp [red_lift]
    rw [← ht]
    calc
      _ = (lift p (i+r)-lift p i)+(p:R p)*(lift p r-lift p (i+r)) := by ring
      _ = (lift p (i+r)-lift p i)+(p:R p)*lift p (-i) := by rw [hs]
      _ = _ := by rw [lift_add_carry];ring

theorem diag_proj_bijective :
    Function.Bijective (fun t:P p×P p×P p => linProj p 1 (basePoint p t.1 t.2.1 t.2.2)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Fintype.card_prod,ZMod.card,pow_succ,Nat.mul_assoc]⟩
  intro ⟨i,j,k⟩ ⟨a,b,h⟩ he
  change linProj p 1 (basePoint p i j k)=linProj p 1 (basePoint p a b h) at he
  have hi : j=i+(j-i) := by ring
  have ha : b=a+(b-a) := by ring
  have H:=congrArg (toRV p) he
  conv_lhs at H => rw [hi,diagLow_formula]
  conv_rhs at H => rw [ha,diagLow_formula]
  have Hlow:=congrArg (red p) H
  simp [red_lift,red_p] at Hlow
  rw [Hlow] at H
  have Hhigh := digit_injective p (b-a) H
  have HH := diagHigh_inj p (b-a) Hhigh
  subst a
  have hj : j=b := sub_left_inj.mp Hlow
  subst b
  unfold linProj at he
  rw [base_x_toV,base_x_toV] at he
  have hy : (basePoint p i j k).2=(basePoint p i j h).2 := sub_left_inj.mp he
  rw [base_y_digit,base_y_digit] at hy
  have Hk : (j,j-i,k)=(j,j-i,h) := digitV_injective p hy
  have Hkk : k=h := congrArg (fun x:P p×P p×P p=>x.2.2) Hk
  subst h
  rfl

theorem tile_diagonal : TilePair p (base p) (line p 1) :=
  tile_line_of_proj p 1 (diag_proj_bijective p)

#print axioms tile_diagonal
end UniversalFuglede
