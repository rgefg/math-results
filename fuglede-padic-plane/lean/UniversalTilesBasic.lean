import UniversalDigits

open scoped BigOperators
namespace UniversalFuglede
variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

@[simp] theorem redV_liftV (x:P p) : redV p (liftV p x)=x := by
  unfold liftV
  rw [map_natCast,ZMod.natCast_zmod_val]
@[simp] theorem redV_p : redV p (p:V p)=0 := by rw [map_natCast,ZMod.natCast_self]
@[simp] theorem toRV_lift (x:P p) : toRV p (liftV p x)=lift p x := by
  unfold liftV lift; rw [map_natCast]
@[simp] theorem toRV_liftRV (x:R p) : toRV p (liftRV p x)=x := by
  unfold liftRV; rw [map_natCast,ZMod.natCast_zmod_val]
@[simp] theorem toV_liftU (x:P p) : toV p (liftU p x)=liftV p x := by
  unfold liftU liftV; rw [map_natCast]
@[simp] theorem toV_liftVU (x:V p) : toV p (liftVU p x) = x := by
  unfold liftVU; rw [map_natCast,ZMod.natCast_zmod_val]
@[simp] theorem redU_redV (x:U p) : redV p (toV p x)=redU p x := by
  calc
    _ = redV p (toV p (x.val : U p)) := by rw [ZMod.natCast_zmod_val]
    _ = redU p (x.val : U p) := by simp only [map_natCast]
    _ = _ := by rw [ZMod.natCast_zmod_val]
@[simp] theorem p_cu_zero : (p:V p)^3 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]
@[simp] theorem p_four_zero : (p:U p)^4 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]
@[simp] theorem toV_shiftU (x:P p) : toV p (shiftU p x)=0 := by
  simp [shiftU]
@[simp] theorem redV_liftRV (x:R p) : redV p (liftRV p x)=red p x := by
  unfold liftRV
  rw [map_natCast]
  unfold red
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]
@[simp] theorem redU_liftVU (x:V p) : redU p (liftVU p x)=redV p x := by
  unfold liftVU
  rw [map_natCast]
  unfold redV
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

def digitV (x y z:P p) : V p :=
  liftV p x + (p:V p)*liftV p y + (p:V p)^2*liftV p z
theorem digitV_lt (x y z:P p) : x.val+p*y.val+p^2*z.val < p^3 := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have hp := (Fact.out : p.Prime).pos
  have hxy := digit_lt p x y
  have hz' := Nat.mul_le_mul_left (p^2) (show z.val ≤ p-1 by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hz'
  have he : p^2*p=p^3 := by ring
  rw [he] at hz'
  have hle : p^2 ≤ p^3 := by
    rw [← he]
    simpa using Nat.mul_le_mul_left (p^2) (show 1≤p by omega)
  omega
theorem digitV_val (x y z:P p) : (digitV p x y z).val = x.val+p*y.val+p^2*z.val := by
  unfold digitV liftV
  rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add,
    ZMod.val_natCast_of_lt (digitV_lt p x y z)]
@[simp] theorem digitV_red (x y z:P p) : redV p (digitV p x y z)=x := by
  simp [digitV]
@[simp] theorem digitV_toR (x y z:P p) : toRV p (digitV p x y z)=lift p x+(p:R p)*lift p y := by
  simp [digitV,pow_two,p_sq_zero]
theorem digitV_injective : Function.Injective (fun t : P p × P p × P p => digitV p t.1 t.2.1 t.2.2) := by
  intro ⟨x,y,z⟩ ⟨a,b,c⟩ he
  change digitV p x y z = digitV p a b c at he
  have hx : x=a := by simpa using congrArg (redV p) he
  subst a
  have hy := congrArg (toRV p) he
  simp only [digitV_toR] at hy
  have hy' : y=b := digit_injective p x hy
  subst b
  have hv:=congrArg ZMod.val he
  rw [digitV_val,digitV_val] at hv
  have hp := (Fact.out : p.Prime).pos
  have hp2 : 0<p^2 := pow_pos hp _
  have hv' : p^2*z.val=p^2*c.val := Nat.add_left_cancel hv
  have hz : z=c := ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp2 hv')
  subst c
  rfl
theorem digitV_bijective : Function.Bijective (fun t:P p×P p×P p => digitV p t.1 t.2.1 t.2.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digitV_injective p,by simp [Fintype.card_prod,ZMod.card,pow_succ,Nat.mul_assoc]⟩
theorem base_y_bijective : Function.Bijective (fun t : P p × P p × P p =>
  (basePoint p t.1 t.2.1 t.2.2).2) := by
  let f : P p × P p × P p → P p × P p × P p := fun t => (t.2.1,t.2.1-t.1,t.2.2)
  have hf : Function.Bijective f := by
    refine ⟨?_,?_⟩
    · intro ⟨i,j,k⟩ ⟨a,b,c⟩ h
      change (j,j-i,k)=(b,b-a,c) at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun x => x.2.1) h
      have h3 := congrArg (fun x => x.2.2) h
      simp only at h1 h2 h3
      subst b;subst c
      have hi : i=a := by
        apply neg_injective
        calc
          -i = (j-i)-j := by ring
          _ = (j-a)-j := by rw [h2]
          _ = -a := by ring
      subst a
      rfl
    · intro ⟨j,t,k⟩
      use (j-t,j,k)
      simp [f]
  have he : (fun t:P p×P p×P p => (basePoint p t.1 t.2.1 t.2.2).2) =
      (fun t:P p×P p×P p => digitV p t.1 t.2.1 t.2.2) ∘ f := by
    funext t
    simp [basePoint,Ydigits,digitV,liftV,f,Function.comp_apply,Nat.cast_add,Nat.cast_mul]
  rw [he]
  exact (digitV_bijective p).comp hf

#print axioms base_y_bijective
end UniversalFuglede
