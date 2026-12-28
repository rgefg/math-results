import UniversalDefs

namespace UniversalFuglede
/-- Embedding cyclic n as multiples of m in cyclic k=n*m. -/
def scaleHom (n m k : ℕ) (hk : k = n*m) : ZMod n →+ ZMod k :=
  ZMod.lift n ⟨(AddMonoidHom.mulLeft (m : ZMod k)).comp (Int.castAddHom _), by
    change (m:ZMod k) * ((n:ℤ):ZMod k) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_comm, ← hk, ZMod.natCast_self]⟩

theorem scale_apply (n m k : ℕ) (hk : k = n*m) [NeZero n] (x : ZMod n) :
    scaleHom n m k hk x = (m:ZMod k) * (x.val : ZMod k) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
  rw [scaleHom,ZMod.lift_coe]
  change (m:ZMod k)*((x.val:ℤ):ZMod k) = (m:ZMod k)*x.val
  rw [Int.cast_natCast]

theorem scale_val (n m k : ℕ) (hk : k = n*m) [NeZero n] (hm : 0 < m) (x : ZMod n) :
    (scaleHom n m k hk x).val = m*x.val := by
  rw [scale_apply,← Nat.cast_mul,ZMod.val_natCast_of_lt]
  rw [hk,Nat.mul_comm n m]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hm

theorem scale_inj (n m k : ℕ) (hk : k = n*m) [NeZero n] (hm : 0 < m) :
    Function.Injective (scaleHom n m k hk) := by
  intro x y h
  apply ZMod.val_injective n
  have hv := congrArg ZMod.val h
  rw [scale_val _ _ _ hk hm,scale_val _ _ _ hk hm] at hv
  exact Nat.eq_of_mul_eq_mul_left hm hv

theorem scale_range (n m k : ℕ) (hk : k = n*m) [NeZero n] [NeZero k] (hm : 0 < m)
    (z : ZMod k) (hz : z.val % m = 0) :
    ∃ x, scaleHom n m k hk x = z := by
  have hlt : z.val / m < n := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [← hk]
    exact ZMod.val_lt z
  use (z.val/m : ℕ)
  apply ZMod.val_injective k
  rw [scale_val _ _ _ hk hm,ZMod.val_natCast_of_lt hlt]
  have h := Nat.mod_add_div z.val m
  omega

variable (p : ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

def embV : R p →+ V p :=
  scaleHom (p^2) p (p^3) (by ring)
def embU : R p →+ U p :=
  scaleHom (p^2) (p^2) (p^4) (by ring)

theorem embV_apply (x : R p) : embV p x = (p:V p)*(x.val:V p) :=
  scale_apply _ _ _ _ _

theorem embU_apply (x : R p) : embU p x = (p:U p)^2*(x.val:U p) := by
  rw [embU,scale_apply,Nat.cast_pow]

theorem embV_inj : Function.Injective (embV p) :=
  scale_inj _ _ _ _ (Fact.out : p.Prime).pos
theorem embU_inj : Function.Injective (embU p) :=
  scale_inj _ _ _ _ (Nat.pow_pos (Fact.out : p.Prime).pos)

theorem redV_embV (x : R p) : redV p (embV p x) = 0 := by
  simp [embV_apply,ZMod.natCast_self]

theorem redV_val (z : V p) : (redV p z).val = z.val % p := by
  rw [redV,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

theorem embV_range (z : V p) (hz : redV p z = 0) : ∃ x, embV p x = z := by
  apply scale_range (p^2) p (p^3) (by ring) (Fact.out : p.Prime).pos z
  have hh := congrArg ZMod.val hz
  rw [redV_val,ZMod.val_zero] at hh
  exact hh

theorem redV_toV (x : U p) : redV p (toV p x) = redU p x := by
  change (redV p).comp (toV p) x = redU p x
  rw [RingHom.ext_zmod ((redV p).comp (toV p)) (redU p)]

theorem toRV_toV (x : U p) : toRV p (toV p x) = toR p x := by
  change (toRV p).comp (toV p) x = toR p x
  rw [RingHom.ext_zmod ((toRV p).comp (toV p)) (toR p)]

theorem toRV_embV (x : R p) : toRV p (embV p x) = (p:R p)*x := by
  rw [embV_apply,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]

theorem toV_shift (c : P p) : toV p (shiftU p c) = 0 := by
  simp [shiftU,← Nat.cast_pow,ZMod.natCast_self]

theorem embV_toR (u : U p) : embV p (toR p u) = (p:V p)*toV p u := by
  rw [embV_apply]
  have heu : (p:V p) * ((toR p u).val : V p) =
      (p:V p)*(u.val : V p) := by
    have hr : (toR p u).val = u.val % (p^2) := by
      rw [toR,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    rw [hr,← Nat.cast_mul,← Nat.cast_mul]
    apply (ZMod.eq_iff_modEq_nat _).2
    change p*(u.val % p^2) % p^3 = (p*u.val)%p^3
    conv_lhs => rw [show p^3 = p*(p^2) by ring,Nat.mul_mod_mul_left,Nat.mod_mod]
    rw [show p^3 = p*(p^2) by ring,Nat.mul_mod_mul_left]
  rw [heu,toV,ZMod.castHom_apply,ZMod.cast_eq_val]

theorem embV_red (x : R p) : toRV p (embV p x) = (p:R p)*lift p (red p x) := by
  rw [toRV_embV]
  have he := mul_eq_of_red_eq p (red_lift p (red p x)).symm
  exact he

theorem embU_digit (b c : P p) :
    embU p (lift p b + (p:R p)*lift p c) = blockU p b c := by
  rw [embU_apply,digit_val, Nat.cast_add,Nat.cast_mul,blockU,shiftU]
  unfold liftU
  ring

theorem toV_embU (x : R p) : toV p (embU p x) = embV p ((p:R p)*x) := by
  rw [embU_apply,map_mul,map_pow,map_natCast,map_natCast,embV_apply]
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  rw [ZMod.val_mul, ZMod.val_natCast_of_lt (by nlinarith [(Fact.out : p.Prime).one_lt] : p < p^2)]
  change (p^2*x.val)%p^3 = (p*((p*x.val)%p^2))%p^3
  rw [show p^3 = p*(p^2) by ring,Nat.mul_mod_mul_left,Nat.mod_mod]
  rw [show p^2*x.val = p*(p*x.val) by ring,Nat.mul_mod_mul_left]

#print axioms embU_digit
end UniversalFuglede
