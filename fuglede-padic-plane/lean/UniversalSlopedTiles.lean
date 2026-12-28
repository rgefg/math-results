import UniversalLineTiles

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

@[simp] theorem redU_Xi (i:P p) : redU p (Xi p i)=i := by
  by_cases hi : i=0
  · subst i
    simp [Xi, ZMod.natCast_self]
  · by_cases h1 : i=1
    · subst i
      simp [Xi,zero_ne_one.symm, ZMod.natCast_self,redU_lift]
    · simp [Xi,hi,h1,redU_lift]
@[simp] theorem redU_baseX (i j k:P p) :
    redU p (basePoint p i j k).1=i := by
  simp [basePoint,ZMod.natCast_self,redU_Xi]

theorem base_y_digit (i j k:P p) :
    (basePoint p i j k).2=digitV p j (j-i) k := by
  simp [basePoint,Ydigits,digitV,liftV,Nat.cast_add,Nat.cast_mul]

theorem base_x_toV (i j k:P p) :
    toV p (basePoint p i j k).1 =
      toV p (Xi p i)+(p:V p)*(si p i:V p)*(Ydigits p i j:V p) := by
  simp [basePoint,toV_liftU]

@[simp] theorem red_toR (x:U p) : red p (toR p x)=redU p x := by
  change (red p).comp (toR p) x = redU p x
  rw [RingHom.ext_zmod ((red p).comp (toR p)) (redU p)]
@[simp] theorem red_toRV (x:V p) : red p (toRV p x)=redV p x := by
  change (red p).comp (toRV p) x = redV p x
  rw [RingHom.ext_zmod ((red p).comp (toRV p)) (redV p)]

/-- Slope p*c projection has easily inverted first and second digits. -/
theorem slope_p_low (i j k c:P p) :
    toRV p (linProj p ((p:V p)*liftV p c) (basePoint p i j k)) =
    lift p j+(p:R p)*lift p (j-(1+c)*i) := by
  rw [linProj,map_sub,map_mul,map_mul,map_natCast,toRV_lift,base_y_digit,digitV_toR,toRV_toV]
  have hh : red p (lift p c * toR p (basePoint p i j k).1)=c*i := by
    simp [red_lift]
  have H : (p:R p)*(lift p c * toR p (basePoint p i j k).1) =
      (p:R p)*lift p (c*i) := mul_eq_of_red_eq p (hh.trans (red_lift p _).symm)
  rw [mul_assoc,H]
  have H2 : (p:R p)*(lift p (j-i)-lift p (c*i)) =
      (p:R p)*lift p (j-(1+c)*i) := by
    apply mul_eq_of_red_eq p
    simp [red_lift]
    ring
  rw [← H2]
  ring

theorem slope_p_proj_bijective (c:P p) (hc:1+c≠0) :
    Function.Bijective (fun t:P p×P p×P p =>
      linProj p ((p:V p)*liftV p c) (basePoint p t.1 t.2.1 t.2.2)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Fintype.card_prod,ZMod.card,pow_succ,Nat.mul_assoc]⟩
  intro ⟨i,j,k⟩ ⟨a,b,h⟩ he
  change linProj p ((p:V p)*liftV p c) (basePoint p i j k) =
    linProj p ((p:V p)*liftV p c) (basePoint p a b h) at he
  have H := congrArg (toRV p) he
  rw [slope_p_low,slope_p_low] at H
  have Hj := congrArg (red p) H
  simp [red_lift,red_p] at Hj
  subst b
  have Hd := digit_injective p j H
  have Hia : i=a := by
    apply mul_left_cancel₀ hc
    have hd' := congrArg (fun x:P p => j-x) Hd
    simpa using hd'
  subst a
  unfold linProj at he
  rw [base_x_toV,base_x_toV] at he
  have hy : (basePoint p i j k).2=(basePoint p i j h).2 := sub_left_inj.mp he
  rw [base_y_digit,base_y_digit] at hy
  have Hk : (j,j-i,k)=(j,j-i,h) := digitV_injective p hy
  have Hkk : k=h := congrArg (fun x:(P p×P p×P p)=>x.2.2) Hk
  subst h
  rfl

theorem tile_slope_p (c:P p) (hc:1+c≠0) :
    TilePair p (base p) (line p ((p:V p)*liftV p c)) :=
  tile_line_of_proj p _ (slope_p_proj_bijective p c hc)

@[simp] theorem toV_liftRU (w:R p) : toV p (liftRU p w)=liftRV p w := by
  unfold liftRU liftRV; rw [map_natCast]
@[simp] theorem redU_liftRU (w:R p) : redU p (liftRU p w)=red p w := by
  unfold liftRU
  rw [map_natCast]
  unfold red
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

theorem cube_red (x:U p) : (p:U p)^3*x=shiftU p (redU p x) := by
  unfold shiftU liftU
  have h : (redU p x).val=x.val%p := by
    rw [redU,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [h]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change p^3*x.val%p^4=p^3*(x.val%p)%p^4
  have general (n:ℕ) : p^3*n%p^4=p^3*(n%p)%p^4 := by
    rw [show p^4=p^3*p by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact general x.val

theorem F2_diag_support (f:H p) (h:F2 p f) : ¬ CycloZero p (line p 1) f := by
  obtain ⟨w,hw,hx,hy⟩ := h
  apply not_cyclo_line p
  rw [one_mul,hx,hy]
  have H : -(p:V p)*liftRV p w=toV p (-(p:U p)*liftRU p w) := by simp
  rw [H,embVU_toV]
  ring

theorem F3_unit_support (f:H p) (c:P p) (w:R p)
    (hc:c≠0) (hneq:red p w≠c) (hw:red p w≠0)
    (hx:f.1=shiftU p c) (hy:f.2=(p:V p)*liftRV p w) :
    ∃ T : Finset (H p),TilePair p (base p) T ∧ ¬ CycloZero p T f := by
  let s := -c/(red p w)
  have hmul : s*red p w = -c := div_mul_cancel₀ _ hw
  have hs : 1+s≠0 := by
    intro h
    have Hs : s=-1 := by
      apply add_left_cancel (a:=(1:P p))
      simpa using h
    rw [Hs,neg_one_mul] at hmul
    exact hneq (neg_injective hmul)
  refine ⟨line p ((p:V p)*liftV p s),tile_slope_p p s hs,?_⟩
  apply not_cyclo_line p
  rw [hx,hy]
  have he : (p:V p)*liftV p s*((p:V p)*liftRV p w) =
      toV p ((p:U p)^2*liftU p s*liftRU p w) := by simp [map_pow];ring
  rw [he,embVU_toV]
  unfold shiftU
  have H : (p:U p)*((p:U p)^2*liftU p s*liftRU p w) =
      (p:U p)^3*(liftU p s*liftRU p w) := by ring
  rw [H,← mul_add,cube_red]
  simp [redU_lift,redU_liftRU,hmul,liftU,shiftU]

#print axioms F2_diag_support
#print axioms F3_unit_support
#print axioms tile_slope_p
end UniversalFuglede
