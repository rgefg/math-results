import UniversalSquare
open scoped BigOperators
namespace UniversalFuglede
variable {K:Type*} [Field K] [CharZero K]
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

def squareProjFreq : SquareG p L →+ G p L where
  toFun x := (x.1,squareProjY p L x.2)
  map_zero' := by simp
  map_add' x y := by simp

def squareLiftFreq (x:G p L) : SquareG p L := (x.1,x.2.val)
theorem squareProj_lift (x:G p L) : squareProjFreq p L (squareLiftFreq p L x)=x := by
  apply Prod.ext
  · rfl
  · change squareProjY p L ((x.2.val:ℕ):ZG p L)=x.2
    rw [map_natCast,ZMod.natCast_zmod_val]
theorem squareLift_inj : Function.Injective (squareLiftFreq p L) := fun x y h=>by
  rw [← squareProj_lift p L x,← squareProj_lift p L y,h]

def squarePhase (x f:SquareG p L) : ZG p L := x.1*f.1+x.2*f.2

theorem squareEmbY_proj (x:ZG p L) :
    squareEmbY p L (squareProjY p L x)=((p*L:ℕ):ZG p L)*x := by
  rw [squareEmbY_apply]
  have h : (squareProjY p L x).val=x.val%p^3 := by
    rw [squareProjY,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [h,← Nat.cast_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul]
  apply (ZMod.eq_iff_modEq_nat _).2
  change (p*L)*(x.val%p^3)%(p^4*L)=(p*L)*x.val%(p^4*L)
  have H (n:ℕ) : (p*L)*(n%p^3)%(p^4*L)=(p*L)*n%(p^4*L) := by
    rw [show p^4*L=(p*L)*p^3 by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact H x.val

theorem squareEmbY_mul (x:V p) (f:ZG p L) :
    squareEmbY p L x*f=squareEmbY p L (x*squareProjY p L f) := by
  calc
    _ = ((p*L:ℕ):ZG p L)*((x.val:ZG p L)*f) := by rw [squareEmbY_apply];ring
    _ = squareEmbY p L (squareProjY p L ((x.val:ZG p L)*f)) := (squareEmbY_proj p L _).symm
    _ = _ := by rw [map_mul,map_natCast,ZMod.natCast_zmod_val]

theorem phase_restrict (x:G p L) (f:SquareG p L) :
    squarePhase p L (squareEmbed p L x) f=phaseG p L x (squareProjFreq p L f) := by
  change x.1*f.1+squareEmbY p L x.2*f.2=x.1*f.1+(L:ZG p L)*(p:ZG p L)*(x.2.val:ZG p L)*((squareProjY p L f.2).val:ZG p L)
  rw [squareEmbY_mul,squareEmbY_apply]
  have H : (((x.2*squareProjY p L f.2).val:ℕ):ZG p L)*(p*L:ℕ)=
      (x.2.val:ZG p L)*((squareProjY p L f.2).val:ZG p L)*(p*L:ℕ) := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
    apply (ZMod.eq_iff_modEq_nat _).2
    rw [ZMod.val_mul]
    change (x.2.val*(squareProjY p L f.2).val%p^3)*(p*L)%(p^4*L)=
      x.2.val*(squareProjY p L f.2).val*(p*L)%(p^4*L)
    have Hr (n:ℕ) : (n%p^3)*(p*L)%(p^4*L)=n*(p*L)%(p^4*L) := by
      rw [show p^4*L=p^3*(p*L) by ring,Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,Nat.mod_mod]
    exact Hr (x.2.val*(squareProjY p L f.2).val)
  rw [Nat.cast_mul] at H
  -- all remaining products commute in the same ZMod
  rw [add_right_inj,Nat.cast_mul]
  linear_combination (norm:=ring) H

def squareCharSum (χ:PrimChar (p^4*L) K) (A:Finset (SquareG p L)) (f:SquareG p L) : K :=
  ∑ x∈A,χ.eval (squarePhase p L x f)

def SquareSpectrum (χ:PrimChar (p^4*L) K) (A B:Finset (SquareG p L)) : Prop :=
  A.card=B.card ∧ ∀ x∈B,∀ y∈B,x≠y→squareCharSum p L χ A (x-y)=0

theorem squareSet_card (A:Finset (G p L)) : (squareSet p L A).card=A.card := by
  unfold squareSet;rw [Finset.card_image_of_injective _ (squareEmbed_inj p L)]

theorem squareCharSum_embed (χ:PrimChar (p^4*L) K) (A:Finset (G p L)) (f:SquareG p L) :
    squareCharSum p L χ (squareSet p L A) f=charSumG p L χ A (squareProjFreq p L f) := by
  classical
  unfold squareCharSum squareSet charSumG
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    rw [phase_restrict]
  · intro a _ b _ h
    exact squareEmbed_inj p L h

theorem square_spectrum_lift (χ:PrimChar (p^4*L) K) (A B:Finset (G p L)) (h:CharSpectrumG p L χ A B) :
    ∃ D:Finset (SquareG p L),SquareSpectrum p L χ (squareSet p L A) D := by
  classical
  refine ⟨B.image (squareLiftFreq p L),?_⟩
  constructor
  · rw [squareSet_card,Finset.card_image_of_injective _ (squareLift_inj p L),h.1]
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    rw [squareCharSum_embed,map_sub,squareProj_lift,squareProj_lift]
    exact h.2 a ha b hb (fun he=>hxy (congrArg (squareLiftFreq p L) he))

theorem square_char_zero_freq (χ:PrimChar (p^4*L) K) (A:Finset (G p L)) :
    charSumG p L χ A 0=A.card := by
  unfold charSumG phaseG
  simp [χ.map_zero]

theorem square_spectrum_restrict (χ:PrimChar (p^4*L) K) (A:Finset (G p L)) (B:Finset (SquareG p L))
    (hne:A.Nonempty) (h:SquareSpectrum p L χ (squareSet p L A) B) :
    ∃ D:Finset (G p L),CharSpectrumG p L χ A D := by
  classical
  refine ⟨B.image (squareProjFreq p L),?_⟩
  have hinj : Set.InjOn (squareProjFreq p L) (↑B:Set (SquareG p L)) := by
    intro x hx y hy he
    by_contra hxy
    have H:=h.2 x hx y hy hxy
    rw [squareCharSum_embed,map_sub,he,sub_self,square_char_zero_freq] at H
    have hcard:=Finset.card_pos.mpr hne
    exact (Nat.cast_ne_zero.mpr hcard.ne') H
  constructor
  · rw [Finset.card_image_of_injOn hinj,← h.1,squareSet_card]
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    have hab:a≠b := fun he=>hxy (congrArg (squareProjFreq p L) he)
    have H:=h.2 a ha b hb hab
    rwa [squareCharSum_embed,map_sub] at H

#print axioms phase_restrict
#print axioms square_spectrum_lift
#print axioms square_spectrum_restrict
end UniversalFuglede
