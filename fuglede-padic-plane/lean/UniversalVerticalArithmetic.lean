import UniversalNonverticalLift

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

abbrev PL := ZMod (p*L)
def rho : ZG p L →+* PL p L :=
  ZMod.castHom (show p*L∣p^4*L by use p^3;ring) _
def redPL : PL p L →+* P p := ZMod.castHom (dvd_mul_right _ _) _

theorem rho_emb_p (x:U p) : rho p L (embL p L ((p:U p)*x))=0 := by
  have H : (p:U p)*x=x*projL p L (p:ZG p L) := by rw [map_natCast,mul_comm]
  rw [H,← embL_mul,map_mul,embL_apply,map_mul,map_natCast,map_natCast,map_natCast]
  have h : (L:PL p L)*(p:PL p L)=0 := by rw [mul_comm (L:PL p L) (p:PL p L),← Nat.cast_mul,ZMod.natCast_self]
  calc
    _ = ((L:PL p L)*(p:PL p L))*(x.val:PL p L) := by ring
    _ = _ := by rw [h,zero_mul]

theorem rho_upper (k:P p) : rho p L (upperG p L k)=0 := by
  unfold upperG shiftU
  rw [show (p:U p)^3*liftU p k=(p:U p)*((p:U p)^2*liftU p k) by ring]
  exact rho_emb_p p L _

theorem rho_phase_vertical (l:LayerId L) (x:H p) (f:G p L)
    (hf:projL p L f.1=0) :
    rho p L (phaseG p L (layerPt p L l x) f) =
      (l.val:PL p L)*rho p L f.1 := by
  rw [phaseG_layer,map_add,map_mul,map_natCast]
  have H : phase p x (projH p L f)=(p:U p)*(liftVU p x.2*liftVU p f.2) := by
    simp [phase,projH,hf,mul_assoc]
  rw [H,rho_emb_p,zero_add]

theorem rho_cube_zero (ξ:ZG p L) (h:rho p L ξ=0) :
    (p:ZG p L)^3*ξ=0 := by
  have H:=congrArg ZMod.val h
  rw [rho,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,ZMod.val_zero] at H
  obtain ⟨w,hw⟩:=Nat.dvd_of_mod_eq_zero H
  rw [← ZMod.natCast_zmod_val ξ,hw,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = ((p:ZG p L)^4*(L:ZG p L))*(w:ZG p L) := by ring
    _ = _ := by rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem main_offset_zero (l:LayerId L) (h:p^3∣l.val) (ξ:ZG p L) (hξ:rho p L ξ=0) :
    (l.val:ZG p L)*ξ=0 := by
  obtain ⟨w,hw⟩:=h
  rw [hw,Nat.cast_mul,Nat.cast_pow]
  calc
    _ = (w:ZG p L)*((p:ZG p L)^3*ξ) := by ring
    _ = _ := by rw [rho_cube_zero p L ξ hξ,mul_zero]

theorem unit_PL (d:ℕ) (hL:L=p^d) (z:PL p L) (hz:redPL p L z≠0) : IsUnit z := by
  rw [← ZMod.natCast_zmod_val z,ZMod.isUnit_iff_coprime]
  have H : p*L=p^(d+1) := by rw [hL,pow_succ,Nat.mul_comm]
  -- using a generic coprimality lemma avoids rewriting the dependent ZMod type
  have Hcop : Nat.Coprime z.val p := by
    rw [Nat.coprime_comm,(Fact.out:p.Prime).coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
    intro h
    apply hz
    apply ZMod.val_injective p
    rw [redPL,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,h,ZMod.val_zero]
  have Hgen (n:ℕ) (h:n=p^(d+1)) (k:ℕ) (hk:Nat.Coprime k p) : Nat.Coprime k n := by
    rw [h];exact hk.pow_right _
  exact Hgen _ H _ Hcop

theorem rho_distinct_main (d:ℕ) (hL:L=p^d) (l:LayerId L) (hl:p∣l.val)
    (ξ:ZG p L) (hξ:rho p L ξ≠0) :
    (l.val:PL p L)*rho p L ξ≠rho p L ξ := by
  intro he
  have he' : ((l.val:PL p L)-1)*rho p L ξ=0 := by linear_combination he
  have hun : redPL p L ((l.val:PL p L)-1)≠0 := by
    obtain ⟨w,hw⟩:=hl
    rw [map_sub,map_one,map_natCast,hw,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have H := (unit_PL p L d hL _ hun).mul_left_cancel (he'.trans (mul_zero _).symm)
  exact hξ H

theorem upperG_one_ne : upperG p L (1:P p)≠0 := by
  intro h
  apply shiftU_one_ne p
  exact embL_inj p L (h.trans (map_zero _).symm)

theorem vertical_horizontal_count (l:LayerId L) (f:G p L) (hf:projL p L f.1=0) (t:ZG p L) :
    sliceCount p L (line p 0) l f t =
      if t=(l.val:ZG p L)*f.1 then p^4 else 0 := by
  classical
  have hz : ∀ x∈line p 0, phaseG p L (layerPt p L l x) f=(l.val:ZG p L)*f.1 := by
    intro x hx
    obtain ⟨a,rfl⟩:=(line_mem_iff p 0 x).1 hx
    rw [phaseG_layer,phase_line]
    simp [projH,hf]
  unfold sliceCount
  split
  · rename_i ht
    rw [Finset.filter_true_of_mem (fun x hx=>(hz x hx).trans ht.symm)]
    exact tile_complement_card p _ (tile_horizontal p)
  · rename_i ht
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm,he⟩:=Finset.mem_filter.mp hx
    exact ht (he.symm.trans (hz x hm))

theorem vertical_diagonal_delta (l:LayerId L) (f:G p L) (hf:Fv p (projH p L f)) (t:ZG p L) (k:P p) :
    deltaSlice p L (line p 1) l f t k=0 :=
  balanced_delta p L _ l f (diagonal_vertical_zero p _ hf) t k

theorem horizontal_delta_aligned (l:LayerId L) (f:G p L) (hf:projL p L f.1=0) (t:ZG p L)
    (ht:t=(l.val:ZG p L)*f.1) : deltaSlice p L (line p 0) l f t 1=(p^4:ℕ) := by
  unfold deltaSlice
  rw [vertical_horizontal_count p L l f hf,vertical_horizontal_count p L l f hf]
  have hne : t+upperG p L (1:P p)≠(l.val:ZG p L)*f.1 := by
    intro he
    apply upperG_one_ne p L
    rw [← ht] at he
    exact add_left_cancel (he.trans (add_zero t).symm)
  rw [if_pos ht,if_neg hne,Nat.cast_zero,sub_zero]

#print axioms rho_cube_zero
#print axioms rho_distinct_main
#print axioms vertical_horizontal_count
end UniversalFuglede
