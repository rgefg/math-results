import UniversalLayerHistogram

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

theorem small_layer_mul_inj (d:ℕ) (hL:L=p^d) (hd:4≤d)
    (u:ZG p L) (hu:projL p L u≠0)
    (x y:LayerId L) (hx:p^3*x.val<L) (hy:p^3*y.val<L)
    (he:x*layerIndex p L u=y*layerIndex p L u) : x=y := by
  let q:=layerIndex p L u
  have hdiv : (q.val.gcd L) ∣ p^d := by rw [← hL];exact Nat.gcd_dvd_right _ _
  obtain ⟨j,hj,hg⟩ := (Nat.dvd_prime_pow (Fact.out:p.Prime)).1 hdiv
  have jd:j≤3 := by
    by_contra H
    have hpdiv : p^4∣p^j := pow_dvd_pow _ (by omega)
    have hqdiv : p^4∣q.val := dvd_trans (hg.symm ▸ hpdiv) (Nat.gcd_dvd_left _ _)
    have hLdiv : p^4∣L := by rw [hL];exact pow_dvd_pow _ hd
    have Hq : q.val=u.val%L := by unfold q layerIndex;rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    rw [Hq,Nat.dvd_mod_iff hLdiv] at hqdiv
    apply hu
    apply ZMod.val_injective (p^4)
    rw [projL,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,Nat.mod_eq_zero_of_dvd hqdiv,ZMod.val_zero]
  change x*q=y*q at he
  have H1 : x*(q*q⁻¹)=y*(q*q⁻¹) := by
    rw [← mul_assoc,← mul_assoc,he]
  rw [ZMod.mul_inv_eq_gcd,hg,Nat.cast_pow] at H1
  have H2 : (p:LayerId L)^3*x=(p:LayerId L)^3*y := by
    calc
      _ = (p:LayerId L)^(3-j)*(x*(p:LayerId L)^j) := by
        rw [mul_comm x _,← mul_assoc,← pow_add,show 3-j+j=3 by omega]
      _ = (p:LayerId L)^(3-j)*(y*(p:LayerId L)^j) := by rw [H1]
      _ = _ := by rw [mul_comm y _,← mul_assoc,← pow_add,show 3-j+j=3 by omega]
  have hh:=congrArg ZMod.val H2
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,
    ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hh
  exact ZMod.val_injective L (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out:p.Prime).pos _) hh)

/-- Exact histogram isolation of nonvertical characters. Background
layers use the horizontal complement; all marked indices are small. -/
theorem nonvertical_unbalanced (d:ℕ) (hL:L=p^d) (hd:4≤d)
    (M:Finset (LayerId L)) (T:LayerId L→Finset (H p))
    (hsmall:∀ l∈M,p^3*l.val<L) (hback:∀ l∉M,T l=line p 0)
    (f:G p L) (hf:projL p L f.1≠0)
    (hw:∃ l∈M,¬CycloZero p (T l) (projH p L f)) :
    ¬CycloZeroG p L (layerSet p L T) f := by
  classical
  obtain ⟨l,hl,hbad⟩:=hw
  unfold CycloZero at hbad; push_neg at hbad
  obtain ⟨a,k,hne⟩:=hbad
  let t := embL p L a+(l.val:ZG p L)*f.1
  have D : deltaSlice p L (T l) l f t k ≠ 0 := by
    unfold deltaSlice t
    have he : embL p L a+(l.val:ZG p L)*f.1+upperG p L k =
        embL p L (a+shiftU p k)+(l.val:ZG p L)*f.1 := by unfold upperG;rw [map_add];abel
    rw [he,sliceCount_cast,sliceCount_cast]
    intro h
    apply hne
    omega
  have Dother (j:LayerId L) (hj:j≠l) : deltaSlice p L (T j) j f t k=0 := by
    by_cases hm:j∈M
    · have hneq : j*layerIndex p L f.1 ≠ l*layerIndex p L f.1 :=
        fun h=>hj (small_layer_mul_inj p L d hL hd f.1 hf j l (hsmall j hm) (hsmall l hl) h)
      have ht : layerIndex p L t=l*layerIndex p L f.1 := by
        unfold t
        rw [map_add,map_mul,map_natCast,layerIndex_embL,zero_add,ZMod.natCast_zmod_val]
      have ht' : layerIndex p L (t+upperG p L k)=l*layerIndex p L f.1 := by rw [map_add,layerIndex_upperG,add_zero,ht]
      have ha : sliceCount p L (T j) j f t=0 :=
        slice_zero_of_residue p L (layerIndex p L) (T j) j f t _ (fun x _=>layerIndex_phase p L j x f) (by rw [ht];exact Ne.symm hneq)
      have hb : sliceCount p L (T j) j f (t+upperG p L k)=0 :=
        slice_zero_of_residue p L (layerIndex p L) (T j) j f _ _ (fun x _=>layerIndex_phase p L j x f) (by rw [ht'];exact Ne.symm hneq)
      simp [deltaSlice,ha,hb]
    · rw [hback j hm]
      apply balanced_delta
      exact horizontal_zero_nonvertical p _ hf
  intro hc
  have H := hc t k
  have He : (countG p L (layerSet p L T) f t:ℤ)-(countG p L (layerSet p L T) f (t+upperG p L k):ℤ)=0 := by rw [H,sub_self]
  rw [countG_delta,Finset.sum_eq_single l] at He
  · exact D He
  · intro j _ hj;exact Dother j hj
  · simp

#print axioms nonvertical_unbalanced
end UniversalFuglede
