import UniversalMarkers
import UniversalLayers

namespace UniversalFuglede
variable (p L : ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

abbrev hcN := Fintype.card (H p)
abbrev marksN := 4*hcN p

theorem hcN_pos : 0<hcN p := Fintype.card_pos

noncomputable def hIndex : H p ≃ Fin (hcN p) := Fintype.equivFin _

def pairLow (i : Fin (hcN p)) (j : Fin 2) : Fin (marksN p) :=
  ⟨2*i.val+j.val, by have hi:=i.isLt; have hj:=j.isLt; change _ < 4*hcN p; omega⟩
def pairHigh (i : Fin (hcN p)) (j : Fin 2) : Fin (marksN p) :=
  ⟨2*hcN p+2*i.val+j.val, by have hi:=i.isLt; have hj:=j.isLt; change _ < 4*hcN p; omega⟩

theorem pairLow_bound (i : Fin (hcN p)) (j : Fin 2) :
    (pairLow p i j).val < marksN p/2 := by
  have hi:=i.isLt;have hj:=j.isLt
  change 2*i.val+j.val < 4*hcN p/2; omega

theorem pairHigh_bound (i : Fin (hcN p)) (j : Fin 2) :
    marksN p/2≤(pairHigh p i j).val := by
  change 4*hcN p/2≤2*hcN p+2*i.val+j.val; omega

theorem pairLow_distinct (i : Fin (hcN p)) : pairLow p i 0≠pairLow p i 1 := by
  intro h
  have h' := congrArg Fin.val h
  change 2*i.val+0=2*i.val+1 at h'
  omega

theorem pairHigh_distinct (i : Fin (hcN p)) : pairHigh p i 0≠pairHigh p i 1 := by
  intro h
  have h' := congrArg Fin.val h
  change 2*hcN p+2*i.val+0=2*hcN p+2*i.val+1 at h'
  omega

noncomputable def markRep (i : Fin (marksN p)) : H p :=
  if hi : i.val<2*hcN p then
    (hIndex p).symm ⟨i.val/2,by omega⟩+(1,0)
  else
    (hIndex p).symm ⟨(i.val-2*hcN p)/2,by have h:=i.isLt; change _ < 4*hcN p at h; omega⟩

theorem markRep_low (h : H p) (j : Fin 2) :
    markRep p (pairLow p (hIndex p h) j)=h+(1,0) := by
  unfold markRep
  have hi := (hIndex p h).isLt
  have hj := j.isLt
  have hlt : (pairLow p (hIndex p h) j).val<2*hcN p := by
    change 2*(hIndex p h).val+j.val<2*hcN p
    omega
  rw [dif_pos hlt]
  congr 1
  have hval : ((⟨(pairLow p (hIndex p h) j).val/2,by omega⟩ : Fin (hcN p)))=hIndex p h := by
    apply Fin.ext
    change (2*(hIndex p h).val+j.val)/2=(hIndex p h).val
    omega
  rw [hval,Equiv.symm_apply_apply]

theorem markRep_high (h : H p) (j : Fin 2) :
    markRep p (pairHigh p (hIndex p h) j)=h := by
  unfold markRep
  have hi := (hIndex p h).isLt
  have hj := j.isLt
  have hlt : ¬ (pairHigh p (hIndex p h) j).val<2*hcN p := by
    change ¬ 2*hcN p+2*(hIndex p h).val+j.val<2*hcN p
    omega
  rw [dif_neg hlt]
  have hval : ((⟨((pairHigh p (hIndex p h) j).val-2*hcN p)/2,by have hh:=(pairHigh p (hIndex p h) j).isLt; change _ < 4*hcN p at hh;omega⟩ : Fin (hcN p)))=hIndex p h := by
    apply Fin.ext
    change (2*hcN p+2*(hIndex p h).val+j.val-2*hcN p)/2=(hIndex p h).val
    omega
  rw [hval,Equiv.symm_apply_apply]

noncomputable def reps (l : LayerId L) : H p :=
  if h : ∃ i, marker (marksN p) L i=l then markRep p (Classical.choose h) else 0

theorem reps_mark (hL : 16*width (marksN p)+20<L) (i : Fin (marksN p)) :
    reps p L (marker (marksN p) L i)=markRep p i := by
  classical
  unfold reps
  have hEx : ∃ j, marker (marksN p) L j=marker (marksN p) L i := ⟨i,rfl⟩
  rw [dif_pos hEx]
  congr 1
  exact marker_injective _ _ hL (Classical.choose_spec hEx)

theorem reps_unmarked (l : LayerId L) (h : ¬∃ i, marker (marksN p) L i=l) :
    reps p L l=0 := by
  classical
  simp [reps,h]

theorem embL_one : embL p L (1:U p)=(L:ZG p L) := by
  haveI : Fact (1<p^4) := ⟨by
    have hp := (Fact.out:p.Prime).one_lt
    exact one_lt_pow₀ hp (by decide)⟩
  rw [embL_apply,ZMod.val_one,Nat.cast_one,mul_one]

theorem layer_diff_noborrow (m r : LayerId L) (h : H p) (hm : r.val≤m.val) :
    layerPt p L m h-layerPt p L (m-r) 0=layerPt p L r h := by
  apply Prod.ext
  · change embL p L h.1+(m.val:ZG p L)-(embL p L 0+((m-r).val:ZG p L))=embL p L h.1+(r.val:ZG p L)
    rw [map_zero,zero_add,ZMod.val_sub hm,Nat.cast_sub hm]
    abel
  · change h.2-0=h.2
    exact sub_zero _

theorem layer_diff_borrow (m r : LayerId L) (h : H p) (hm : m.val<r.val) :
    layerPt p L m (h+(1,0))-layerPt p L (m-r) 0=layerPt p L r h := by
  have hne : r-m≠0 := by
    intro he
    have hh := congrArg ZMod.val (sub_eq_zero.mp he)
    omega
  haveI : NeZero (r-m) := ⟨hne⟩
  have hval : (m-r).val=L-(r.val-m.val) := by
    rw [← neg_sub,ZMod.val_neg_of_ne_zero,ZMod.val_sub hm.le]
  apply Prod.ext
  · change embL p L (h.1+1)+(m.val:ZG p L)-
        (embL p L 0+((m-r).val:ZG p L))=embL p L h.1+(r.val:ZG p L)
    rw [map_add,map_zero,zero_add,embL_one,hval,Nat.cast_sub (by have hv:=ZMod.val_lt r;omega),
      Nat.cast_sub hm.le]
    ring
  · change h.2+0-0=h.2
    simp

/-- One representative per layer is enough to cover every nonzero quotient
difference; its values are prescribed by deterministic marker pairs. -/
theorem representative_cover (hL : 16*width (marksN p)+20<L) (z : G p L)
    (hz : layerIndex p L z.1≠0) :
    ∃ m n : LayerId L, layerPt p L m (reps p L m)-layerPt p L n (reps p L n)=z := by
  classical
  obtain ⟨⟨r,h⟩,he⟩ := (layerPt_bijective p L).2 z
  change layerPt p L r h=z at he
  have hr : r≠0 := by rw [← he,layerIndex_layerPt] at hz; exact hz
  by_cases hcase : 2*r.val≤L
  · let i := pairHigh p (hIndex p h) 0
    let j := pairHigh p (hIndex p h) 1
    have hchoice := marker_pair_hit (marksN p) L hL i j (pairHigh_distinct p _) r hr
    have aux (b : Fin 2) (hun : ¬∃ k, marker (marksN p) L k=marker (marksN p) L (pairHigh p (hIndex p h) b)-r) :
        ∃ m n : LayerId L, layerPt p L m (reps p L m)-layerPt p L n (reps p L n)=z := by
      let m := marker (marksN p) L (pairHigh p (hIndex p h) b)
      use m,m-r
      have hhigh := marker_high _ _ hL (pairHigh p (hIndex p h) b) (pairHigh_bound p _ _)
      have hm : r.val≤m.val := by dsimp [m]; omega
      rw [reps_unmarked p L _ hun]
      rw [show reps p L m=h by rw [reps_mark p L hL,markRep_high]]
      exact (layer_diff_noborrow p L m r h hm).trans he
    exact hchoice.elim (aux 0) (aux 1)
  · let i := pairLow p (hIndex p h) 0
    let j := pairLow p (hIndex p h) 1
    have hchoice := marker_pair_hit (marksN p) L hL i j (pairLow_distinct p _) r hr
    have aux (b : Fin 2) (hun : ¬∃ k, marker (marksN p) L k=marker (marksN p) L (pairLow p (hIndex p h) b)-r) :
        ∃ m n : LayerId L, layerPt p L m (reps p L m)-layerPt p L n (reps p L n)=z := by
      let m := marker (marksN p) L (pairLow p (hIndex p h) b)
      use m,m-r
      have hlow := marker_low _ _ hL (pairLow p (hIndex p h) b) (pairLow_bound p _ _)
      have hm : m.val<r.val := by dsimp [m]; omega
      rw [reps_unmarked p L _ hun]
      rw [show reps p L m=h+(1,0) by rw [reps_mark p L hL,markRep_low]]
      exact (layer_diff_borrow p L m r h hm).trans he
    exact hchoice.elim (aux 0) (aux 1)

#print axioms representative_cover
end UniversalFuglede
