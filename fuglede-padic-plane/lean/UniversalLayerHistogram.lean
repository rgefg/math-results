import UniversalHorizontal

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

noncomputable def sliceCount (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) : ℕ :=
  (T.filter (fun x=>phaseG p L (layerPt p L l x) f=t)).card

theorem countG_sum (T:LayerId L→Finset (H p)) (f:G p L) (t:ZG p L) :
    countG p L (layerSet p L T) f t=∑ l:LayerId L,sliceCount p L (T l) l f t := by
  classical
  let S : LayerId L→Finset (H p) := fun l=>(T l).filter (fun x=>phaseG p L (layerPt p L l x) f=t)
  have H : (layerSet p L T).filter (fun x=>phaseG p L x f=t)=layerSet p L S := by
    ext x
    rw [Finset.mem_filter,layerSet_mem,layerSet_mem]
    constructor
    · rintro ⟨⟨l,u,hu,rfl⟩,he⟩
      exact ⟨l,u,Finset.mem_filter.mpr ⟨hu,he⟩,rfl⟩
    · rintro ⟨l,u,hu,rfl⟩
      obtain ⟨h,he⟩:=Finset.mem_filter.mp hu
      exact ⟨⟨l,u,h,rfl⟩,he⟩
  rw [countG,H,layerSet_card]
  rfl

theorem sliceCount_cast (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:U p) :
    sliceCount p L T l f (embL p L t + (l.val:ZG p L)*f.1) =
    countPhase p T (projH p L f) t := by
  classical
  unfold sliceCount countPhase
  have H : T.filter (fun x=>phaseG p L (layerPt p L l x) f=embL p L t+(l.val:ZG p L)*f.1) =
      T.filter (fun x=>phase p x (projH p L f)=t) := by
    ext x
    simp only [Finset.mem_filter,phaseG_layer,add_right_inj]
    constructor
    · rintro ⟨hx,he⟩;exact ⟨hx,embL_inj p L (add_right_cancel he)⟩
    · rintro ⟨hx,he⟩;exact ⟨hx,congrArg (fun a:U p => embL p L a+(l.val:ZG p L)*f.1) he⟩
  rw [H]

theorem sliceCount_zero_of_no_cast (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L)
    (h:¬∃ a:U p,t=embL p L a+(l.val:ZG p L)*f.1) :
    sliceCount p L T l f t=0 := by
  classical
  unfold sliceCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  apply h
  exact ⟨phase p x (projH p L f),he.symm.trans (phaseG_layer p L l x f)⟩

theorem balanced_slice (T:Finset (H p)) (l:LayerId L) (f:G p L)
    (h:CycloZero p T (projH p L f)) (t:ZG p L) (k:P p) :
    sliceCount p L T l f t=sliceCount p L T l f (t+upperG p L k) := by
  classical
  by_cases H:∃ a:U p,t=embL p L a+(l.val:ZG p L)*f.1
  · obtain ⟨a,rfl⟩:=H
    have he : embL p L a+(l.val:ZG p L)*f.1+upperG p L k =
        embL p L (a+shiftU p k)+(l.val:ZG p L)*f.1 := by unfold upperG;rw [map_add];abel
    rw [he,sliceCount_cast,sliceCount_cast,h a k]
  · have H' : ¬ ∃ a:U p,t+upperG p L k=embL p L a+(l.val:ZG p L)*f.1 := by
      rintro ⟨a,ha⟩
      apply H
      use a-shiftU p k
      rw [map_sub]
      unfold upperG at ha
      linear_combination ha
    rw [sliceCount_zero_of_no_cast p L T l f t H,sliceCount_zero_of_no_cast p L T l f _ H']

theorem layerIndex_upperG (k:P p) : layerIndex p L (upperG p L k)=0 := by
  simp [upperG]
theorem layerIndex_phase (l:LayerId L) (x:H p) (f:G p L) :
    layerIndex p L (phaseG p L (layerPt p L l x) f) = l*layerIndex p L f.1 := by
  rw [phaseG_layer,map_add,map_mul,map_natCast,layerIndex_embL,zero_add,ZMod.natCast_zmod_val]

theorem slice_zero_of_residue {J:Type*} [CommRing J]
    (ρ:ZG p L→+*J) (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) (v:J)
    (h:∀ x∈T,ρ (phaseG p L (layerPt p L l x) f)=v) (hne:ρ t≠v) :
    sliceCount p L T l f t=0 := by
  classical
  unfold sliceCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hm,he⟩:=Finset.mem_filter.mp hx
  apply hne
  rw [← he,h x hm]

theorem sliceCount_le (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) :
    sliceCount p L T l f t≤T.card := by
  classical
  unfold sliceCount;exact Finset.card_le_card (Finset.filter_subset _ _)

noncomputable def deltaSlice (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) (k:P p) : ℤ :=
  (sliceCount p L T l f t:ℤ)-(sliceCount p L T l f (t+upperG p L k):ℤ)

theorem countG_delta (T:LayerId L→Finset (H p)) (f:G p L) (t:ZG p L) (k:P p) :
    (countG p L (layerSet p L T) f t:ℤ)-(countG p L (layerSet p L T) f (t+upperG p L k):ℤ)=
      ∑ l:LayerId L,deltaSlice p L (T l) l f t k := by
  rw [countG_sum,countG_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  rfl

theorem balanced_delta (T:Finset (H p)) (l:LayerId L) (f:G p L)
    (h:CycloZero p T (projH p L f)) (t:ZG p L) (k:P p) :
    deltaSlice p L T l f t k=0 := by
  unfold deltaSlice
  rw [balanced_slice p L T l f h t k,sub_self]

theorem delta_le (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) (k:P p) :
    deltaSlice p L T l f t k ≤ (T.card:ℤ) := by
  unfold deltaSlice
  have H:=sliceCount_le p L T l f t
  omega
theorem delta_ge (T:Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) (k:P p) :
    -(T.card:ℤ) ≤ deltaSlice p L T l f t k := by
  unfold deltaSlice
  have H:=sliceCount_le p L T l f (t+upperG p L k)
  omega

theorem layer_uniform_horizontal :
    layerSet p L (fun _=>line p 0) = Finset.univ.image (fun x:ZG p L => ((x,0):G p L)) := by
  classical
  ext x
  rw [layerSet_mem]
  constructor
  · rintro ⟨l,y,hy,rfl⟩
    obtain ⟨u,rfl⟩:=(line_mem_iff p 0 y).1 hy
    exact Finset.mem_image.mpr ⟨(layerPt p L l (linePoint p 0 u)).1,Finset.mem_univ _,by simp [layerPt,linePoint]⟩
  · intro hx
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨⟨l,y⟩,he⟩:=(layerPt_bijective p L).2 ((u,0):G p L)
    have H : y.2=0 := congrArg (fun x:G p L=>x.2) he
    refine ⟨l,y,?_,he.symm⟩
    exact (line_mem_iff p 0 y).2 ⟨y.1,Prod.ext rfl (by simpa [linePoint] using H)⟩

theorem uniform_count (f:G p L) (t:ZG p L) :
    countG p L (layerSet p L (fun _=>line p 0)) f t = linearCount (p^4*L) f.1 t := by
  classical
  rw [layer_uniform_horizontal]
  unfold countG linearCount
  have H : (Finset.univ.image (fun x:ZG p L=>((x,0):G p L))).filter (fun x=>phaseG p L x f=t) =
      (Finset.univ.filter (fun x:ZG p L=>x*f.1=t)).image (fun x=>((x,0):G p L)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩;exact ⟨a,by simpa [phaseG,ZMod.val_zero] using h,rfl⟩
    · rintro ⟨a,ha,rfl⟩;exact ⟨⟨a,rfl⟩,by simpa [phaseG,ZMod.val_zero] using ha⟩
  rw [H,Finset.card_image_of_injective]
  intro x y h;exact congrArg Prod.fst h

theorem upperG_pow (d:ℕ) (hL:L=p^d) (k:P p) :
    upperG p L k=(p:ZG p L)^(d+3)*(k.val:ZG p L) := by
  rw [upperG,embL_apply,shiftU,liftU]
  have H : ((p:U p)^3*(k.val:U p)).val=p^3*k.val := by
    rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt]
    rw [show p^4=p^3*p by ring]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) (pow_pos (Fact.out:p.Prime).pos _)
  rw [H,Nat.cast_mul,Nat.cast_pow]
  have HL : (L:ZG p L)=(p:ZG p L)^d := by simpa only [Nat.cast_pow] using congrArg (fun m:ℕ => (m:ZG p L)) hL
  rw [HL,← mul_assoc,← pow_add]

theorem background_zero (d:ℕ) (hL:L=p^d) (f:G p L) (hf:f.1≠0) :
    CycloZeroG p L (layerSet p L (fun _=>line p 0)) f := by
  intro t k
  rw [uniform_count,uniform_count,upperG_pow p L d hL]
  apply linear_balance
  have H : p^4*L=p^(d+3+1) := by rw [hL,← pow_add];congr 1;omega
  exact mul_contains_top p (d+3) _ H f.1 hf k

#print axioms countG_sum
#print axioms balanced_slice
#print axioms background_zero
end UniversalFuglede
