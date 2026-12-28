import UniversalVerticalArithmetic

open scoped BigOperators
namespace UniversalFuglede
variable (p L:ℕ) [Fact p.Prime] [NeZero L]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

noncomputable def corr (T:LayerId L→Finset (H p)) (l:LayerId L) (f:G p L) (t:ZG p L) (k:P p) : ℤ :=
  deltaSlice p L (T l) l f t k-deltaSlice p L (line p 0) l f t k

theorem correction_zero (d:ℕ) (hL:L=p^d) (M:Finset (LayerId L)) (T:LayerId L→Finset (H p))
    (hb:∀ l∉M,T l=line p 0) (f:G p L) (hf:f.1≠0)
    (hc:CycloZeroG p L (layerSet p L T) f) (t:ZG p L) (k:P p) :
    ∑ l∈M,corr p L T l f t k=0 := by
  classical
  have H1 : ∑ l:LayerId L,deltaSlice p L (T l) l f t k=0 := by
    rw [← countG_delta,hc t k,sub_self]
  have H2 : ∑ l:LayerId L,deltaSlice p L (line p 0) l f t k=0 := by
    rw [← countG_delta (p:=p) (L:=L) (T:=fun _=>line p 0),background_zero p L d hL f hf t k,sub_self]
  have H3 : ∑ l:LayerId L,corr p L T l f t k=0 := by
    unfold corr;rw [Finset.sum_sub_distrib,H1,H2,sub_self]
  rw [Finset.sum_subset (Finset.subset_univ M) (f:=fun l=>corr p L T l f t k)]
  · exact H3
  · intro l _ hl;unfold corr;rw [hb l hl,sub_self]

/-- Pure vertical frequency with no first coordinate: unmarked layers dominate. -/
theorem vertical_pure_unbalanced (M:Finset (LayerId L)) (T:LayerId L→Finset (H p))
    (hb:∀ l∉M,T l=line p 0) (hcard:∀ l,(T l).card=p^4) (hsize:2*M.card<L)
    (f:G p L) (hf:f.1=0) :
    ¬ CycloZeroG p L (layerSet p L T) f := by
  classical
  intro hzero
  have hc:=hzero 0 1
  have Hsum : ∑ l:LayerId L,deltaSlice p L (T l) l f 0 1=0 := by
    rw [← countG_delta, hc, sub_self]
  have hback (l:LayerId L) (hl:l∉M) :
      deltaSlice p L (T l) l f 0 1=(p^4:ℕ) := by
    rw [hb l hl]
    exact horizontal_delta_aligned p L l f (by rw [hf,map_zero]) 0 (by rw [hf,mul_zero])
  have HM : -(M.card:ℤ)*(p^4:ℕ)≤∑ l∈M,deltaSlice p L (T l) l f 0 1 := by
    have HH:=Finset.sum_le_sum (s:=M) (f:=fun _=> -((p^4:ℕ):ℤ)) (g:=fun l=>deltaSlice p L (T l) l f 0 1)
      (fun l hl=>by simpa [hcard l] using delta_ge p L (T l) l f 0 1)
    rw [Finset.sum_const] at HH
    simpa [nsmul_eq_mul,neg_mul,mul_neg] using HH
  have Hback : ∑ l∈Finset.univ \ M,deltaSlice p L (T l) l f 0 1 =
      ((L-M.card:ℕ):ℤ)*(p^4:ℕ) := by
    calc
      _ = ∑ _l∈Finset.univ \ M,((p^4:ℕ):ℤ) := Finset.sum_congr rfl (fun l hl=>hback l (Finset.mem_sdiff.mp hl).2)
      _ = _ := by rw [Finset.sum_const,Finset.card_sdiff (Finset.subset_univ M),Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have Hpos : 0<((L-M.card:ℕ):ℤ)*(p^4:ℕ) -(M.card:ℤ)*(p^4:ℕ) := by
    have H1 : 0<((L-M.card:ℕ):ℤ)-(M.card:ℤ) := by omega
    rw [← sub_mul]
    exact mul_pos H1 (by exact_mod_cast pow_pos (Fact.out:p.Prime).pos 4)
  have H2 := Finset.sum_sdiff (f:=fun l=>deltaSlice p L (T l) l f 0 1) (Finset.subset_univ M)
  rw [Hback,Hsum] at H2
  linarith

/-- Vertical frequency, smaller layer order: all main markers aligned.
Two diagonal markers dominate one final offset marker. -/
theorem vertical_low_unbalanced (d:ℕ) (hL:L=p^d)
    (M D:Finset (LayerId L)) (s:LayerId L) (T:LayerId L→Finset (H p))
    (hs:s∉M) (hD:D⊆M) (hDcard:2≤D.card)
    (hb:∀ l∉insert s M,T l=line p 0)
    (hcard:∀ l,(T l).card=p^4)
    (hdiag:∀ l∈D,T l=line p 1) (hsdiag:T s=line p 1)
    (hidx:∀ l∈M,p^3∣l.val)
    (f:G p L) (hf:Fv p (projH p L f)) (hξ:f.1≠0) (hρ:rho p L f.1=0) :
    ¬ CycloZeroG p L (layerSet p L T) f := by
  classical
  intro hzero
  have HC := correction_zero p L d hL (insert s M) T hb f hξ hzero 0 1
  rw [Finset.sum_insert hs] at HC
  have Hmain (l:LayerId L) (hl:l∈M) : corr p L T l f 0 1≤0 := by
    unfold corr
    rw [horizontal_delta_aligned p L l f hf.1 0 (main_offset_zero p L l (hidx l hl) f.1 hρ).symm]
    have hh:=delta_le p L (T l) l f 0 1
    rw [hcard l] at hh
    omega
  have HD (l:LayerId L) (hl:l∈D) : corr p L T l f 0 1=-(p^4:ℕ) := by
    unfold corr
    rw [hdiag l hl,vertical_diagonal_delta p L l f hf, horizontal_delta_aligned p L l f hf.1 0 (main_offset_zero p L l (hidx l (hD hl)) f.1 hρ).symm,zero_sub]
  have Hds : ∑ l∈D,corr p L T l f 0 1=-(D.card:ℤ)*(p^4:ℕ) := by
    calc
      _ = ∑ _l∈D,(-((p^4:ℕ):ℤ)) := Finset.sum_congr rfl HD
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring
  have Hsd : ∑ l∈M \ D,corr p L T l f 0 1≤0 := Finset.sum_nonpos (fun l hl=>Hmain l (Finset.mem_sdiff.mp hl).1)
  have Htot:=Finset.sum_sdiff (f:=fun l=>corr p L T l f 0 1) hD
  rw [Hds] at Htot
  have Hsp : corr p L T s f 0 1≤(p^4:ℕ) := by
    unfold corr
    rw [hsdiag,vertical_diagonal_delta p L s f hf,zero_sub]
    have HH:=delta_ge p L (line p 0) s f 0 1
    rw [tile_complement_card p _ (tile_horizontal p)] at HH
    omega
  have Hpos : 0<((p^4:ℕ):ℤ) := by exact_mod_cast pow_pos (Fact.out:p.Prime).pos 4
  have Hstrong : -(D.card:ℤ)*(p^4:ℕ) ≤ -2*((p^4:ℕ):ℤ) := by
    have hh : -(D.card:ℤ)≤-2 := by omega
    exact mul_le_mul_of_nonneg_right hh (le_of_lt Hpos)
  linarith

theorem vertical_high_unbalanced (d:ℕ) (hL:L=p^d)
    (M:Finset (LayerId L)) (T:LayerId L→Finset (H p))
    (hLlarge:1<L) (hs:(1:LayerId L)∉M)
    (hb:∀ l∉insert 1 M,T l=line p 0)
    (hsdiag:T 1=line p 1)
    (hidx:∀ l∈M,p∣l.val)
    (f:G p L) (hf:Fv p (projH p L f)) (hρ:rho p L f.1≠0) :
    ¬ CycloZeroG p L (layerSet p L T) f := by
  classical
  letI : Fact (1<L) := ⟨hLlarge⟩
  have hξ:f.1≠0 := fun h=>hρ (h ▸ map_zero _)
  intro hzero
  have HC := correction_zero p L d hL (insert 1 M) T hb f hξ hzero f.1 1
  rw [Finset.sum_insert hs] at HC
  have Hmain (l:LayerId L) (hl:l∈M) : corr p L T l f f.1 1=0 := by
    have H0 (S:Finset (H p)) : deltaSlice p L S l f f.1 1=0 := by
      have hne := rho_distinct_main p L d hL l (hidx l hl) f.1 hρ
      have H1 : sliceCount p L S l f f.1=0 :=
        slice_zero_of_residue p L (rho p L) S l f f.1 _ (fun x _=>rho_phase_vertical p L l x f hf.1) (Ne.symm hne)
      have H2 : sliceCount p L S l f (f.1+upperG p L 1)=0 := by
        apply slice_zero_of_residue p L (rho p L) S l f _ _ (fun x _=>rho_phase_vertical p L l x f hf.1)
        rw [map_add,rho_upper,add_zero]
        exact Ne.symm hne
      simp [deltaSlice,H1,H2]
    unfold corr;rw [H0,H0,sub_self]
  have HM : ∑ l∈M,corr p L T l f f.1 1=0 := Finset.sum_eq_zero Hmain
  have HS : corr p L T 1 f f.1 1=-(p^4:ℕ) := by
    unfold corr
    rw [hsdiag,vertical_diagonal_delta p L 1 f hf,
      horizontal_delta_aligned p L 1 f hf.1 f.1 (by rw [ZMod.val_one,Nat.cast_one,one_mul]),zero_sub]
  rw [HM,HS,add_zero] at HC
  have Hpos : 0<((p^4:ℕ):ℤ) := by exact_mod_cast pow_pos (Fact.out:p.Prime).pos 4
  linarith

#print axioms vertical_pure_unbalanced
#print axioms vertical_low_unbalanced
#print axioms vertical_high_unbalanced
end UniversalFuglede
