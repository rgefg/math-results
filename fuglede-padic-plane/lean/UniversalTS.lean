import UniversalVerticalLift
import UniversalNonverticalLift

open scoped BigOperators
namespace UniversalFuglede
variable (p:ℕ) [Fact p.Prime]
local instance : NeZero p := ⟨(Fact.out:p.Prime).ne_zero⟩

noncomputable def enumH : H p ≃ Fin (p^7) :=
  (Fintype.equivFin (H p)).trans (finCongr (by simp [Fintype.card_prod,ZMod.card]; ring))

def markTS (j:Fin (p^7+2)) : LayerId (p^15) := (p^3*j.val:ℕ)

theorem TS_marks_bound : p^7+2<p^8 := by
  have h2:2≤p := (Fact.out:p.Prime).two_le
  have h4:4≤p^7 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (show 2≤7 by decide))
  rw [pow_succ]
  nlinarith

theorem markTS_bound (j:Fin (p^7+2)) : p^3*(p^3*j.val)<p^15 := by
  have h:=lt_trans j.isLt (TS_marks_bound p)
  calc
    _ < p^3*(p^3*p^8) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (pow_pos (Fact.out:p.Prime).pos _)) (pow_pos (Fact.out:p.Prime).pos _)
    _ = p^14 := by ring
    _ < _ := Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by decide)

theorem markTS_val (j:Fin (p^7+2)) : (markTS p j).val=p^3*j.val := by
  have h:=markTS_bound p j
  have hp:1≤p^3:=Nat.one_le_pow _ _ (Fact.out:p.Prime).pos
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out:p.Prime).pos _)) h)

theorem markTS_inj : Function.Injective (markTS p) := by
  intro j k h
  have H:=congrArg ZMod.val h
  rw [markTS_val,markTS_val] at H
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out:p.Prime).pos _) H)

def markD0 : Fin (p^7+2) := ⟨p^7,by omega⟩
def markD1 : Fin (p^7+2) := ⟨p^7+1,by omega⟩
noncomputable def markF (f:H p) : Fin (p^7+2) := ⟨(enumH p f).val,by have h:=(enumH p f).isLt;omega⟩
noncomputable def markSetTS : Finset (LayerId (p^15)) := Finset.univ.image (markTS p)
def diagSetTS : Finset (LayerId (p^15)) := {markTS p (markD0 p),markTS p (markD1 p)}

theorem markF_inj : Function.Injective (markF p) := by
  intro f g h
  apply (enumH p).injective
  exact Fin.ext (congrArg (fun j : Fin (p^7+2) => j.val) h)

theorem diag_marks_ne : markTS p (markD0 p)≠markTS p (markD1 p) := by
  intro h
  have H:=congrArg Fin.val (markTS_inj p h)
  simp [markD0,markD1] at H

theorem diag_freq_ne (f:H p) : markTS p (markF p f)∉diagSetTS p := by
  intro h
  simp only [diagSetTS,Finset.mem_insert,Finset.mem_singleton] at h
  have hp:=(enumH p f).isLt
  rcases h with h|h
  · have H:=congrArg Fin.val (markTS_inj p h);simp [markF,markD0] at H;omega
  · have H:=congrArg Fin.val (markTS_inj p h);simp [markF,markD1] at H;omega

theorem mark_ne_one (j:Fin (p^7+2)) : markTS p j≠1 := by
  intro h
  have hL:1<p^15 := one_lt_pow₀ (Fact.out:p.Prime).one_lt (by decide)
  letI : Fact (1<p^15) := ⟨hL⟩
  have H:=congrArg ZMod.val h
  rw [markTS_val,ZMod.val_one] at H
  have hp:2≤p^3 := le_trans (Fact.out:p.Prime).two_le (by simpa using Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show 1≤3 by decide))
  by_cases hj:j.val=0
  · simp [hj] at H
  · have hh:= Nat.le_mul_of_pos_right (p^3) (Nat.pos_of_ne_zero hj)
    omega

theorem mark_one_not_mem : (1:LayerId (p^15))∉markSetTS p := by
  intro h
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp h
  exact mark_ne_one p j hj

theorem mark_D_sub : diagSetTS p⊆markSetTS p := by
  intro l hl
  simp only [diagSetTS,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact Finset.mem_image.mpr ⟨markD0 p,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨markD1 p,Finset.mem_univ _,rfl⟩

theorem mark_D_card : (diagSetTS p).card=2 := by
  simp [diagSetTS,diag_marks_ne p]

theorem mark_F_mem (f:H p) : markTS p (markF p f)∈markSetTS p :=
  Finset.mem_image.mpr ⟨markF p f,Finset.mem_univ _,rfl⟩

noncomputable def compTS (f:H p) : Finset (H p) :=
  by
  classical
  exact if h:F p f then Classical.choose (complement_all p f h) else line p 0

theorem compTS_tile (f:H p) : TilePair p (base p) (compTS p f) := by
  unfold compTS;split
  · rename_i h
    exact (Classical.choose_spec (complement_all p f h)).1
  · exact tile_horizontal p

theorem compTS_bad (f:H p) (hf:F p f) : ¬CycloZero p (compTS p f) f := by
  unfold compTS;rw [dif_pos hf]
  exact (Classical.choose_spec (complement_all p f hf)).2

noncomputable def tilesTS (l:LayerId (p^15)) : Finset (H p) :=
  if l=1 ∨ l∈diagSetTS p then line p 1
  else if h:∃ f:H p,l=markTS p (markF p f)
       then compTS p (Classical.choose h) else line p 0

theorem tilesTS_tile (l:LayerId (p^15)) : TilePair p (base p) (tilesTS p l) := by
  unfold tilesTS;split
  · exact tile_diagonal p
  · split
    · exact compTS_tile p _
    · exact tile_horizontal p

theorem tilesTS_diag (l:LayerId (p^15)) (hl:l∈diagSetTS p) : tilesTS p l=line p 1 := by
  unfold tilesTS;rw [if_pos (Or.inr hl)]
theorem tilesTS_special : tilesTS p 1=line p 1 := by
  unfold tilesTS;rw [if_pos (Or.inl rfl)]

theorem tilesTS_freq (f:H p) : tilesTS p (markTS p (markF p f))=compTS p f := by
  unfold tilesTS
  rw [if_neg (not_or_intro (mark_ne_one p _) (diag_freq_ne p f))]
  have h:∃ g:H p,markTS p (markF p f)=markTS p (markF p g) := ⟨f,rfl⟩
  rw [dif_pos h]
  have hh:=Classical.choose_spec h
  rw [← markF_inj p (markTS_inj p hh)]

theorem tilesTS_back (l:LayerId (p^15)) (hl:l∉insert 1 (markSetTS p)) :
    tilesTS p l=line p 0 := by
  have h1:l≠1 := fun h=>hl (h ▸ Finset.mem_insert_self _ _)
  have hm:l∉markSetTS p := fun h=>hl (Finset.mem_insert_of_mem h)
  unfold tilesTS
  rw [if_neg (not_or_intro h1 (fun h=>hm (mark_D_sub p h)))]
  rw [dif_neg]
  rintro ⟨f,rfl⟩
  exact hm (mark_F_mem p f)

theorem markTS_small (l:LayerId (p^15)) (hl:l∈insert 1 (markSetTS p)) :
    p^3*l.val<p^15 := by
  have hL:1<p^15 := one_lt_pow₀ (Fact.out:p.Prime).one_lt (by decide)
  letI : Fact (1<p^15) := ⟨hL⟩
  rcases Finset.mem_insert.mp hl with rfl|hm
  · rw [ZMod.val_one,mul_one]
    exact Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by decide)
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
    rw [markTS_val]
    exact markTS_bound p j

theorem markTS_dvd (l:LayerId (p^15)) (hl:l∈markSetTS p) : p^3∣l.val := by
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hl
  rw [markTS_val];exact dvd_mul_right _ _

theorem markTS_card : 2*(insert 1 (markSetTS p)).card<p^15 := by
  rw [Finset.card_insert_of_not_mem (mark_one_not_mem p)]
  unfold markSetTS
  rw [Finset.card_image_of_injective _ (markTS_inj p),Finset.card_univ,Fintype.card_fin]
  have H:=TS_marks_bound p
  have h: p^7+3≤p^8 := by omega
  have h2:2*p^8≤p^9 := by rw [pow_succ, Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (Fact.out:p.Prime).two_le
  have h3:p^9<p^15 := Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by decide)
  omega

/-- Explicit arbitrary-prime finite tile, with no cyclotomic spectrum. -/
theorem universal_ranktwo_TS_count :
    ∃ A C : Finset (G p (p^15)),
      A.card=p^15*p^4 ∧ TilePairG p (p^15) A C ∧
      ¬∃ B:Finset (G p (p^15)), SpectralG p (p^15) A B := by
  classical
  let L:=p^15
  let A:=layerSet p L (tilesTS p)
  have hc (l:LayerId L) : (tilesTS p l).card=p^4 :=
    tile_complement_card p _ (tilesTS_tile p l)
  have ha:A.card=L*p^4 := by
    unfold A
    rw [layerSet_card]
    simp [hc,Finset.sum_const,ZMod.card,nsmul_eq_mul]
  refine ⟨A,embedSet p L (base p),ha,tile_layers p L (base p) _ (tilesTS_tile p),?_⟩
  apply no_spectrum_of_forbidden_lift p L A ha
  intro f hf
  by_cases hv: Fv p (projH p L f)
  · by_cases hξ:f.1=0
    · exact vertical_pure_unbalanced p L _ _ (tilesTS_back p) hc (markTS_card p) f hξ
    · by_cases hρ:rho p L f.1=0
      · exact vertical_low_unbalanced p L 15 rfl (markSetTS p) (diagSetTS p) 1 _
          (mark_one_not_mem p) (mark_D_sub p) (by rw [mark_D_card]) (tilesTS_back p)
          hc (tilesTS_diag p) (tilesTS_special p) (markTS_dvd p) f hv hξ hρ
      · exact vertical_high_unbalanced p L 15 rfl (markSetTS p) _
          (one_lt_pow₀ (Fact.out:p.Prime).one_lt (by decide)) (mark_one_not_mem p) (tilesTS_back p)
          (tilesTS_special p) (fun l hl=>dvd_trans (dvd_pow_self _ (by decide)) (markTS_dvd p l hl)) f hv hρ
  · have hnon:projL p L f.1≠0 := by
      intro he
      apply hv
      refine ⟨he,?_⟩
      intro h
      have H:(projH p L f)=(0,0):=Prod.ext he h
      rw [H] at hf
      rcases hf with hf|hf|hf|hf|hf|hf
      · exact hf.1 (by simp [redV])
      · exact hf.2 rfl
      · exact hf.1 (by simp [redU])
      · exact hf.1 (by simp [redU])
      · obtain ⟨w,hw,hx,_hy⟩:=hf
        apply hw
        have hw0 : w=0 := by
          apply embU_inj p
          rw [map_zero,embU_apply]
          exact hx.symm
        rw [hw0,map_zero]
      · obtain ⟨c,w,hc',_,hx,_hy⟩:=hf
        exact shiftU_ne_zero p c hc' hx.symm
    apply nonvertical_unbalanced p L 15 rfl (by decide) (insert 1 (markSetTS p)) (tilesTS p)
      (markTS_small p) (tilesTS_back p) f hnon
    refine ⟨markTS p (markF p (projH p L f)),Finset.mem_insert_of_mem (mark_F_mem p _),?_⟩
    rw [tilesTS_freq]
    exact compTS_bad p _ hf

#print axioms universal_ranktwo_TS_count
end UniversalFuglede
