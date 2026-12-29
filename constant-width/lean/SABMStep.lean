import SABMCut
import SABMBox
noncomputable section
open Set MeasureTheory Real Filter
namespace SL.Grid
variable {n : ℕ} {A B C : Set (F n)} {T U : Finset (Fin n × ℝ)} {t : ℝ}
set_option maxHeartbeats 1100000

def Claim (n m : ℕ) : Prop :=
  ∀ {A B C : Set (F n)} {T U : Finset (Fin n × ℝ)} {t : ℝ},
  T.card + U.card ≤ m → Fig A T → Fig B U → volume C ≠ ⊤ →
  0<t → t<1 → (∀ x ∈ A, ∀ y ∈ B, mix t x y ∈ C) →
  vol A^(1-t) * vol B^t ≤ vol C

private theorem factor {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t < 1) :
    (r*a)^(1-t)*(r*b)^t = r*(a^(1-t)*b^t) := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_mul,Real.zero_rpow ht.ne',
      Real.zero_rpow (sub_pos.mpr ht').ne',zero_mul]
  rw [Real.mul_rpow h.le ha, Real.mul_rpow h.le hb,mul_mul_mul_comm,
    ← Real.rpow_add h,sub_add_cancel,Real.rpow_one]

private theorem step {m : ℕ} (ih : Claim n m) (hnum : T.card+U.card ≤ m+1)
    (hT : T.Nonempty) (ha : Fig A T) (hb : Fig B U) (hf : volume C ≠ ⊤)
    (ht : 0 < t) (ht' : t < 1) (ha' : 0 < vol A) (hb' : 0 < vol B)
    (hm : ∀ x ∈ A, ∀ y ∈ B, mix t x y ∈ C) :
    vol A^(1-t) * vol B^t ≤ vol C := by
  classical
  obtain ⟨⟨i,s⟩,hs⟩ := hT
  let T' := T.erase (i,s)
  have h' : T'.card+U.card ≤ m := by
    dsimp [T']
    rw [Finset.card_erase_of_mem hs]
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨_,hs⟩)
    omega
  obtain ⟨h₁,h₂⟩ := ha.halve (U:=T') i s (fun z hz => by
    by_cases h : z = (i,s)
    · exact Or.inr h
    · exact Or.inl (Finset.mem_erase.mpr ⟨h,hz⟩))
  let r := vol (A ∩ cut i s) / vol A
  have hr : 0 ≤ r := div_nonneg (vn _) ha'.le
  have hr' : r ≤ 1 := (div_le_one ha').mpr (measureReal_mono inter_subset_left ha.fin)
  have hA : vol (A ∩ cut i s) = r * vol A := (div_mul_cancel₀ _ ha'.ne').symm
  obtain ⟨s',hB⟩ := cut_exact hb hb' i hr hr'
  obtain ⟨h₃,h₄⟩ := hb.halve (U:=U) i s' (fun _ hz => Or.inl hz)
  let L := cut i ((1-t)*s+t*s')
  have h₀ : 0 < 1-t := sub_pos.mpr ht'
  have h₅ := ih (C:=C ∩ L) h' h₁ h₃ (measure_ne_top_of_subset inter_subset_left hf) ht ht'
    (fun x hx y hy => ⟨hm x hx.1 y hy.1, add_le_add (mul_le_mul_of_nonneg_left hx.2 h₀.le)
      (mul_le_mul_of_nonneg_left hy.2 ht.le)⟩)
  have h₆ := ih (C:=C \ L) h' h₂ h₄ (measure_ne_top_of_subset diff_subset hf) ht ht'
    (fun x hx y hy => ⟨hm x hx.1 y hy.1,
      not_le.mpr (add_lt_add (mul_lt_mul_of_pos_left (not_le.mp hx.2) h₀)
        (mul_lt_mul_of_pos_left (not_le.mp hy.2) ht))⟩)
  have hA' : vol (A \ cut i s) = (1-r)*vol A := by
    have he : vol (A ∩ cut i s) + vol (A \ cut i s) = vol A :=
      measureReal_inter_add_diff (mcut _ _) ha.fin
    linarith
  have hB' : vol (B \ cut i s') = (1-r)*vol B := by
    have he : vol (B ∩ cut i s') + vol (B \ cut i s') = vol B :=
      measureReal_inter_add_diff (mcut _ _) hb.fin
    linarith
  rw [hA,hB,factor hr ha'.le hb'.le ht ht'] at h₅
  rw [hA',hB',factor (sub_nonneg.mpr hr') ha'.le hb'.le ht ht'] at h₆
  have he : vol (C ∩ L) + vol (C \ L) = vol C :=
    measureReal_inter_add_diff (mcut _ _) hf
  linarith only [h₅,h₆,he]

private theorem simple (ha : Fig A T) (hb : Fig B U) (hf : volume C ≠ ⊤)
    (ht : 0<t) (ht' : t<1) (hT : T=∅) (hU : U=∅)
    (hm : ∀ x ∈ A, ∀ y ∈ B, mix t x y ∈ C) :
    vol A^(1-t) * vol B^t ≤ vol C := by
  rcases (vn A).eq_or_lt with h|h
  · rw [←h,Real.zero_rpow (sub_pos.mpr ht').ne',zero_mul]; exact vn _
  rcases (vn B).eq_or_lt with k|k
  · rw [←k,Real.zero_rpow ht.ne',mul_zero]; exact vn _
  obtain ⟨a,b,rfl,ha'⟩ := ha.single h hT
  obtain ⟨c,d,rfl,hb'⟩ := hb.single k hU
  exact box_bound ht ht' ha' hb' hf hm

theorem claim (n m : ℕ) : Claim n m := by
  induction m with
  | zero =>
    intro A B C T U t hnum ha hb hf ht ht' hm
    exact simple ha hb hf ht ht' (Finset.card_eq_zero.mp (by omega))
      (Finset.card_eq_zero.mp (by omega)) hm
  | succ m ih =>
    intro A B C T U t hnum ha hb hf ht ht' hm
    rcases (vn A).eq_or_lt with h|h
    · rw [←h,Real.zero_rpow (sub_pos.mpr ht').ne',zero_mul]; exact vn _
    rcases (vn B).eq_or_lt with k|k
    · rw [←k,Real.zero_rpow ht.ne',mul_zero]; exact vn _
    by_cases hT : T.Nonempty
    · exact step ih hnum hT ha hb hf ht ht' h k hm
    by_cases hU : U.Nonempty
    · have h0 : 0 < 1-t := sub_pos.mpr ht'
      have h1 : 1-t < 1 := by linarith
      have h2 : ∀ y ∈ B, ∀ x ∈ A, mix (1-t) y x ∈ C := by
        intro y hy x hx
        simpa only [mix,sub_sub_cancel,add_comm] using hm x hx y hy
      simpa only [sub_sub_cancel,mul_comm] using
        step ih (by omega) hU hb ha hf h0 h1 k h h2
    exact simple ha hb hf ht ht' (Finset.not_nonempty_iff_eq_empty.mp hT)
      (Finset.not_nonempty_iff_eq_empty.mp hU) hm

end SL.Grid
