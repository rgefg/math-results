import MCLift
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] {n : ℕ} {x : ι → E n} {p : ι → ℝ}
variable {a : E n} {W u v : ℝ}

lemma thin (hp : Law p)
    (hb : exp (-u) < ∑ i, if ‖x i-a‖^2 ≤ W then p i else 0)
    (hw : W ≤ n) (hn : ((n+1:ℕ):ℝ) ≤ exp v) :
    ∃ q : ι → ℝ, Law q ∧ (∀ i, q i ≤ exp (u+v) * p i) ∧
      (∀ i, 0 < q i → ‖x i-a‖^2 ≤ W) ∧
      ∀ i j, 0 < q i → 0 < q j → ‖x i-a‖^2 - ‖x j-a‖^2 ≤ 1 := by
  let w := fun i => if ‖x i-a‖^2 ≤ W then p i else 0
  let d := ∑ i, w i
  have hd : exp (-u) < d := hb
  have hd' := (exp_pos _).trans hd
  let r := fun i => w i / d
  have hr : Law r := by
    constructor
    · intro i
      refine div_nonneg ?_ hd'.le
      unfold w
      split_ifs
      · exact hp.nonneg _
      · exact le_rfl
    · unfold r
      rw [← Finset.sum_div]
      exact div_self hd'.ne'
  let f := fun i => (⟨min ⌊‖x i-a‖^2⌋₊ n,by omega⟩ : Fin (n+1))
  obtain ⟨q,hq,he,hf⟩ := heaviest hr f (u:=v) (by rw [Fintype.card_fin];exact hn)
  have hx (i : ι) (h : 0<q i) : ‖x i-a‖^2 ≤ W := by
    by_contra hh
    have hr₀ : r i = 0 := by simp [r,w,hh]
    have ht := he i
    rw [hr₀,mul_zero] at ht
    exact (not_lt.mpr ht) h
  refine ⟨q,hq,?_,hx,?_⟩
  · intro i
    rcases (hq.nonneg i).eq_or_lt with hl|hl
    · rw [←hl]; exact mul_nonneg (exp_pos _).le (hp.nonneg i)
    have hr₁ : r i = p i / d := by simp [r,w,hx i hl]
    apply (he i).trans
    rw [hr₁,Real.exp_add,mul_comm (exp u),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [div_le_iff₀ hd']
    have hm := mul_le_mul_of_nonneg_left hd.le (exp_pos u).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm (hp.nonneg i)]
  · intro i j hi hj
    have eq := congrArg Fin.val (hf i j hi hj)
    have val (l : ι) (hl : 0 < q l) : (f l).val = ⌊‖x l-a‖^2⌋₊ := by
      exact min_eq_left (Nat.floor_le_of_le ((hx l hl).trans hw))
    rw [val i hi,val j hj] at eq
    have ht := Nat.lt_floor_add_one (‖x i-a‖^2)
    rw [eq] at ht
    linarith [Nat.floor_le (sq_nonneg ‖x j-a‖)]

lemma resize (hp : Law p)
    (hb : exp (-u) < ∑ i, if ‖x i-a‖^2 ≤ W then p i else 0)
    (hw : W ≤ n) (hn : ((n+1:ℕ):ℝ) ≤ exp v) :
    ∃ (q : ι → ℝ) (j : ι → ι), Law q ∧ (∀ i, q i ≤ exp (u+v) * p i)
      ∧ (∀ i, 0 < q i → j i = i) ∧
      (∀ i, ‖x (j i)-a‖^2 ≤ W) ∧
      ∀ i l, ‖x (j i)-a‖^2 - ‖x (j l)-a‖^2 ≤ 1 := by
  obtain ⟨q,hq,hm,hx,ht⟩ := thin hp hb hw hn
  obtain ⟨i,hi⟩ := hq.some_pos
  let j := fun l => if 0 < q l then l else i
  have hj (l : ι) : 0 < q (j l) := by
    unfold j
    split_ifs <;> assumption
  exact ⟨q,j,hq,hm,fun l hl => if_pos hl,fun l => hx _ (hj l),fun l k => ht _ _ (hj l) (hj k)⟩

lemma extract {s H r : ℝ} (hp : Law p)
    (hd : ∀ i j, ‖x i-x j‖^2 ≤ n)
    (hb : exp (-u) < ∑ i, if ‖x i-a‖^2 ≤ W then p i else 0)
    (hw : W ≤ n) (hn : ((n+1:ℕ):ℝ) ≤ exp v)
    (hw' : (n:ℝ)+1 ≤ (8/3)*W) (hs : W*(1-r^2) ≤ n*s)
    (hr : 0 ≤ r) (hl : Light x p s H) :
    ∃ (y : ι → E (n+1)) (q : ι → ℝ), Law q ∧ (∀ i, ‖y i‖=1) ∧
      (∀ i j, -(1/3:ℝ) ≤ ⟪y i,y j⟫) ∧
      ∀ z : E (n+1), ‖z‖=1 →
        (∑ i, if r ≤ ⟪y i,z⟫ then q i else 0) ≤ exp (u+v)*H := by
  obtain ⟨q,j,hq,hm,hj,hx,ht⟩ := resize hp hb hw hn
  have hw₀ : 0 < W := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨fun i => sky W (x (j i)-a),q,hq,fun i => sky_norm hw₀ (hx i),?_,?_⟩
  · intro i l
    apply sky_dot hw' (hx i) (hx l) (ht i l) (ht l i)
    rw [sub_sub_sub_cancel_right]
    exact hd _ _
  · intro z hz
    let c := tail ((r*√W) • z)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hl (a+c)) (exp_pos (u+v)).le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact hm i
    · rcases (hq.nonneg i).eq_or_lt with hi|hi
      · rw [←hi,mul_zero]
      · have ht' := (sky_cap hw₀ (hx i) hr hz h₁).trans hs
        rw [hj i hi,sub_sub] at ht'
        exact False.elim (h₂ ht')
    · exact mul_nonneg (exp_pos _).le (hp.nonneg _)
    · simp
#print axioms extract
end MM.MC
