import MCTransfer
open Real
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1200000
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {n k : ℕ}
variable {x : ι → E n} {p q : ι → ℝ} {θ b W u : ℝ}

lemma heaviest (hp : Law p) (f : ι → κ) (h : (Fintype.card κ : ℝ) ≤ exp u) :
    ∃ q : ι → ℝ, Law q ∧ (∀ i, q i ≤ exp u * p i) ∧
      ∀ i j, 0 < q i → 0 < q j → f i = f j := by
  classical
  obtain ⟨i,_⟩ := hp.some_pos
  let w := fun l => ∑ j ∈ Finset.univ.filter (fun j => f j = l), p j
  have ht : ∑ l, w l = 1 := (Finset.sum_fiberwise _ f p).trans hp.total
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ w ⟨f i,Finset.mem_univ _⟩
  have hn : 0 ≤ w a := Finset.sum_nonneg fun j _ => hp.nonneg j
  have hx : 1 ≤ exp u * w a := by
    rw [←ht]
    apply le_trans (Finset.sum_le_sum (fun l h => ha l h))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right h hn
  have hw : 0 < w a := lt_of_le_of_ne hn <| by
    intro hh; rw [←hh,mul_zero] at hx; norm_num at hx
  let q := fun j => if f j = a then p j / w a else 0
  have had (j : ι) (hj : 0 < q j) : f j = a := by
    unfold q at hj
    split_ifs at hj with hj'
    · exact hj'
    · exact False.elim ((lt_irrefl _) hj)
  refine ⟨q,⟨?_,?_⟩,?_,fun i j hi hj => (had i hi).trans (had j hj).symm⟩
  · intro j
    unfold q
    split_ifs
    · exact div_nonneg (hp.nonneg _) hn
    · exact le_rfl
  · unfold q
    rw [←Finset.sum_filter,←Finset.sum_div]
    exact div_self hw.ne'
  · intro j
    unfold q
    split_ifs
    · rw [div_le_iff₀ hw]
      nlinarith only [mul_le_mul_of_nonneg_left hx (hp.nonneg j)]
    · exact mul_nonneg (exp_pos _).le (hp.nonneg _)

lemma simultaneous (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p)
    (K : α → ℕ) (M : ℕ) (hw : 0 < W)
    (hM : ∀ a, 4 * (K a : ℝ) < M * W)
    (hu : (M:ℝ) ^ Fintype.card α ≤ exp u) :
    ∃ q : ι → ℝ, ∀ a, Slice x p q θ W u (K a) := by
  classical
  let val := fun i a => (ci x p θ (K a) i + 2 * K a)/W
  have bounds (i : ι) (a : α) : 0 ≤ val i a ∧ val i a < M := by
    obtain ⟨hl,hr⟩ := abs_le.mp (ci_bound h hb hp (K a) i)
    unfold val
    exact ⟨div_nonneg (by linarith) hw.le, (div_lt_iff₀ hw).mpr (by linarith [hM a])⟩
  let encode := fun i a => (⟨⌊val i a⌋₊,(Nat.floor_lt (bounds i a).1).mpr (bounds i a).2⟩ : Fin M)
  obtain ⟨q,hq,hr,he⟩ := heaviest hp encode (u:=u) (by simpa using hu)
  refine ⟨q,fun a => ⟨hq,hr,?_⟩⟩
  intro i j hi hj
  have hq' : ⌊val i a⌋₊ = ⌊val j a⌋₊ := congrArg Fin.val (congrFun (he i j hi hj) a)
  have hl := Nat.lt_floor_add_one (val i a)
  rw [hq'] at hl
  have hu' := Nat.floor_le (bounds j a).1
  have hlt : val i a ≤ val j a + 1 := by linarith
  unfold val at hlt
  field_simp at hlt
  rw [div_le_div_iff_of_pos_right hw] at hlt
  linarith
#print axioms simultaneous
end MM.MC
