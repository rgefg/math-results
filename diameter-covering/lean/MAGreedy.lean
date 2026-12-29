import MAHeavy
noncomputable section
open Real Filter Metric
namespace MM.MC.Nets
variable {n : ℕ} {s B : ℝ} {T : Finset (E n)}

theorem greedy (hn : (0:ℝ)<n) (hh : Hard s B n)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1)
    (k : ℕ) (hk : (T.card:ℝ) < exp (k*exp (-(n:ℝ)*B))) :
    ∃ Y : Fin k → E n, ∀ x ∈ T, ∃ j, dist x (Y j) ≤ √s := by
  induction k generalizing T with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,exp_zero] at hk
    refine ⟨fun _ => 0,?_⟩
    intro x hx
    have h1 : (1:ℝ) ≤ T.card := by
      exact_mod_cast (Finset.card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
    exact (not_lt_of_ge h1 hk).elim
  | succ k ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨y,hy⟩ := heavy hn hh hd hT
      let Q := fun x => dist x y ≤ √s
      let U := T.filter (fun x => ¬ Q x)
      have hU : U ⊆ T := Finset.filter_subset _ _
      have hcard : ((T.filter Q).card:ℝ) + U.card = (T.card:ℝ) := by
        exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s:=T) Q)
      let q := exp (-(n:ℝ)*B)
      have hu : (U.card:ℝ) < exp (k*q) := by
        have h1 : (U.card:ℝ) < (1-q)*T.card := by
          change q * T.card < ((T.filter Q).card:ℝ) at hy
          linarith
        have h2 : 1-q ≤ exp (-q) := by linarith [Real.add_one_le_exp (-q)]
        refine h1.trans_le ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans ?_)
        refine (mul_le_mul_of_nonneg_left hk.le (exp_pos _).le).trans ?_
        rw [← Real.exp_add,Nat.cast_succ,exp_le_exp]
        change -q+(k+1)*q ≤ k*q
        exact le_of_eq (by ring)
      obtain ⟨Y,hY⟩ := ih (T := U) (fun x hx y hy => hd x (hU hx) y (hU hy)) hu
      refine ⟨Fin.cons y Y,?_⟩
      intro x hx
      by_cases hxy : Q x
      · exact ⟨0,by rw [Fin.cons_zero]; exact hxy⟩
      · obtain ⟨j,hj⟩ := hY x (Finset.mem_filter.mpr ⟨hx,hxy⟩)
        exact ⟨j.succ,by rw [Fin.cons_succ]; exact hj⟩
    · exact ⟨fun _ => 0,fun x hx => (hT ⟨x,hx⟩).elim⟩
end MM.MC.Nets
