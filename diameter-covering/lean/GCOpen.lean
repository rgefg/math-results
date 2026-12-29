import GCFinal
open Filter Metric Real MM MM.MC

theorem uniform_margin :
    ∃ ε : ℝ, 0 < ε ∧ 1 < Real.sqrt (3/2)-ε ∧ 0 < 1/2-ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ (Real.sqrt (3/2)-ε)^n ∧ ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
        ∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2-ε := by
  obtain ⟨s,B,hs,hs',hb,hb',hh⟩ := obstruction (spherical (GC.gegen GC.generating))
  let η := (1/2-√s)/2
  let c := exp ((R+B)/2)
  have he : 0 < η := half_pos (sub_pos.mpr ((Real.sqrt_lt hs.le (by norm_num)).mpr (by linarith)))
  have hc : 1<c := Real.one_lt_exp_iff.mpr (by linarith)
  have hc' : c < √(3/2) := Nets.base_lt hb'
  let ε := min η (√(3/2)-c)
  have hp : 0 < ε := lt_min he (sub_pos.mpr hc')
  have hu : c ≤ √(3/2)-ε := le_sub_comm.mpr (min_le_right _ _)
  have hr : η+√s ≤ 1/2-ε := by
    have := min_le_left η (√(3/2)-c)
    unfold ε
    unfold η at *
    linarith
  have hD : 0 < (η/2+1)/(η/2) := by positivity
  refine ⟨ε,hp,hc.trans_le hu,lt_of_lt_of_le (by positivity) hr,?_⟩
  filter_upwards [hh,Nets.expense hb hb' hD,eventually_ge_atTop (1:ℕ)] with n hhard hk hn
  intro S hbd hd
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hS : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    by rw [h,Metric.diam_empty] at hd; norm_num at hd
  obtain ⟨o,ho⟩ := hS
  have hdist (x y : E n) (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ 1 :=
    (Metric.dist_le_diam_of_mem hbd hx hy).trans_eq hd
  obtain ⟨T,ht,hcount,hnet⟩ := Nets.net (fun x hx => hdist x o hx ho) he
  obtain ⟨k,hk,hk'⟩ := hk
  obtain ⟨Y,hY⟩ := Nets.greedy hn' hhard (T:=T) (fun x hx y hy =>
    hdist _ _ (ht x hx) (ht y hy)) k (hcount.trans_lt hk')
  refine ⟨k,hk.trans (pow_le_pow_left₀ (by unfold c; positivity) hu n),Y,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hnet x hx
  obtain ⟨j,hj⟩ := hY y hy
  exact ⟨j,(dist_triangle _ _ _).trans ((add_le_add hxy hj).trans hr)⟩

#print uniform_margin
#print axioms uniform_margin
