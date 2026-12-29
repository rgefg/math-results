import SOEndpoints
open Real Filter
noncomputable section
namespace MM.SO
open MC

lemma end_params {C b κ : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hc : 0<C) (hk : exp (2*C)-1 < κ) :
    ∃ s L : ℝ, 0 < s ∧ s < (b/2)^2 ∧ C < L ∧ exp L < √(1/b^2+κ) ∧
      1/4+(exp (2*C)-1)*s < exp (2*L)*s := by
  obtain ⟨k,h₁,h₂⟩ := exists_between hk
  have hk₀ : 0 < k := by linarith [Real.one_lt_exp_iff.mpr (show 0 < 2*C by linarith)]
  have hi : 1 ≤ 1/b^2 := (one_le_div (by positivity : (0:ℝ)<b^2)).mpr (by nlinarith)
  let L := log (1/b^2+k)/2
  have hL : exp (2*L)=1/b^2+k := by
    rw [show 2*L = log (1/b^2+k) by unfold L;ring,Real.exp_log (by positivity)]
  have hL₀ : C < L := by
    have h : exp (2*C)<exp (2*L) := by linarith
    linarith [Real.exp_lt_exp.mp h]
  have hL' : exp L < √(1/b^2+κ) := by
    apply (Real.lt_sqrt (exp_pos _).le).mpr
    rw [sq,←Real.exp_add,←two_mul,hL]
    linarith
  let D := exp (2*L)-(exp (2*C)-1)
  have hD : 0 < D := by unfold D;linarith
  have hD' : (1/4:ℝ)/D < (b/2)^2 := by
    apply (div_lt_iff₀ hD).mpr
    calc
      _ = (b/2)^2*(1/b^2) := by field_simp; ring
      _ < _ := mul_lt_mul_of_pos_left (by unfold D;linarith) (by positivity)
  obtain ⟨s,hs,hs'⟩ := exists_between hD'
  refine ⟨s,L,(show (0:ℝ)<1/4/D by positivity).trans hs,hs',hL₀,hL',?_⟩
  have h := (div_lt_iff₀ hD).mp hs
  unfold D at h
  linarith

theorem endpoint (h : Rates) : Uniform := by
  obtain ⟨C,hc,hc',hh⟩ := h
  have hC : exp (2*C)-1 < 1/2 := by
    unfold R at hc'
    have h₁ := Real.exp_lt_exp.mpr (show 2*C < log (3/2) by linarith)
    rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at h₁
    linarith
  obtain ⟨κ,hk,hk'⟩ := exists_between hC
  have hk₀ : 0 < κ := by linarith [Real.one_lt_exp_iff.mpr (show 0 < 2*C by linarith)]
  refine ⟨κ,hk₀,hk',?_⟩
  intro b hb hu
  obtain ⟨s,L,hs,hs',hL,hL',hp⟩ := end_params hb hu hc hk
  have h₀ := hh s L hs (by nlinarith) hL hp
  obtain ⟨r,hr,hr'⟩ := exists_between ((Real.sqrt_lt hs.le (by positivity)).mpr hs')
  obtain ⟨A,hA,hA'⟩ := exists_between
    (show L < log (√(1/b^2+κ)) from (Real.lt_log_iff_exp_lt (by positivity)).mpr hL')
  have hl := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<√(1/b^2+κ))).mp hA'
  have ha : 1<exp A := Real.one_lt_exp_iff.mpr (by linarith)
  let ε := min (b/2-r) (√(1/b^2+κ)-exp A)
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  have hc : exp A ≤ √(1/b^2+κ)-ε := le_sub_comm.mpr (min_le_right _ _)
  have hr₁ : r ≤ b/2-ε := le_sub_comm.mpr (min_le_left _ _)
  refine ⟨ε,hε,ha.trans_le hc,((Real.sqrt_nonneg _).trans_lt hr).trans_le hr₁,?_⟩
  filter_upwards [DP.cover hs hr (by linarith) hA h₀] with n h
  intro S hbd hd
  obtain ⟨k,hk,Y,hy⟩ := h S hbd hd
  refine ⟨k,hk.trans (pow_le_pow_left₀ (exp_pos A).le hc n),Y,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hy x hx
  rw [sub_sub_cancel] at hj
  exact ⟨j,hj.trans hr₁⟩

#print axioms endpoint
end MM.SO
