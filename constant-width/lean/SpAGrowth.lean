import SpAPanel
import SpAux
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Pointwise BigOperators Classical
noncomputable section
namespace SL
set_option maxHeartbeats 950000
variable {n : ℕ} {c d : ℝ} {A : Set (E n)}

private lemma slack (hd : 0 ≤ d) (hd' : d < 1) {N : ℝ} (hn : 1 ≤ N) :
    d + (1-d)/(4*N) ≤ √(d + (1-d)/(N+1)) := by
  have hh := sub_pos.mpr hd'
  have hn' : 0 < N := by linarith
  let q := d + (1-d)/(N+1)
  have hp : 0 ≤ q := by unfold q; positivity
  have hq : q ≤ 1 := by
    unfold q
    linarith [div_le_self hh.le (by linarith : (1:ℝ) ≤ N+1)]
  have h : q ≤ √q := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hp]
    nlinarith
  exact (add_le_add le_rfl (div_le_div_of_nonneg_left hh.le
    (show (0:ℝ) < N+1 by positivity) (by linarith : N+1 ≤ 4*N))).trans h

private lemma move_in (hd : 0 ≤ d) (hd' : d < 1) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hn : 0<n) {e : E n} (he : ‖e‖=1)
    (he' : ∀ z ∈ A, √(d+(1-d)/(n+1)) ≤ ⟪e,z⟫)
    {x : E n} (hx : x ∈ Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2)) :
    x + (4/(1-d)/n) • e ∈ (1+(1+4/(1-d))/n) • Sector c A := by
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by positivity
  have h0 : 0 < 1-d := sub_pos.mpr hd'
  let a := 4/(1-d)/n
  let b := 1+(1+4/(1-d))/n
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let y := x + a • e
  have hsize : ‖y‖ ≤ ‖x‖ + a := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos ha,he,mul_one,y] using norm_add_le x (a • e)
  refine ⟨b⁻¹ • y,⟨?_,?_⟩,smul_inv_smul₀ hb.ne' _⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
    refine hsize.trans ?_
    have h1 : ‖x‖ ≤ 1+1/(n:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      refine hx.1.trans ?_
      rw [add_sq,one_pow,div_pow,one_pow]
      linarith [show 0 < 1/(n:ℝ) by positivity]
    unfold a b
    rw [add_div]
    linarith
  · intro z hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),real_inner_smul_left,
      mul_left_comm c]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hb).le
    have h1 : c+(1-d)/(4*n) ≤ ⟪e,z⟫ :=
      (add_le_add hcd le_rfl).trans ((slack hd hd' hN).trans (he' z hz))
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : a*((1-d)/(4*n)) = 1/(n:ℝ)^2 := by
      dsimp [a]
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left hsize hc
    have h5 : ⟪y,z⟫ = ⟪x,z⟫ + a*⟪e,z⟫ := by rw [show y=x+a • e from rfl,inner_add_left,real_inner_smul_left]
    linarith only [h2,h3,h4,h5,hx.2 z hz]

private theorem sector_compact (c : ℝ) (A : Set (E n)) : IsCompact (Sector c A) := by
  have h : Sector c A = Panel c A 1 0 := by
    ext x
    simp only [Sector,Panel,Set.mem_setOf_eq,add_zero]
    have he : ‖x‖ ≤ 1 ↔ ‖x‖^2 ≤ 1 := by
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith
    rw [he]
  rw [h]
  exact panelCompact _ _ _ _

theorem growth : Growth := by
  intro center d c hd hd' hc hcd
  let D := 1+4/(1-d)
  refine ⟨exp D,exp_pos _,?_⟩
  intro n hn A ha
  obtain ⟨e,he,he'⟩ := center hn d hd hd' A ha
  have hn' : (0:ℝ)<n := by positivity
  have h0 : 0 < 1-d := sub_pos.mpr hd'
  let b := 1+D/n
  have hb : 0 < b := by unfold b D; positivity
  let w := (4/(1-d)/n) • e
  have hs : Panel c A (1+1/(n:ℝ)^2) (1/(n:ℝ)^2) ⊆ (fun x => x+w) ⁻¹' (b • Sector c A) :=
    fun _ hx => move_in hd hd' hc hcd hn he he' hx
  have hf : volume ((fun x => x+w) ⁻¹' (b • Sector c A)) ≠ ⊤ := by
    rw [measure_preimage_add_right]
    exact ((sector_compact c A).smul b).measure_lt_top.ne
  have h := measureReal_mono hs hf
  rw [Measure.real_def (s:=(fun x => x+w) ⁻¹' (b • Sector c A)),measure_preimage_add_right,
      Measure.addHaar_smul_of_nonneg _ hb.le,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hb.le _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  calc
    b^n ≤ (exp (D/n))^n := by
      apply pow_le_pow_left₀ hb.le
      unfold b;linarith [Real.add_one_le_exp (D/n)]
    _ = exp D := by rw [←exp_nat_mul,mul_div_cancel₀ _ hn'.ne']

#print axioms growth
end SL
