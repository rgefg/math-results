import DPHard
import DPVolume
import VAHeavy
import VAUpper
import DPBCross
open Filter Metric Real MM MM.DP
set_option maxHeartbeats 1800000

theorem prescribed_diameter_strict (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ 1 < Real.sqrt (1/b^2+1/2)-ε ∧ 0 < b/2-ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ (Real.sqrt (1/b^2+1/2)-ε)^n ∧
          ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
          ∀ x ∈ S, ∃ j, dist x (Y j) ≤ b/2-ε := by
  let s := (b/2)^2
  have hs : 0<s := by unfold s;positivity
  have hu : s≤1/4 := by unfold s;nlinarith
  obtain ⟨t,ht,hts,hh⟩ := hard cross cap_upper (heavy small) hs hu
  have hB := B_lo hs hu
  have he : exp (B s) = √(1/b^2+1/2) := by
    have he' : exp (B s)^2 = 1/b^2+1/2 := by
      rw [expB hs,U];unfold s;field_simp;ring
    rw [←he',Real.sqrt_sq (exp_pos _).le]
  have hr₀ : 0<s-t := by linarith
  have hsl : √(s-t) < b/2 := (Real.sqrt_lt hr₀.le (by positivity)).mpr (by unfold s;linarith)
  obtain ⟨r,hr,hr'⟩ := exists_between hsl
  let A := B s-t/2
  have hL : 0<B s-t := by linarith
  have hA : B s-t<A := by unfold A;linarith
  have ha : 1<exp A := Real.one_lt_exp_iff.mpr (by linarith)
  have hl : exp A < √(1/b^2+1/2) := by rw [←he,Real.exp_lt_exp]; unfold A;linarith
  let ε := min (b/2-r) (√(1/b^2+1/2)-exp A)
  have hε : 0<ε := lt_min (by linarith) (by linarith)
  have hc : exp A ≤ √(1/b^2+1/2)-ε := le_sub_comm.mpr (min_le_right _ _)
  have hr₁ : r ≤ b/2-ε := le_sub_comm.mpr (min_le_left _ _)
  refine ⟨ε,hε,ha.trans_le hc,((Real.sqrt_nonneg _).trans_lt hr).trans_le hr₁,?_⟩
  filter_upwards [cover hr₀ hr hL hA hh] with n h
  intro S hbd hd
  obtain ⟨k,hk,Y,hy⟩ := h S hbd hd
  refine ⟨k,hk.trans (pow_le_pow_left₀ (exp_pos A).le hc n),Y,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hy x hx
  rw [sub_sub_cancel] at hj
  exact ⟨j,hj.trans hr₁⟩
#print prescribed_diameter_strict
#print axioms prescribed_diameter_strict
