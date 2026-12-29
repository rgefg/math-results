import SLCScalar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
open MeasureTheory Filter Real Topology
noncomputable section
namespace SL

def halfRatio (n : ℕ) := Gamma ((n:ℝ) / 2 + 1) / Gamma ((n:ℝ) / 2 + 1/2)

lemma halfRatio_bounds (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ halfRatio n ∧ halfRatio n ≤ 2 * n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n:ℝ) / 2 + 1/2 ∈ Set.Ici (2:ℝ) := by
    simp only [Set.mem_Ici]
    linarith
  have hb : (n:ℝ) / 2 + 1 ∈ Set.Ici (2:ℝ) := by
    simp only [Set.mem_Ici]
    linarith
  have hc : (n:ℝ) / 2 + 1/2 + 1 ∈ Set.Ici (2:ℝ) := by
    simp only [Set.mem_Ici]
    linarith
  have hp := Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 + 1/2 by positivity)
  unfold halfRatio
  constructor
  · rw [one_le_div hp]
    exact Gamma_strictMonoOn_Ici.monotoneOn ha hb (by linarith)
  · apply le_trans _ (show (n:ℝ) / 2 + 1/2 ≤ 2 * n by linarith)
    rw [div_le_iff₀ hp, ← Gamma_add_one (by positivity)]
    exact Gamma_strictMonoOn_Ici.monotoneOn hb hc (by linarith)

lemma small_factor (z : ℕ → ℝ) (hz : ∀ n, 3 ≤ n → 1 ≤ z n ∧ z n ≤ 2*n) :
    Tendsto (fun n : ℕ => z n ^ (1/(n:ℝ))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (root_factor 2 (by norm_num)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact Real.one_le_rpow (hz n hn).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact Real.rpow_le_rpow (zero_le_one.trans (hz n hn).1) (hz n hn).2 (by positivity)

def correction (n : ℕ) := halfRatio n * (√π * Stirling.stirlingSeq n) * √(2*(n:ℝ))

lemma correction_pos (n : ℕ) (hn : 0 < n) : 0 < correction n := by
  have h1 := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + 1 by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + 1/2 by positivity)
  unfold correction halfRatio Stirling.stirlingSeq
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  positivity

lemma correction_limit :
    Tendsto (fun n : ℕ => correction n ^ (1/(n:ℝ))) atTop (𝓝 1) := by
  have h1 := small_factor halfRatio halfRatio_bounds
  have h2 : Tendsto (fun n : ℕ => (√π * Stirling.stirlingSeq n) ^ (1 / (n:ℝ)))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := √π)).mul
      Stirling.tendsto_stirlingSeq_sqrt_pi).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl (by positivity))
  have h3 := small_factor (fun n => √(2*(n:ℝ))) (by
    intro n hn
    have h : (3:ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hall := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h := zero_le_one.trans (halfRatio_bounds n hn).1
  have hs : 0 ≤ Stirling.stirlingSeq n := by unfold Stirling.stirlingSeq; positivity
  unfold correction
  rw [← Real.mul_rpow h (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]

lemma gamma_square (n : ℕ) (hn : 0 < n) :
    Gamma ((n:ℝ)/2 + 1)^2 = correction n * ((n:ℝ)/(2 * exp 1))^n := by
  have hg := Real.Gamma_mul_Gamma_add_half_of_pos
    (show 0 < (n:ℝ)/2 + 1/2 by positivity)
  rw [show (n:ℝ)/2 + 1/2 + 1/2 = n/2 + 1 by ring,
    show 2*((n:ℝ)/2 + 1/2) = n+1 by ring,
    show 1-((n:ℝ)+1) = -(n:ℝ) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hg
  have h : Gamma ((n:ℝ)/2 + 1/2) ≠ 0 :=
    (Gamma_pos_of_pos (by positivity)).ne'
  calc
    _ = halfRatio n * (Gamma ((n:ℝ)/2 + 1/2) * Gamma ((n:ℝ)/2 + 1)) := by
      unfold halfRatio
      field_simp
      ring
    _ = _ := by
      rw [hg, correction, Stirling.stirlingSeq]
      rw [div_pow, div_pow, mul_pow]
      have hp : (n:ℝ)^n ≠ 0 := by positivity
      field_simp
      ring

lemma ballVol_formula (n : ℕ) (hn : 0 < n) :
    ballVol n = (√π)^n / Gamma ((n:ℝ)/2+1) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + 1 by positivity)
  unfold ballVol Measure.real
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma ballVol_pos (n : ℕ) (hn : 0 < n) : 0 < ballVol n := by
  have h := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + 1 by positivity)
  rw [ballVol_formula n hn]
  positivity

lemma ballVol_square (n : ℕ) (hn : 0 < n) :
    (amp ballVol n)^2 = 2 * π * exp 1 / (correction n ^ (1 / (n:ℝ))) := by
  have h1 := correction_pos n hn
  have h2 := ballVol_pos n hn
  have hs : (ballVol n)^2 = π^n / (correction n * ((n:ℝ)/(2 * exp 1))^n) := by
    rw [ballVol_formula n hn, div_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      Real.sq_sqrt pi_nonneg, gamma_square n hn]
  unfold amp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast h2.le, mul_comm (1 / (n:ℝ)),
    Real.rpow_natCast_mul h2.le, hs, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow h1.le (by positivity), one_div,
    Real.pow_rpow_inv_natCast (by positivity) hn.ne',
    Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  field_simp
  ring

lemma ballVol_limit :
    Tendsto (amp ballVol) atTop (𝓝 √(2 * π * exp 1)) := by
  have h := ((tendsto_const_nhds (x := 2 * π * exp 1)).div correction_limit one_ne_zero).sqrt
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [← ballVol_square n hn, Real.sqrt_sq]
  exact mul_nonneg (sqrt_nonneg _) (Real.rpow_nonneg (ballVol_pos n hn).le _)
end SL
