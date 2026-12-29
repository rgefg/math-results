import SpBase
import SLCLimit
open MeasureTheory Filter Real Topology
open scoped RealInnerProductSpace
noncomputable section
namespace SL

theorem spLimit : SpLimit := by
  rintro v hv ⟨C, hC, h⟩
  refine normalized_limit v (fun n => C * (n:ℝ)^6) hv
    (by intro n hn; positivity) ?_ h
  have hc : Tendsto (fun m : ℕ => C ^ (1 / (m:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl hC.ne')
  have hm : Tendsto (fun m : ℕ => (m:ℝ) ^ (1 / (m:ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hu := hc.mul (hm.pow 6)
  rw [one_pow, one_mul] at hu
  refine hu.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_comm (↑(6:ℕ) : ℝ), Real.rpow_mul_natCast (by positivity)]

lemma cap_grid (δ : ℝ) (hd : 0 < δ) :
    ∃ s : Finset ℝ, 0 < s.card ∧ ∀ x : ℝ, |x| ≤ 1 → ∃ y ∈ s, |x-y| < δ := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).elim_finite_subcover
    (fun y : ℝ => Metric.ball y δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hd⟩)
  have hc : ∀ x : ℝ, |x| ≤ 1 → ∃ y ∈ s, |x-y| < δ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (abs_le.mp hx))
    exact ⟨y, hy, by simpa [Metric.mem_ball, Real.dist_eq] using hxy⟩
  obtain ⟨y, hy, _⟩ := hc 0 (by norm_num)
  exact ⟨s, Finset.card_pos.mpr ⟨y, hy⟩, hc⟩

lemma cap_shift {n : ℕ} {A B : Set (E n)} (hB : volume B ≠ ⊤)
    (s : Finset ℝ) (f : ℝ → E n)
    (h : ∀ x ∈ A, ∃ y ∈ s, x + f y ∈ B) :
    volume.real A ≤ (s.card:ℝ) * volume.real B := by
  let D (y : ℝ) := (fun x => x + f y) ⁻¹' B
  have hs : A ⊆ ⋃ y ∈ s, D y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hxy⟩
  have he (y : ℝ) : volume (D y) = volume B :=
    measure_preimage_add_right volume (f y) B
  have hi : volume (⋃ y ∈ s, D y) ≤ ∑ _y ∈ s, volume B := by
    simpa only [he] using (measure_biUnion_finset_le (μ := volume) s D)
  have ha := (measure_mono hs).trans hi
  unfold Measure.real
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← ENNReal.toReal_sum (fun _ _ => hB)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => hB)) ha

lemma cap_ball_volume (n : ℕ) (hn : 0<n) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : E n) r) = r^n * ballVol n := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold ballVol Measure.real
  rw [Measure.addHaar_ball volume _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma cap_shift_eq {n : ℕ} (e x : E n) (he : ‖e‖ = 1) (w : ℝ) :
    ‖x+w • e‖^2 = ‖x‖^2 - ⟪x,e⟫^2 + (⟪x,e⟫+w)^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

#print axioms SL.spLimit
end SL
