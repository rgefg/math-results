import SLFinal
import SpLimitProof
import SpAGrowth
import SpABM
import SpBCenter
import SpBComplete
import SpBDigits
import SpCLimit
import SpCRatio
noncomputable section
open MeasureTheory Filter Real Topology
open scoped RealInnerProductSpace
namespace SL

theorem sector_limit (d c : ℝ) (hd : 0≤d) (hd' : d<1) (hc : 0≤c) (hcd : c≤d) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => (sMin d c n / ballVol n) ^ (1/(n:ℝ))) atTop (𝓝 r) :=
  sphereTransfer spComplete bm panelBM digitBound growth spCenter count spLimit hd hd' hc hcd

theorem spherical_limit (d c t : ℝ) (hd : 0≤d) (hd' : d<1) (hc : 0≤c) (hcd : c≤d)
    (ht : 0<t) (ht' : t<1) :
    ∃ r : ℝ, ∀ (e : ∀ n, E n), (∀ n, 0<n → ‖e n‖=1) →
      Tendsto (fun n : ℕ =>
        (sInf {v : ℝ | ∃ A : Set (E n), Acute d A ∧ v = volume.real (Sector c A)}
          / volume.real (Sector t {e n})) ^ (1 / ((n:ℝ)-1))) atTop (𝓝 r) := by
  obtain ⟨r,hr⟩ := sector_limit d c hd hd' hc hcd
  exact ⟨r / √(1-t^2),sectorRatioLimit (sMin d c)
    (fun n hn => le_csInf (snonempty spComplete hn hd hd' c) (sbdd d c n)) r hr t ht ht'⟩

/-- The parameter z is the cosine of the width. Nonnegative z uses complete
spherical bodies directly, negative z uses their positive polars. -/
theorem spherical_blaschke_lebesgue (z : ℝ) (hz : -1<z) (hz' : z<1) :
    ∃ r : ℝ, ∀ (e : ∀ n, E n), (∀ n, 0<n → ‖e n‖=1) →
      Tendsto (fun n : ℕ =>
        (sInf {v : ℝ | ∃ A : Set (E n), Acute |z| A ∧ v = volume.real (Sector (max z 0) A)}
          / volume.real (Sector (√((1+z)/2)) {e n})) ^ (1 / ((n:ℝ)-1))) atTop (𝓝 r) := by
  apply spherical_limit _ _ _ (abs_nonneg _) (abs_lt.mpr ⟨hz,hz'⟩) (le_max_right _ _)
    (max_le (le_abs_self _) (abs_nonneg _)) (sqrt_pos_of_pos (by linarith))
  exact (Real.sqrt_lt (by linarith) (by norm_num)).mpr (by linarith)
#print SL.Acute
#print SL.Sector
#print SL.spherical_blaschke_lebesgue
#print axioms SL.spherical_blaschke_lebesgue
#print axioms SL.schramm_problem_2_existence
end SL
