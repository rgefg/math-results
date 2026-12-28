import APadicAE
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
open MeasureTheory
namespace AIndependent.Fug
variable (p n q : ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
noncomputable def digitSet (eq : q=p^n) (A : Set (ZMod q × ZMod q)) : Set (P×P) := by
  subst q
  exact (embedPair p) '' ((padicPair p n) ⁻¹' A)

theorem standard_haar_tiling [MeasurableSpace (P×P)] [BorelSpace (P×P)]
    (eq : q=p^n) (A : Set (ZMod q × ZMod q)) :
  AETile (Measure.addHaar : Measure (P×P)) (digitSet p n q eq A) ↔ Tile A := by
  subst q
  exact padic_plane_ae_tiling p n Measure.addHaar _
#print axioms standard_haar_tiling
#check standard_haar_tiling
end AIndependent.Fug
