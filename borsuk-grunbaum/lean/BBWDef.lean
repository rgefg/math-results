import BASemi
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
def covary {n : ℕ} (f : E n → E n) (t : ℝ) := pair (ga n) f (heat t f)
def xx : Fin 5 → ℝ := ![0.88,0.70,1,0.26,-0.69]
def yy : Fin 5 → ℝ := ![0.26,-0.69,0,0,0]
def cc : Fin 5 → ℝ := ![0.86*0.59,0.86*0.41,-0.116,-0.65*0.86*0.59,-0.65*0.86*0.41]
end BU.AuxP
