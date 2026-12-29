import BULat
import BCBase
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
set_option maxHeartbeats 1500000
def βC : ℝ := 0.86
def lineC (l : ℝ) := (13273/11100) - (65/111)*l
def QC (h : ℝ) := 0.06729 + 0.14807 * (1-h)
def supportC (h a : ℝ) :=
  βC * √h * a + √(1-a^2) * √(QC h) * lineC (a^2/(1-a^2))

lemma QC_bounds {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) :
    0.067 ≤ QC h ∧ QC h ≤ 0.216 := by unfold QC; constructor <;> linarith

lemma lineC_pos {l : ℝ} (hu : l ≤ 1) : 0 < lineC l := by
  unfold lineC
  linarith

lemma certC_ring {h a m u v l : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hu : u^2 = QC h) (hm : m^2 = h) (hw : v^2 + a^2 = 1)
    (hl : v^2*l = a^2) :
    1 + sC^2*(1-h) + (v*(βC*m*a + v*u*lineC l))^2 ≤ 1.328295 := by
  let R := (6591/3700)*u*(2*v^2-1)+2*βC*m*v*a
  let L := (6591/3700)^2*QC h+βC^2*h
  have hR : R^2 ≤ L := by
    have e : (2*v^2-1)^2+(2*v*a)^2 = 1 := by
      linear_combination 4*v^2*hw
    have e' : R^2+((6591/3700)*u*(2*v*a)-βC*m*(2*v^2-1))^2 = L := by
      unfold R L
      linear_combination
        ((6591/3700)^2*u^2+βC^2*m^2)*e + (6591/3700)^2*hu + βC^2*hm
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) e'.le
  have hh' : v*(βC*m*a+v*u*lineC l) = ((6773/11100)*u+R)/2 := by
    unfold R lineC
    linear_combination -(65/111)*u*hl - (65/111)*u*hw
  rw [hh']
  have hY : 2*u*R ≤ 2.507*QC h + L/2.507 := by
    linear_combination (1/2.507)*sq_nonneg (2.507*u-R)+2.507*hu+(1/2.507)*hR
  have hZ : 1+sC^2*(1-h)+((6773/11100)^2*QC h+L+
      (6773/11100)*(2.507*QC h+L/2.507))/4 ≤ 1.328295 := by
    unfold L sC βC QC
    ring_nf; linarith only [hh,hh1]
  linear_combination hZ + ((6773/11100)/4)*hY + ((6773/11100)^2/4)*hu + (1/4)*hR

lemma certC {h a : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (ha : a^2 ≤ 1/2) :
    1 + sC^2*(1-h) + (1-a^2)*(supportC h a)^2 ≤ 1.328295 := by
  have he := Real.sq_sqrt (show 0 ≤ 1-a^2 by linarith)
  have hv := (QC_bounds h0 h1).1
  have hh := certC_ring (a:=a) (l:=a^2/(1-a^2)) h0 h1
    (Real.sq_sqrt (show 0 ≤ QC h by linarith)) (Real.sq_sqrt h0)
    (show (√(1-a^2))^2+a^2=1 by linarith)
    (by rw [he,mul_div_cancel₀ _ (by linarith : 1-a^2 ≠ 0)])
  unfold supportC
  rwa [mul_pow,he] at hh
#print axioms certC
end BU
