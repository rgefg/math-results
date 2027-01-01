import BUDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
set_option maxHeartbeats 1500000
def κ : ℝ := 1 / 1000000
def β : ℝ := 0.784
def ρ : ℝ := √(√(1/2))
def line (l : ℝ) := 1.0061 - 0.232*l
def Q (h : ℝ) := 0.11611 + 0.19748 * (1-h)
def support (h a : ℝ) :=
  β * √h * a + √(1-a^2) * √(Q h) * line (a^2/(1-a^2))

lemma Q_bounds {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) :
    0.116 ≤ Q h ∧ Q h ≤ 0.314 := by unfold Q; constructor <;> linarith

lemma line_pos {l : ℝ} (hu : l ≤ 1) : 0 < line l := by
  unfold line
  linarith

lemma rho_sq : ρ^2 = √(1/2) := Real.sq_sqrt (by positivity)
lemma rho_bounds : 0.84089 ≤ ρ ∧ ρ ≤ 0.8409 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have h' : 0 ≤ √(1/2) := by positivity
  have e : 0 ≤ ρ := Real.sqrt_nonneg _
  have r := rho_sq
  have h₁ : 0.707106 ≤ √(1/2) := by nlinarith
  have h₂ : √(1/2) ≤ 0.707107 := by nlinarith
  constructor <;> nlinarith

lemma Q_ok {h : ℝ} (hu : h ≤ 1) :
    (1-β*ρ)^2 + (β*ρ^2-s)^2*(1-h) ≤ Q h := by
  obtain ⟨a,b⟩ := rho_bounds
  have e := rho_sq
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have h₃ : 0 ≤ √(1/2) := by positivity
  have h₄ : √(1/2) ≤ 0.707107 := by nlinarith
  have f : (1-β*ρ)^2 ≤ 0.11611 := by
    unfold β
    nlinarith
  have g : (β*ρ^2-s)^2 ≤ 0.19748 := by
    rw [e]
    unfold β s
    nlinarith
  exact add_le_add f (mul_le_mul_of_nonneg_right g (by linarith))

lemma reverse_bound {l p q r : ℝ}
    (hl : 0 ≤ l)
    (hr : (line l) < r)
    (h₁ : q-p ≤ (1+l+κ)/(2*1.085) + 1.085/2)
    (h₂ : p+l*r ≤ 1.35/2*(1-l^2+2*κ-q^2)+(1-r^2)/(2*1.35)+κ) :
    q ≤ line l := by
  by_contra! h
  unfold line at hr h
  unfold κ at h₁ h₂
  have hlin : (1+1.35*0.965)*q+(0.176+0.965/1.35)*r+
      (-1/(2*1.085)+0.965+1.35*0.176)*l ≤
      1.085/2+(1+1/1000000)/(2*1.085)+1.35/2*(1+2*(1/1000000))+
      1/(2*1.35)+1/1000000+1.35/2*0.965^2+(0.965+1.35*0.176)^2/(2*1.35) := by
    linear_combination h₁ + h₂ + (1.35/2)*sq_nonneg (q-0.965) +
      (1/(2*1.35))*sq_nonneg (r-0.965+1.35*(l-0.176))
  norm_num at hr h hlin
  linarith only [hr,h,hlin,hl]

lemma cert_ring {h a m u v l : ℝ} (hh : 0 ≤ h)
    (hu : u^2 = Q h) (hm : m^2 = h) (hw : v^2 + a^2 = 1)
    (hl : v^2*l = a^2) :
    1 + s^2*(1-h) + (v*(β*m*a + v*u*line l))^2 ≤ 1.34092 := by
  let R := 1.2381*u*(2*v^2-1)+2*β*m*v*a
  let L := 1.2381^2*Q h+β^2*h
  have hR : R^2 ≤ L := by
    have e : (2*v^2-1)^2+(2*v*a)^2 = 1 := by
      linear_combination 4*v^2*hw
    have e' : R^2+(1.2381*u*(2*v*a)-β*m*(2*v^2-1))^2 = L := by
      unfold R L
      linear_combination
        (1.2381^2*u^2+β^2*m^2)*e + 1.2381^2*hu + β^2*hm
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) e'.le
  have hh' : v*(β*m*a+v*u*line l) = (0.7741*u+R)/2 := by
    unfold R line
    linear_combination -0.232*u*hl - 0.232*u*hw
  rw [hh']
  have hY : 2*u*R ≤ 1.823*Q h + L/1.823 := by
    linear_combination (1/1.823)*sq_nonneg (1.823*u-R)+1.823*hu+(1/1.823)*hR
  have hZ : 1+s^2*(1-h)+(0.7741^2*Q h+L+
      0.7741*(1.823*Q h+L/1.823))/4 ≤ 1.34092 := by
    unfold L s β Q
    ring_nf; linarith only [hh]
  linear_combination hZ + (0.7741/4)*hY + (0.7741^2/4)*hu + (1/4)*hR

lemma cert {h a : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (ha : a^2 ≤ 1/2) :
    1 + s^2*(1-h) + (1-a^2)*(support h a)^2 ≤ 1.34092 := by
  have he := Real.sq_sqrt (show 0 ≤ 1-a^2 by linarith)
  have hv := (Q_bounds h0 h1).1
  have hh := cert_ring (a:=a) (l:=a^2/(1-a^2)) h0
    (Real.sq_sqrt (show 0 ≤ Q h by linarith)) (Real.sq_sqrt h0)
    (show (√(1-a^2))^2+a^2=1 by linarith)
    (by rw [he,mul_div_cancel₀ _ (by linarith : 1-a^2 ≠ 0)])
  unfold support
  rwa [mul_pow,he] at hh
#print axioms cert
#print axioms reverse_bound
end BU
