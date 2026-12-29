import PBLocalA
import Mathlib.Tactic.LinearCombination

noncomputable section
open Complex

namespace PB

lemma qlog {b d R t : ℝ} {w : ℂ}
    (hR : R = b^2+d^2) (hsmall : R ≤ 0.000000000000000000000001)
    (ht : t ≤ 1/3) (ht' : 1 - 3*t ≤ 0.00000000000001)
    (h : 1-t^2+(256*b^2-d^2)/9-0.00000001*R ≤ w.re) :
    Real.log (1-t^2) - Real.log ‖w‖ ≤ (-256*b^2+d^2)/8+(1/1000000)*R := by
  let q := (-256*b^2+d^2)/8+(1/1000000)*R
  let L := 1-t^2+(256*b^2-d^2)/9-0.00000001*R
  have hp : 0 < 1-t^2 := by
    have h₁ : 0 ≤ t := by linarith
    nlinarith
  have hr : 0 ≤ R := by rw [hR]; positivity
  have hq : |q| ≤ 33*R := by unfold q; rw [abs_le]; constructor <;> nlinarith
  have hL : |L-8/9| ≤ (1/1000000000) := by
    have ht₁ : 0 ≤ 1/3-t := by linarith
    have ht₂ : 0 ≤ t := by linarith
    have ht₃ : 1/9 - 0.0000000001 ≤ t^2 := by nlinarith [sq_nonneg (t-1/3)]
    unfold L
    rw [abs_le]
    constructor <;> nlinarith
  have h₁ : 0 < 1+q := by linarith [(abs_le.mp hq).1]
  have h₂ := mul_le_mul hq hL (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 1-t^2 ≤ (1+q)*L := by
    have hx : (8/10000000)*R ≤ q*(8/9)+L-(1-t^2) := by unfold q L; nlinarith
    have hh := (abs_le.mp h₂).1
    
    linear_combination hx + hh + (767/1000000000) * hr
  have h₄ : 1-t^2 ≤ (1+q)*w.re :=
    h₃.trans (mul_le_mul_of_nonneg_left h h₁.le)
  simpa only [add_sub_cancel_left] using ratio hp h₁ h₄

theorem local_small (x y t θ : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 0.00000000000001)
    (hy : |y| ≤ 0.00000000000001) (ht : t ≤ 1/3)
    (ht' : 1 - 3*t ≤ 0.00000000000001) (hθ : |θ| ≤ 0.00000000000001) :
    B x y t θ (-15*(x+1-3*t)) ≤ y^2 - x^2 + 0.01*(x^2+y^2) := by
  let b := x+1-3*t
  have hxb : x ≤ b := by unfold b; linarith
  have hb : |b| ≤ 0.00000000000002 := by unfold b; rw [abs_le]; constructor <;> linarith
  have hd : |y+θ| ≤ 0.00000000000002 :=
    (abs_add_le _ _).trans (by linarith)
  have hR : b^2+(y+θ)^2 ≤ 0.000000000000000000000001 := by
    nlinarith [sq_abs b,sq_abs (y+θ),abs_nonneg b,abs_nonneg (y+θ)]
  have he := qlog rfl hR ht ht' (quad_err (b:=b) rfl hx ht rfl hR hb hd)
  have hs : (y+θ)^2 ≤ 2*((θ-15*y)^2+(16*y)^2) := by nlinarith [sq_nonneg (θ-31*y)]
  have hp : x^2 ≤ b^2 := by nlinarith
  change B x y t θ (-15*b) ≤ _
  unfold B
  dsimp only
  rw [show x- -15*b=x+15*b by ring]
  have ht := sq_nonneg (θ-15*y)
  
  linear_combination he / 2 + hs / 2000000 + (1/240 - 1/1000000) * ht + 
    (1999999/2000000) * hp + (19999/2000000)*sq_nonneg x + (9744/1000000)*sq_nonneg y

theorem local_estimate :
    ∃ η : ℝ, 0 < η ∧ ∀ x y t θ : ℝ, 0 ≤ x → x ≤ η → |y| ≤ η →
      t ≤ 1/3 → 1 - 3*t ≤ η → |θ| ≤ η →
      B x y t θ (-15*(x+1-3*t)) ≤ y^2 - x^2 + 0.01*(x^2+y^2) :=
  ⟨0.00000000000001,by norm_num,local_small⟩

#print axioms local_estimate

end PB
