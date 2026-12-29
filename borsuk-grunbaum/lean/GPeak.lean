import BUDef
open Real
noncomputable section
namespace G3

def mid : ℝ := 1.608405
def top : ℝ := 3.643568
def a : ℝ := 0.911506
def b : ℝ := 0.902975
def c : ℝ := 0.984670
def C : ℝ := 1.00005
lemma ap : 0 < a := by norm_num [a]
lemma bp : 0 < b := by norm_num [b]
lemma cp : 0 < c := by norm_num [c]
lemma Cp : 0 < C := by norm_num [C]

def ker (x y : ℝ) : ℝ := exp (-(x-y)^2)
def F (y : ℝ) : ℝ := a * ker 0 y + b * ker mid y + c * ker top y

def P (t : ℝ) : ℝ := 1+t+t^2/2+t^3/6+t^4/24+t^5/120
lemma P_le {t : ℝ} (ht : 0 ≤ t) : P t ≤ exp t := by
  have H := Real.sum_le_exp_of_nonneg ht 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  simpa only [P] using H

lemma ker_le {x y : ℝ} :
    ker x y ≤ 1 / P ((x-y)^2/8)^8 := by
  have h0 : 0 < P ((x-y)^2/8) := by unfold P; positivity
  have h1 := pow_le_pow_left₀ h0.le (P_le (by positivity)) 8
  rw [← exp_nat_mul, show (↑(8:ℕ):ℝ)*((x-y)^2/8) = (x-y)^2 by push_cast; ring] at h1
  rw [ker,exp_neg, one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos h0 8) h1

def upper (y : ℝ) : ℝ := a * (1/P ((0-y)^2/8)^8) +
  b * (1/P ((mid-y)^2/8)^8) + c * (1/P ((top-y)^2/8)^8)
lemma F_le_upper (y : ℝ) : F y ≤ upper y :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left ker_le ap.le)
    (mul_le_mul_of_nonneg_left ker_le bp.le)) (mul_le_mul_of_nonneg_left ker_le cp.le)

lemma chord (x l r y : ℝ) (hl : l ≤ y) (hr : y ≤ r) :
    (r-l)*(1-(r-l)^2/4)*ker x y ≤ (r-y)*ker x l + (y-l)*ker x r := by
  have H (v : ℝ) : ((x-y)^2-(x-v)^2+1) * ker x y ≤ ker x v := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    unfold ker
    congr 1
    ring
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (H l) (sub_nonneg.mpr hr))
    (mul_le_mul_of_nonneg_left (H r) (sub_nonneg.mpr hl)))
  have K : 0 ≤ (r-l) * (y-(r+l)/2)^2 * ker x y :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hl.trans hr)) (sq_nonneg _)) (exp_pos _).le
  linarith only [K]

def Interval (l r : ℝ) := ∀ y, l ≤ y → y ≤ r → F y ≤ C
lemma step {l r : ℝ} (h₀ : l < r) (h₁ : r-l < 2)
    (L : upper l ≤ (1-(r-l)^2/4)*C)
    (R : upper r ≤ (1-(r-l)^2/4)*C) : Interval l r := by
  intro y hl hr
  have hp : 0 < (r-l)*(1-(r-l)^2/4) := mul_pos (sub_pos.mpr h₀) (by nlinarith)
  apply le_of_mul_le_mul_left _ hp
  have hL := mul_le_mul_of_nonneg_left ((F_le_upper l).trans L) (sub_nonneg.mpr hr)
  have hR := mul_le_mul_of_nonneg_left ((F_le_upper r).trans R) (sub_nonneg.mpr hl)
  have h := fun x => chord x l r y hl hr
  have H0 := mul_le_mul_of_nonneg_left (h 0) ap.le
  have H1 := mul_le_mul_of_nonneg_left (h mid) bp.le
  have H2 := mul_le_mul_of_nonneg_left (h top) cp.le
  unfold F at hL hR ⊢
  linarith only [hL,hR,H0,H1,H2]

lemma combine {x y z : ℝ} (a : Interval x y) (b : Interval y z) : Interval x z := by
  intro t h k
  exact (le_total t y).elim (a t h) (fun u => b t u k)
#print axioms G3.step
