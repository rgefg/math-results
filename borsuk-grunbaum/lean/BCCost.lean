import BCParams
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {a h : ℝ} {f x : E n}
set_option maxHeartbeats 700000

lemma Layer.sup_bounds (L : Layer f a) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ supportC h a ∧ supportC h a ≤ 2 := by
  have hq : 0 ≤ QC h := by linarith [(QC_bounds h0 h1).1]
  have hw : 0 < 1-a^2 := L.pos
  have h₀ : 0 ≤ √h := sqrt_nonneg _
  have h₂ : √h ≤ 1 := by nlinarith [sq_sqrt h0]
  have h₃ : √(1-a^2) ≤ 1 := by nlinarith [sq_sqrt hw.le]
  have h₄ : √(QC h) ≤ 0.5 := by nlinarith [sq_sqrt hq,(QC_bounds h0 h1).2]
  have h₅ : lineC (level a) ≤ 1.20 := by unfold lineC; linarith [L.l0]
  have ht := lineC_pos L.l1
  have hh : βC * √h * a ≤ βC :=
    (mul_le_of_le_one_right (mul_nonneg (by norm_num [βC]) h₀) L.one).trans
      (mul_le_of_le_one_right (by norm_num [βC]) h₂)
  have hh' : √(1-a^2)*√(QC h)*lineC (level a) ≤ 0.6 :=
    le_trans (mul_le_mul ((mul_le_of_le_one_left (sqrt_nonneg _) h₃).trans h₄)
      h₅ ht.le (by norm_num)) (by norm_num)
  unfold supportC
  change 0 ≤ βC * √h * a + √(1-a^2) * √(QC h) * lineC (level a) ∧ _
  refine ⟨add_nonneg (mul_nonneg (mul_nonneg (by norm_num [βC]) h₀) L.lo)
    (mul_nonneg (by positivity) ht.le), (add_le_add hh hh').trans ?_⟩
  norm_num [βC]

def push (n : ℕ) (a h : ℝ) (f x : E n) :=
  (√(n:ℝ)*(supportC h a + 6*κ)) • resid a f x

lemma Layer.push_cost (L : Layer f a) (hx : InLayer f a x)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (n:ℝ)*(1+sC^2*(1-h)) + ‖push n a h f x‖^2 ≤ 1.328335 * (n:ℝ) := by
  have bound := certC h0 h1 L.hi
  obtain ⟨hlo,hhi⟩ := L.sup_bounds h0 h1
  have hS : (supportC h a + 6*κ)^2 ≤ (supportC h a)^2 + 0.000025 := by
    unfold κ
    nlinarith
  have hT : (1-a^2)*(supportC h a+6*κ)^2 ≤ (1-a^2)*(supportC h a)^2 + 0.000025 := by
    linarith [mul_le_mul_of_nonneg_left hS L.pos.le,sq_nonneg a]
  have hV : 1+sC^2*(1-h) + (supportC h a+6*κ)^2 * ‖resid a f x‖^2 ≤ 1.328335 := by
    linarith [mul_le_mul_of_nonneg_left (L.cost hx) (sq_nonneg (supportC h a+6*κ))]
  rw [push,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hV (show 0 ≤ (n:ℝ) by positivity)]

lemma Layer.push_gain (L : Layer f a) (hx : InLayer f a x)
    {y : E n} (hy : InLayer f a y) (he : ⟪x,y⟫ ≤ δ)
    (hn : 0 < n) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    √(n:ℝ)*(supportC h a + 2*κ) < ⟪x-y,push n a h f x⟫ := by
  obtain ⟨hlo,hhi⟩ := L.sup_bounds h0 h1
  rw [push,real_inner_smul_right,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (L.gain hx hy he) ?_)
  · unfold κ
    linarith
  · unfold κ
    linarith
#print axioms Layer.push_cost
end BU
