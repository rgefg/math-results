import GEffective
noncomputable section
open Real Finset
namespace G3

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Word (n : ℕ) := Fin n → Fin 3

def val : Fin 3 → ℝ := ![0,mid,top]
def wt : Fin 3 → ℝ := ![a,b,c]
def num : Fin 3 → ℕ := ![0,1608405,3643568]
lemma np (i : Fin 3) : num i ≤ 4000000 := by fin_cases i <;> norm_num [num]
lemma xp (i : Fin 3) : 0 ≤ val i := by fin_cases i <;> norm_num [val,mid,top]
lemma wp (i : Fin 3) : 0 ≤ wt i := by fin_cases i <;> norm_num [wt,a,b,c]
lemma exact_val (i : Fin 3) : (val i)^2 = ((num i)^2 : ℕ) / (10^12 : ℝ) := by
  fin_cases i <;> norm_num [num,val,mid,top]

def prize (i : Fin 3) : ℝ := wt i * exp (-(val i)^2/2) / C
def cost (y : ℝ) (i : Fin 3) : ℝ := wt i * ker (val i) y / C
lemma prize_total : ∑ i, prize i = gain := by
  rw [Fin.sum_univ_three]
  norm_num [gain,prize,wt,val,←add_div]
  rfl
lemma cost_le (hi : Interval 0 4) (y : ℝ) : ∑ i, cost y i ≤ 1 := by
  rw [Fin.sum_univ_three,cost,cost,cost,←add_div,←add_div,div_le_iff₀ Cp,one_mul]
  exact upper_all hi y

variable {n : ℕ}
def point (u : Word n) : E n := (WithLp.equiv 2 (Fin n → ℝ)).symm (val ∘ u)
def mass (u : Word n) : ℝ := ∏ i, prize (u i)
def cap (y : E n) (u : Word n) : ℝ := ∏ i, cost (y i) (u i)

lemma cap_nonneg (y : E n) (u : Word n) : 0 ≤ cap y u := by
  exact Finset.prod_nonneg (fun i _ => div_nonneg (mul_nonneg (wp _) (exp_pos _).le) Cp.le)
lemma total (n : ℕ) : ∑ u : Word n, mass u = gain^n := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin n => Fin 3) (fun _ i => prize i)
  rw [←show (∏ j : Fin n, ∑ i, prize i) = ∑ u : Word n, mass u from h]
  simp only [prize_total, Finset.prod_const, Finset.card_univ,Fintype.card_fin]
lemma cap_total (hi : Interval 0 4) (y : E n) : ∑ u, cap y u ≤ 1 := by
  unfold cap
  rw [←Fintype.prod_sum (κ:=fun _ : Fin n => Fin 3) (fun j i => cost (y j) i)]
  exact Finset.prod_le_one (fun j _ => Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (wp _) (exp_pos _).le) Cp.le) (fun j _ => cost_le hi _)

lemma dist_sq (u : Word n) (y : E n) :
    dist (point u) y ^ 2 = ∑ i, (val (u i)-y i)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [Real.dist_eq,sq_abs]
  rfl

lemma norm_sq (u : Word n) : ‖point u‖ ^ 2 = ∑ i, val (u i)^2 := by
  simpa using dist_sq u 0

lemma mass_le (u : Word n) (y : E n)
    (hy : dist (point u) y ^ 2 ≤ ‖point u‖ ^ 2 / 2) : mass u ≤ cap y u := by
  rw [norm_sq, dist_sq] at hy
  unfold mass cap prize cost ker
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ←Real.exp_sum, ←Real.exp_sum]
  have h : 0 ≤ ∏ _i : Fin n, C := Finset.prod_nonneg fun _ _ => Cp.le
  apply div_le_div_of_nonneg_right _ h
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => wp _)
  rw [Real.exp_le_exp,←Finset.sum_div,Finset.sum_neg_distrib,Finset.sum_neg_distrib]
  linarith only [hy]

def bucket (u : Word n) : Fin (n*16000000000000+1) :=
  ⟨∑ i, (num (u i))^2, Nat.lt_succ_of_le (by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      Nat.pow_le_pow_left (np (u i)) 2)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h)⟩

lemma bucket_norm (u : Word n) : ‖point u‖ ^ 2 = ((bucket u).val : ℝ) / (10^12 : ℝ) := by
  rw [norm_sq]
  simp only [exact_val,←Finset.sum_div,bucket,Nat.cast_sum,Nat.cast_pow]

lemma dia (u v : Word n) (h : bucket u = bucket v) :
    dist (point u) (point v) ^ 2 ≤ 2 * ‖point u‖ ^ 2 := by
  have he : ‖point u‖ ^ 2 = ‖point v‖ ^ 2 := by rw [bucket_norm,bucket_norm,h]
  rw [two_mul, he,←he, show ‖point u‖ ^ 2 + ‖point u‖ ^ 2 =
    ‖point u‖ ^ 2 + ‖point v‖ ^ 2 by rw [he]]
  rw [norm_sq,norm_sq,←Finset.sum_add_distrib,dist_sq]
  exact Finset.sum_le_sum fun i _ => by
    change (val (u i) - val (v i)) ^ 2 ≤ _
    nlinarith only [mul_nonneg (xp (u i)) (xp (v i))]

#print axioms dia
