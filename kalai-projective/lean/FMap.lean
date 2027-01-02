import FRank
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ]
def center (g : Finset ι → Eu κ) (d : ℝ) (i : κ) (x : Finset ι) :=
  (Real.sqrt 2 / d) * (g x i - E (fun y => g y i))
def gap (g : Finset ι → Eu κ) (d : ℝ) (x y : Finset ι) := 1 - (dist (g x) (g y) / d)^2
def mag (f : κ → Fn ι) (x : Finset ι) := ∑ i, f i x ^ 2
def marg (f : κ → Fn ι) (x : Finset ι) := 1 - (mag f x + E (mag f))/2

lemma marg_mean (f : κ → Fn ι) (hn : 0 < N ι) : E (marg f) = 1 - E (mag f) := by
  unfold marg
  simp_rw [div_eq_mul_inv,E_sub,E_mul,E_add,E_const hn]
  ring

lemma gap_rep (g : Finset ι → Eu κ) (d : ℝ) (hn : 0 < N ι) (x y : Finset ι) :
    gap g d x y = marg (center g d) x + marg (center g d) y -
      E (marg (center g d)) + gram (center g d) x y := by
  have h (i : κ) : (dist (g x i) (g y i))^2/d^2 =
      (center g d i x)^2/2 + (center g d i y)^2/2 - center g d i x*center g d i y := by
    rw [Real.dist_eq,sq_abs]
    have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    unfold center
    simp only [div_eq_mul_inv]
    linear_combination -((g x i - g y i)^2 * (d⁻¹)^2 / 2) * he
  have ht := sum_congr (s₁:=univ) rfl fun i _ => h i
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,← sum_div,← sum_div] at ht
  rw [marg_mean _ hn,gap,div_pow,EuclideanSpace.dist_eq,Real.sq_sqrt
    (sum_nonneg fun _ _ => sq_nonneg _),ht]
  unfold marg mag gram;ring

theorem sign_bound {d : ℝ} (hd : 0 < d) (h4 : 4 ∣ N ι) (g : Finset ι → Eu κ)
    (hg : ∀ x y, dist (g x) (g y) ≤ d)
    (ho : ∀ x y, edge x y=0 → dist (g x) (g y) = d) :
    dn ι ^ 2 < 10^24*(dn κ+1) := by
  by_cases h : 16 ≤ N ι
  · have hn : 0 < N ι := by omega
    let s : Slack ι κ := {
      size := h
      dvd := h4
      X := gap g d
      f := center g d
      p := marg (center g d)
      ctr := by
        intro i;unfold center;rw [mul_E,E_sub,E_const hn,sub_self,mul_zero]
      xnn := by
        intro x y
        have h1 := (div_le_one hd).mpr (hg x y)
        have h0 := div_nonneg (dist_nonneg (x:=g x) (y:=g y)) hd.le
        unfold gap;nlinarith
      diag := by intro x;simp [gap]
      zero := by intro x y e;simp [gap,ho x y e,hd.ne']
      rep := gap_rep g d hn }
    exact lt_of_not_ge s.notSmall
  · have hl : dn ι < 16 := by exact_mod_cast lt_of_not_ge h
    have h1 : 0 ≤ dn ι := by unfold dn; positivity
    have h2 : 0 ≤ dn κ := by unfold dn; positivity
    nlinarith
#print axioms sign_bound

