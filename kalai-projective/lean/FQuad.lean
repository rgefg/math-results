import FSpectral
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Fn (ι : Type) := Finset ι → ℝ
abbrev KFn (ι : Type) := Finset ι → Finset ι → ℝ
def bil (k : KFn ι) (f g : Fn ι) : ℝ := E fun x => E fun y => k x y * (f x*g y)
def dia (k : KFn ι) (a : Finset ι) : ℝ := bil k (ch a) (ch a)
def gram {κ : Type} [Fintype κ] (v : κ → Fn ι) : KFn ι := fun x y => ∑ i, v i x * v i y
def mix (k l : KFn ι) : ℝ := E fun x => E fun y => k x y * l x y
def van (k : KFn ι) := ∀ x y, edge x y = 0 → k x y = 0

lemma bil_sep (f g u v : Fn ι) : bil (fun x y => u x * v y) f g =
    (E fun x => u x * f x) * E fun y => v y * g y := by
  unfold bil
  simp_rw [show ∀ x y, u x * v y * (f x * g y) = u x * f x * (v y * g y) by intros;ring]
  simp_rw [mul_E,E_mul]
lemma bil_gram {κ : Type} [Fintype κ] (v : κ → Fn ι) (f g : Fn ι) :
    bil (gram v) f g = ∑ i, (E fun x => v i x * f x) * E fun y => v i y * g y := by
  unfold bil gram; simp_rw [sum_mul,E_sum]
  exact sum_congr rfl fun i _ => bil_sep _ _ (v i) (v i)
lemma mix_gram {κ : Type} [Fintype κ] (k : KFn ι) (v : κ → Fn ι) :
    mix k (gram v) = ∑ i, bil k (v i) (v i) := by
  unfold mix gram bil; simp_rw [mul_sum,E_sum]
lemma mix_comm (k l : KFn ι) : mix k l = mix l k := by
  unfold mix;apply E_congr;intro;apply E_congr;intro;ring

lemma dia_compl (k : KFn ι) (a : Finset ι) : dia k aᶜ = dia k a := by
  have he (f : Fn ι) : (E fun x => f x * ch aᶜ x) = E fun x => f x * ch a x := cf_compl f a
  have eq (b : Finset ι) :
      dia k b = E fun x => (E fun y => k x y * ch b y) * ch b x := by
    unfold dia bil
    apply E_congr;intro x;rw [← E_mul];apply E_congr;intro;ring
  rw [eq,eq];simp_rw [he]

lemma dia_trace (k : KFn ι) :
    ∑ a, dia k a = 2 * E fun x => k x x := by
  have h (x : Finset ι) : (wt x)^2 * Fintype.card (Finset ι) = 2 * wt x := by
    unfold wt; have hp : (Fintype.card (Finset ι) : ℝ) ≠ 0 := by positivity
    field_simp; nlinarith [ch_sq univ x]
  unfold dia bil E
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have he (y : Finset ι) : (∑ a, wt x * (wt y * (k x y * (ch a x * ch a y)))) =
      (wt x * wt y * k x y) * (if x = y then (Fintype.card (Finset ι) : ℝ) else 0) := by
    rw [← sum_ch_mul, mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [ch_comm x, ch_comm y];ring
  simp_rw [he]
  rw [sum_eq_single x]
  · rw [if_pos rfl]
    linear_combination (k x x) * h x
  · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
  · simp

lemma dia_zero (hn : 4 ∣ N ι) (h : 0 < N ι) (k : KFn ι) (hk : van k) :
    ∑ a : Finset ι, lam (N ι) a.card * dia k a = 0 := by
  have hv (x y : Finset ι) : k x y * ker x y = 0 := by
    rcases mul_eq_zero.mp (edge_ker hn h x y) with hx|hy
    · rw [hk _ _ hx,zero_mul]
    · rw [hy,mul_zero]
  have hh : mix k ker = 0 := by unfold mix;simp_rw [hv,E_zero]
  rw [← hh]
  unfold mix ker dia bil
  simp_rw [mul_sum,E_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_E];apply E_congr;intro x;rw [← mul_E];apply E_congr;intro;ring

lemma quad_bound (hn : 4 ∣ N ι) (h : 16 ≤ N ι) (k : KFn ι) (hk : van k)
    (hd : ∀ a : Finset ι, a.card ≠ 2 → aᶜ.card ≠ 2 → 0 ≤ dia k a) :
    (E fun x => E fun y => k x y) ≤ (lo (N ι) - err (N ι)) * mix k (gram (ph (ι:=ι))) +
      err (N ι) * E fun x => k x x := by
  have he := lam_energy h (dia k) (dia_compl k) hd (dia_zero hn (by omega) k hk)
  rw [dia_trace,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at he
  rw [mix_gram]
  unfold dia at he; simp only [bil, ch_empty, mul_one] at he
  exact he

