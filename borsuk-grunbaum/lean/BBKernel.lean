import BBPositive
import BBCert

noncomputable section
open MeasureTheory Real
namespace BU.AuxP

abbrev Tests := Unit ⊕ (Fin 5 × Fin 5 × Bool)

def nodes : Tests → ℝ
  | .inl _ => 1
  | .inr (i,j,true) => corr i j
  | .inr (i,j,false) => -corr i j

def weights : Tests → ℝ
  | .inl _ => 0.14807
  | .inr (i,j,_) => -(cc i * cc j)/2

lemma nodes_bound (i : Tests) : |nodes i| ≤ 1 := by
  rcases i with _|⟨j,k,b⟩
  · norm_num [nodes]
  cases b <;> simp only [nodes,abs_neg] <;> exact corr_le j k

lemma tests_sum (f : ℝ → ℝ) :
    (∑ i, weights i * f (nodes i)) =
      0.14807 * f 1 - ∑ i, ∑ j, cc i * cc j * ((f (corr i j)+f (-corr i j))/2) := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,Fintype.sum_prod_type,Fintype.sum_bool,nodes,weights]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma nodes_test : moment_test nodes weights := by
  intro k
  rw [tests_sum (fun x => x^k),one_pow,mul_one]
  rcases Nat.even_or_odd k with he|ho
  · have heq (x : ℝ) : (x^k+(-x)^k)/2 = x^k := by rw [he.neg_pow];ring
    simp_rw [heq]
    exact sub_nonneg.mpr (valPow_even k he)
  · norm_num [ho.neg_pow]

theorem kernel_estimate {n : ℕ} [IsProbabilityMeasure (ga n)] (h : Law n)
    (hc : CanSplit n) {f : E n → E n} (hf : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x) :
    (∑ i, ∑ j, cc i * cc j * covary f (xx i * xx j + yy i * yy j)) ≤
      0.14807 * pair (ga n) f f := by
  have hh := covary_positive h hc hf nodes_bound nodes_test
  rw [tests_sum,covary_one] at hh
  have ha (x : ℝ) : (covary f x+covary f (-x))/2 = covary f x := by
    rw [covary_neg h hf he];ring
  simp_rw [ha] at hh
  exact sub_nonneg.mp hh
end BU.AuxP
