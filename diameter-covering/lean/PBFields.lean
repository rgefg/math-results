import PBAnalytic
import Analytic

noncomputable section
open Complex Metric
open scoped RealInnerProductSpace

namespace MM.MC
namespace Poisson

variable {ι : Type} [Fintype ι] {n m : ℕ}

def avgF (m : ℕ) (p : ℝ → ℕ → ℂ) (x : ι → E n) (q : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (q i : ℂ) * (q j : ℂ) * PB.psi (2*m) (p ⟪x i,x j⟫) z

def coeff (p : ℝ → ℕ → ℂ) (x : ι → E n) (q : ι → ℝ) (k : ℕ) : ℂ :=
  ∑ i, ∑ j, (q i : ℂ) * (q j : ℂ) * p ⟪x i,x j⟫ k

def Valid (m : ℕ) (p : ℝ → ℕ → ℂ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun k : ℕ => p t k * z^k) ((PB.quad t z ^ m)⁻¹)

variable {p : ℝ → ℕ → ℂ} {x : ι → E n} {q : ι → ℝ}

omit [Fintype ι] in
lemma abs_ip (hx : ∀ i, ‖x i‖=1) (i j : ι) : |⟪x i,x j⟫| ≤ 1 := by
  simpa only [hx,one_mul] using abs_real_inner_le_norm (x i) (x j)

lemma at_zero (hq : Law q) (hp : ∀ t, p t 0 = 1) : avgF m p x q 0 = 1 := by
  have h₁ (t : ℝ) : PB.psi (2*m) (p t) 0 = 1 := by
    unfold PB.psi
    rw [tsum_eq_single 0]
    · simp [PB.heat,hp]
    · intro k hk
      rw [zero_pow hk,mul_zero,zero_mul]
  have h₂ : (∑ i, (q i : ℂ)) = 1 := by rw [← ofReal_sum,hq.total,ofReal_one]
  simp only [avgF,h₁,mul_one,←Finset.mul_sum,h₂]

lemma analytic (hm : 0 < m) (hp : Valid m p) (hx : ∀ i, ‖x i‖=1) :
    DifferentiableOn ℂ (avgF m p x q) (ball 0 1) := by
  apply DifferentiableOn.sum
  intro i _
  apply DifferentiableOn.sum
  intro j _
  exact (PB.psi_differentiableOn hm (hp _ (abs_ip hx i j))).const_mul _

lemma sum_series (hm : 0 < m) (hp : Valid m p) (hx : ∀ i, ‖x i‖=1)
    (q : ι → ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => coeff p x q k * z^k * (PB.heat (2*m) k:ℂ)) (avgF m p x q z) := by
  have h₁ (i j : ι) := (PB.psi_hasSum hm (hp _ (abs_ip hx i j)) z hz).mul_left
    ((q i : ℂ) * (q j : ℂ))
  have h₂ (i : ι) := hasSum_sum (s := Finset.univ) (fun j _ => h₁ i j)
  refine (hasSum_sum (s := Finset.univ) (fun i _ => h₂ i)).congr_fun ?_
  intro k
  simp only [coeff, Finset.sum_mul, mul_assoc]

lemma one_coeff {a : ℂ} {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) (k : ℕ)
    (ha : ∃ t : ℝ, 0 ≤ t ∧ a = (t:ℂ)) (m : ℕ) :
    ‖a*z^k*(PB.heat (2*m) k:ℂ)‖ ≤ (a*(r:ℂ)^k*(PB.heat (2*m) k:ℂ)).re := by
  obtain ⟨t,ht,rfl⟩ := ha
  have hh := PB.heat_pos (2*m) k
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg ht,Complex.norm_of_nonneg hh.le,
    ← ofReal_pow,← ofReal_mul,← ofReal_mul,ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) ht) hh.le

lemma disk_control (hm : 0 < m) (hp : Valid m p) (hx : ∀ i, ‖x i‖=1)
    (q : ι → ℝ) (ha : ∀ k, ∃ a : ℝ, 0 ≤ a ∧ coeff p x q k = (a:ℂ))
    {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    ‖avgF m p x q z‖ ≤ ‖avgF m p x q (1/3)‖ := by
  have h₁ := sum_series hm hp hx q z (hz.trans_lt (by norm_num))
  have h₂ := sum_series hm hp hx q ((1/3:ℝ):ℂ)
    (by rw [Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]; norm_num)
  have h₃ := h₁.norm_le_of_bounded (hasSum_re h₂) (fun k => one_coeff hz k (ha k) m)
  push_cast at h₃
  exact h₃.trans (re_le_norm _)

end Poisson
end MM.MC
