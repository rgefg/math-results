import DPBFields

noncomputable section
open Complex Metric MM.MC MM.MC.Poisson
open scoped RealInnerProductSpace

namespace MM.DP.Mixed
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ}
variable {p : ℝ → ℕ → ℂ} {x : ι → E n} {q : ι → ℝ} {y : κ → E n} {s : κ → ℝ}

lemma polarization {B C : ℂ}
    (h₁ : ∃ a : ℝ, 0 ≤ a ∧ C + 2*B = (a:ℂ))
    (h₂ : ∃ b : ℝ, 0 ≤ b ∧ C - 2*B = (b:ℂ)) :
    ∃ c : ℝ, ‖B‖ ≤ c ∧ (2:ℂ)⁻¹*C = (c:ℂ) := by
  obtain ⟨a,ha,ea⟩ := h₁
  obtain ⟨b,hb,eb⟩ := h₂
  refine ⟨(a+b)/4,?_,?_⟩
  · have h := norm_sub_le (a:ℂ) (b:ℂ)
    rw [Complex.norm_of_nonneg ha,Complex.norm_of_nonneg hb,← ea,← eb,
      show C+2*B-(C-2*B) = (4:ℂ)*B by ring,norm_mul] at h
    norm_num at h
    linarith
  · push_cast
    rw [← ea,← eb]
    ring

def Positive (n : ℕ) (p : ℝ → ℕ → ℂ) := ∀ {α : Type} [Fintype α]
    (f : α → E n) (w : α → ℝ), (∀ i, ‖f i‖=1) →
    ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧ coeff p f w k = (a:ℂ)

lemma mixed_coeff (ha : Positive n p) (hx : ∀ i, ‖x i‖=1) (hy : ∀ j, ‖y j‖=1)
    (q : ι → ℝ) (s : κ → ℝ) (k : ℕ) :
    ∃ c : ℝ, ‖B p x q y s k‖ ≤ c ∧
    (2:ℂ)⁻¹*(coeff p x q k + coeff p y s k) = (c:ℂ) := by
  have hu : ∀ i, ‖Sum.elim x y i‖=1 := by rintro (i|j); exact hx i; exact hy j
  have h₁ := ha _ (Sum.elim q s) hu k
  have h₂ := ha _ (Sum.elim q (-s)) hu k
  simp_rw [plus] at h₁
  simp_rw [minus] at h₂
  exact polarization h₁ h₂

lemma majorant {B C z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (k m : ℕ)
    (ha : ∃ c : ℝ, ‖B‖ ≤ c ∧ C = (c:ℂ)) :
    ‖B*z^k*(PB.heat (2*m) k:ℂ)‖ ≤ (C*(r:ℂ)^k*(PB.heat (2*m) k:ℂ)).re := by
  obtain ⟨c,hc,rfl⟩ := ha
  have hh := PB.heat_pos (2*m) k
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hh.le,
    ← ofReal_pow,← ofReal_mul,← ofReal_mul,ofReal_re]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz k)
    (by positivity) ((norm_nonneg _).trans hc)) hh.le

lemma disk (hm : 0 < m) (hp : Valid m p) (ha : Positive n p)
    (hx : ∀ i, ‖x i‖=1) (hy : ∀ j, ‖y j‖=1) (q : ι → ℝ) (s : κ → ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1/3) {D : ℝ}
    (h₁ : ‖avgF m p x q (1/3)‖ ≤ D) (h₂ : ‖avgF m p y s (1/3)‖ ≤ D) :
    ‖F m p x q y s z‖ ≤ D := by
  have hr : ‖((1/3:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num
  have hu := series hm hp hx hy q s z (hz.trans_lt (by norm_num))
  have hv := ((sum_series hm hp hx q _ hr).add (sum_series hm hp hy s _ hr)).mul_left ((2:ℂ)⁻¹)
  have hw := hu.norm_le_of_bounded (hasSum_re hv) (by
    intro k
    simpa only [add_mul,mul_assoc,mul_add] using
      majorant hz k m (mixed_coeff ha hx hy q s k))
  push_cast at hw
  refine hw.trans ?_
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by push_cast; rfl, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re]
  linarith [(re_le_norm _).trans h₁, (re_le_norm _).trans h₂]

end MM.DP.Mixed
