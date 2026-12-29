import SOBTail
import SOBRec
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM.SO
open MC MC.Curve
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p q : ι → ℝ} {θ t B : ℝ}
set_option maxHeartbeats 700000

lemma net_energy (h : Setup x θ t) (hq : Law q) (G : (ι → ℝ) → ℝ)
    (hend : ∀ μ ν : ι → ℝ, Law μ → Law ν → ∀ z : E n,
      2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 ≤ B + G μ + G ν)
    (k : ℕ) :
    (n:ℝ) * (4*(1-t)^2 * S (v x q θ) (Δ n θ) k) ≤ B + 2*pay x q θ k G := by
  let c := fun j => 2*(1-t)*θ*v x q θ j
  have hs := net_pair h hq hq G hend k c 0
  have hf : fee x q θ t k c =
      2*(1-t)^2*θ^2 * (∑ j ∈ Finset.range k, (v x q θ j)^2) := by
    rw [fee,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold bonus c v
    ring
  simp only [net,bound,neg_zero,inner_zero_right,mul_zero,add_zero,norm_zero,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,sub_zero,hf] at hs
  rw [S,Δ,mul_left_comm (n:ℝ) (4*(1-t)^2),←mul_assoc (n:ℝ),mul_div_cancel₀ _ h.npos.ne']
  linarith

theorem budget : Budget := by
  intro ι _ n k x p q θ t K B C h ht hb hp hq h32 hvar hK hC hend
  let G := fun μ => ((n:ℝ)*C)*bad p μ K
  have hterm : ∀ μ ν : ι → ℝ, Law μ → Law ν → ∀ z : E n,
      2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 ≤ (n:ℝ)*B + G μ + G ν := by
    intro μ ν hμ hν z
    apply le_trans (hend μ ν hμ hν z)
    exact le_of_eq (by unfold G; ring)
  have hr := reject h ht hb hp hq h32 hvar hK
  have hpay : pay x q θ k G ≤ ((n:ℝ)*C)*(2*t) := by
    unfold pay G
    rw [av_scale]
    exact mul_le_mul_of_nonneg_left hr (mul_nonneg h.npos.le hC)
  apply le_of_mul_le_mul_left _ h.npos
  apply le_trans (net_energy h hq.law G hterm k)
  linarith

#print axioms budget
end MM.SO
