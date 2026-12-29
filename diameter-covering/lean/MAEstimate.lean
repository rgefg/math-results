import MAKL
import MABudget
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM
variable {ι : Type} [Fintype ι] {n : ℕ} {x : ι → E n} {p : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (hp : Law p)
include h hp

theorem reflected_sum (k : ℕ) :
    2 * v x p θ k + 4 * (1-b)^2 * Δ n θ * (∑ j ∈ Finset.range k, (v x p θ j)^2) ≤ 1 := by
  let c := fun j => 2*(1-b)*θ*v x p θ j
  have hs := bound_pair h hp hp k c 0
  have hf : fee x p θ b k c =
      2*(1-b)^2*θ^2 * (∑ j ∈ Finset.range k, (v x p θ j)^2) := by
    rw [fee,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold bonus c v
    ring
  simp only [bound,neg_zero,inner_zero_right,mul_zero,add_zero,norm_zero,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,sub_zero,hf] at hs
  have hn := h.npos
  apply le_of_mul_le_mul_left _ hn
  rw [mul_one,mul_add,Δ,mul_left_comm (n:ℝ) 2,v,mul_div_cancel₀ _ hn.ne',
    ← mul_assoc (n:ℝ),mul_left_comm (n:ℝ) (4*(1-b)^2),mul_div_cancel₀ _ hn.ne']
  linarith

#print axioms v_nonneg
#print axioms info_zero
#print axioms v_drop
#print axioms info_step
#print axioms reflected_sum
end MM
