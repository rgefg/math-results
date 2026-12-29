import SOBase
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM.SO
open MC MC.Curve
variable {ι : Type} [Fintype ι] {n k : ℕ} {x y : ι → E n} {p q : ι → ℝ} {θ b : ℝ}
variable (h : Setup x θ b) (g : Setup y θ b) (hp : Law p) (hq : Law q)
variable (hd : ∀ i j, ‖x i-y j‖^2 ≤ (n:ℝ)/4)
set_option maxHeartbeats 1200000

include hp hq hd in
theorem cross_diam :
    var x p + var y q + ‖avg x p - avg y q‖^2 ≤ (n:ℝ)/4 := by
  have hh : ∀ j, var x p + ‖avg x p-y j‖^2 ≤ (n:ℝ)/4 := by
    intro j
    rw [← av_dist x hp]
    exact (av_mono hp (g := fun _ => (n:ℝ)/4) (fun i => hd i j)).trans_eq (av_const hp _)
  have ht := av_mono hq (f := fun j => var x p + ‖avg x p - y j‖^2)
    (g := fun _ => (n:ℝ)/4) hh
  simp_rw [norm_sub_rev (avg x p)] at ht
  rw [av_add,av_const hq,av_const hq,av_dist y hq,norm_sub_rev] at ht
  linarith

include h g hp hq
theorem cross_couple
    (f u : Obs n → Obs n → ℝ) {t : ℝ}
    (hm : ∀ w i j, f w (w.1,i) + u (flip w) (w.1,j) ≤ t) :
    learn x p θ b f + learn y q θ b u ≤ t := by
  rw [learn,learn,← av_flip (fun w => av (emit θ b (avg y q) w) (fun s => u w (w.1,s))),
    ← av_add]
  apply le_trans _ (av_const (fair_law h.npos) t).le
  apply av_mono (fair_law h.npos)
  intro w
  exact av_dual (emit_law h.blt (avg_small h hp) w)
    (emit_law g.blt (avg_small g hq) (flip w)) (hm w)

include hd
theorem cross_bound (k : ℕ) (c : ℕ → ℝ) (z : E n) :
    bound x p θ b k c z + bound y q θ b k c (-z) ≤ (n:ℝ)/4 := by
  induction k generalizing p q z c with
  | zero =>
    have hs := cross_diam hp hq hd
    have hh := sq_nonneg ‖avg x p - avg y q - z‖
    rw [norm_sub_sq_real,inner_sub_left] at hh
    simp only [bound,fee,Finset.range_zero,Finset.sum_empty,add_zero,norm_neg,
      inner_neg_right,V_zero hp,V_zero hq]
    linarith
  | succ k ih =>
    rw [bound_rec h hp,bound_rec g hq]
    apply cross_couple h g hp hq
    intro u i j
    rw [dir_flip,smul_neg,← neg_add]
    exact ih (upd_law h hp _) (upd_law g hq _) _ _

def M (v w : ℕ → ℝ) (d : ℝ) (k : ℕ) :=
  d * ∑ i ∈ Finset.range k, v i * w i

def Joint (v w : ℕ → ℝ) (d b : ℝ) : Prop :=
  ∀ k, v k + w k + (1-b)^2 * (S v d k + S w d k + 2*M v w d k) ≤ 1/4

theorem joint_reflection : Joint (v x p θ) (v y q θ) (Δ n θ) b := by
  intro k
  let c := fun j => (1-b)*θ*(v x p θ j+v y q θ j)
  have hs := cross_bound h g hp hq hd k c 0
  simp only [bound,neg_zero,inner_zero_right,mul_zero,add_zero,norm_zero,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,sub_zero] at hs
  have hf : fee x p θ b k c + fee y q θ b k c =
      (1-b)^2*θ^2 * ((∑ j ∈ Finset.range k, (v x p θ j)^2) +
        (∑ j ∈ Finset.range k, (v y q θ j)^2) + 2*∑ j ∈ Finset.range k, v x p θ j*v y q θ j) := by
    rw [fee,fee,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold bonus c v
    ring
  have hn := h.npos
  apply le_of_mul_le_mul_left _ hn
  unfold S M Δ
  rw [show (n:ℝ)*(v x p θ k + v y q θ k + (1-b)^2 *
      (θ^2/n*(∑ i ∈ Finset.range k, v x p θ i^2)+θ^2/n*(∑ i ∈ Finset.range k, v y q θ i^2)+
       2*(θ^2/n*∑ i ∈ Finset.range k, v x p θ i*v y q θ i))) =
      V x p θ k + V y q θ k + (fee x p θ b k c + fee y q θ b k c) by
        rw [hf]
        unfold v
        field_simp
        <;> ring]
  linarith

#print axioms joint_reflection
end MM.SO
