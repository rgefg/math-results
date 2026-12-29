import SOReject
noncomputable section
open Real
namespace MM.SO
open MC
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p q : ι → ℝ} {θ t K T : ℝ}
set_option maxHeartbeats 700000

lemma bad_le_one (p : ι → ℝ) (hq : Law q) (K : ℝ) : bad p q K ≤ 1 := by
  apply le_trans _ hq.total.le
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact hq.nonneg i

lemma posterior_compare (h : Setup x θ t) (hp : Law p) (hq : Slice x p q θ T T k)
    (hK : exp (info x q θ k + 5*T) ≤ K) (z : Hist n k)
    (hm : mass x p θ z ≤ exp T * mass x q θ z)
    (i : ι) (hl : ll x p θ i z - ci x p θ k i ≤ T) :
    post x q θ z i ≤ K*p i := by
  apply le_of_mul_le_mul_left _ (mass_pos h hq.law z)
  rw [joint h hq.law]
  have hb := hp.nonneg i
  have hd := mass_pos h hq.law z
  calc
    _ ≤ _ := qmul_compare h hp hq T i z hl
    _ ≤ exp (info x q θ k + 2*T + T + T) * (p i * (exp T * mass x q θ z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hb) (exp_pos _).le
    _ = mass x q θ z * (exp (info x q θ k + 5*T) * p i) := by
      rw [show info x q θ k + 5*T = info x q θ k + 2*T + T + T + T by ring,
        exp_add (info x q θ k + 2*T + T + T) T]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hb) hd.le

lemma bad_per_history (h : Setup x θ t) (hp : Law p) (hq : Slice x p q θ T T k)
    (hT : 0 < T) (hK : exp (info x q θ k + 5*T) ≤ K) (z : Hist n k) :
    mass x q θ z * bad p (post x q θ z) K ≤
      (∑ i, q i * lik θ (x i) z * ((ll x p θ i z - ci x p θ k i)^2/T^2)) +
      exp (-T) * mass x p θ z := by
  have hn (i : ι) : 0 ≤ q i * lik θ (x i) z :=
    mul_nonneg (hq.law.nonneg i) (lik_pos h i z).le
  have hm := mass_pos h hp z
  have hd := mass_pos h hq.law z
  by_cases hc : mass x p θ z ≤ exp T * mass x q θ z
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le hm.le)
    rw [bad,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    next hi =>
      have hl : T < ll x p θ i z - ci x p θ k i :=
        lt_of_not_ge fun hl => not_le_of_gt hi (posterior_compare h hp hq hK z hc i hl)
      rw [joint h hq.law]
      apply le_mul_of_one_le_right (hn i)
      rw [le_div_iff₀ (sq_pos_of_pos hT),one_mul]
      exact pow_le_pow_left₀ hT.le hl.le 2
    next =>
      rw [mul_zero]
      exact mul_nonneg (hn i) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · apply le_add_of_nonneg_of_le
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hn i) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    apply le_trans (mul_le_of_le_one_right hd.le (bad_le_one p (post_law h hq.law z) K))
    rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact (lt_of_not_ge hc).le

lemma reject : Reject := by
  intro ι _ n k x p q θ t K h ht hb hp hq h32 hvar hK
  have hn := h.npos
  have hT := mul_pos hn ht
  have hK' : exp (info x q θ k + 5*(n*t)) ≤ K := by rwa [←mul_assoc]
  have hs := Finset.sum_le_sum (s:=Finset.univ)
    (fun (z : Hist n k) _ => bad_per_history h hp hq hT hK' z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_mass h hp,mul_one,Finset.sum_comm
    (f:=fun z i => q i * lik θ (x i) z * ((ll x p θ i z - ci x p θ k i)^2/(n*t)^2))] at hs
  apply le_trans hs
  have hv := sum_tail h hb hp hq.law (n*t) k
  have hl : (k:ℝ) * (4*θ^2) / (n*t)^2 ≤ t := by
    rwa [div_le_iff₀ (sq_pos_of_pos hT),mul_comm t]
  have he : exp (-(n*t)) ≤ t := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh : (n:ℝ)*t^3 ≤ t * (n*t+1) := by
      have hl' := mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith)
        (mul_nonneg hn.le (sq_nonneg t))
      nlinarith
    have he' := mul_le_mul_of_nonneg_left (add_one_le_exp (n*t)) ht.le
    linarith
  linarith
#print axioms reject
end MM.SO
