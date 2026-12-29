import MCSlice
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] {n k : ℕ} {x : ι → E n} {p q : ι → ℝ} {θ b W u H T s : ℝ}

lemma joint (h : Setup x θ b) (hp : Law p) (z : Hist n k) (i : ι) :
    mass x p θ z * post x p θ z i = p i * lik θ (x i) z := by
  rw [post,mul_div_cancel₀ _ (mass_pos h hp z).ne']

lemma sum_joint (h : Setup x θ b) (hp : Law p) (k : ℕ) :
    ∑ i, ∑ z : Hist n k, p i * lik θ (x i) z = 1 := by
  simp only [←Finset.mul_sum,sum_lik h.npos,mul_one,hp.total]

lemma sum_var (h : Setup x θ b) (hp : Law p) (k : ℕ) :
    ∑ i, ∑ z : Hist n k, p i * lik θ (x i) z * ‖x i - avg x (post x p θ z)‖^2 =
      V x p θ k := by
  rw [Finset.sum_comm,V]
  simp only [var,Finset.mul_sum,←mul_assoc,joint h hp]

lemma sum_tail (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (hq : Law q)
    (T : ℝ) (k : ℕ) :
    ∑ i, ∑ z : Hist n k, q i * lik θ (x i) z * ((ll x p θ i z - ci x p θ k i)^2/T^2)
      ≤ (k:ℝ) * (4*θ^2) / T^2 := by
  simp only [←mul_div_assoc,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (ex_const hq ((k:ℝ) * (4*θ^2))).le
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_assoc,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hq.nonneg _)
  have hz := ex_sq (lik_law h i k) (ll x p θ i) (ci x p θ k i)
  rw [show ex (fun z : Hist n k => lik θ (x i) z) (ll x p θ i) = ci x p θ k i from rfl,
    sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hz
  exact hz.le.trans (ll_var h hb hp i k)

lemma indep (h : Setup x θ b) (hp : Law p) (hl : Light x p s H)
    (a : Hist n k → E n) {D : ℝ} (hd : 0 ≤ D) :
    ∑ i, ∑ z : Hist n k, D * ((if ‖x i-a z‖^2 ≤ n*s then p i else 0)*mass x p θ z)
      ≤ D*H := by
  simp only [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [Finset.sum_comm]
  apply le_trans _ (ex_const (mass_law h hp k) H).le
  apply Finset.sum_le_sum
  intro z _
  rw [←Finset.sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hl (a z)) (mass_pos h hp z).le

lemma main_point (h : Setup x θ b) (hp : Law p) (hq : Slice x p q θ W u k)
    (ht : 0 < T) (hs : 0 < s) (i : ι) (z : Hist n k) (a : E n) :
    q i * lik θ (x i) z - q i * lik θ (x i) z * ‖x i - a‖^2 / (n*s)
    ≤ q i * lik θ (x i) z * ((ll x p θ i z - ci x p θ k i)^2/T^2) +
      exp (info x q θ k + 2*u + W + T) * ((if ‖x i-a‖^2 ≤ n*s then p i else 0)*mass x p θ z) := by
  have hj := mul_nonneg (hq.law.nonneg i) (lik_pos h i z).le
  have hn := mul_pos h.npos hs
  have hn' := div_nonneg (mul_nonneg hj (sq_nonneg ‖x i-a‖)) hn.le
  have ht' := mul_nonneg hj (div_nonneg (sq_nonneg (ll x p θ i z-ci x p θ k i)) (sq_nonneg T))
  split_ifs with hh
  · by_cases hl : ll x p θ i z - ci x p θ k i ≤ T
    · linarith only [ht',hn',qmul_compare h hp hq T i z hl]
    · have he : 1 ≤ (ll x p θ i z - ci x p θ k i)^2/T^2 := by
        rw [one_le_div (by positivity : 0<T^2)]
        exact pow_le_pow_left₀ ht.le (le_of_not_ge hl) 2
      have hz := mul_nonneg (exp_pos (info x q θ k + 2*u + W + T)).le
        (mul_nonneg (hp.nonneg i) (mass_pos h hp z).le)
      linarith only [mul_le_mul_of_nonneg_left he hj,hn',hz]
  · have he : q i * lik θ (x i) z ≤ q i * lik θ (x i) z * ‖x i - a‖^2 / (n*s) :=
      (le_div_iff₀ hn).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hh) hj)
    rw [zero_mul,mul_zero,add_zero]
    linarith only [he,ht']

theorem transfer (h : Setup x θ b) (hb : b ≤ 1/2) (hp : Law p) (hq : Slice x p q θ W u k)
    (ht : 0 < T) (hs : 0 < s) (hl : Light x p s H) :
    1 - v x q θ k / s ≤ (k:ℝ) * (4*θ^2)/T^2 + exp (info x q θ k + 2*u + W + T)*H := by
  have hz := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun z _ =>
      main_point h hp hq ht hs i z (avg x (post x q θ z))))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,
    sum_joint h hq.law,sum_var h hq.law] at hz
  rw [v,show V x q θ k / n / s = V x q θ k / ((n:ℝ)*s) by ring] 
  exact hz.trans (add_le_add (sum_tail h hb hp hq.law T k)
    (indep h hp hl (fun z : Hist n k => avg x (post x q θ z)) (exp_pos _).le))
#print axioms transfer
end MM.MC
