import FMarg
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ α : Type} [Fintype κ] [Fintype α]

def doubled (a : α → Pv ι) := both (K a) (gram (ph (ι:=ι)))
def doubledVec (a : α → Pv ι) (r : α × Pair ι) (x : Finset ι) := form (a r.1) x * ph r.2 x
lemma doubled_gram (a : α → Pv ι) : doubled a = gram (doubledVec a) := by
  funext x y;unfold doubled both K gram doubledVec;rw [sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intros;ring
lemma doubled_sym (a : α → Pv ι) (x y : Finset ι) : doubled a x y = doubled a y x := by
  rw [doubled_gram];unfold gram;apply sum_congr rfl;intros;ring
lemma doubled_avg (hn : 16 ≤ N ι) (a : α → Pv ι) (x : Finset ι) :
    (E fun y => doubled a x y) = K a x x := by
  rw [doubled_gram];unfold gram K;rw [E_sum,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _
  have he (p : Pair ι) : E (doubledVec a (i,p)) = a i p := congrFun (b2_form hn (a i)) p
  simp_rw [mul_E,he]
  change ∑ p, form (a i) x * ph p x * a i p = form (a i) x * form (a i) x
  conv_rhs => rhs;unfold form
  rw [mul_sum];apply sum_congr rfl;intros;ring

lemma doubled_form (a : α → Pv ι) (f : Fn ι) :
    bil (doubled a) f f = ∑ j, norm2 (joint f (a j)) := by
  rw [doubled_gram,bil_gram,Fintype.sum_prod_type];unfold norm2
  apply sum_congr rfl;intro j _;apply sum_congr rfl;intro p _
  rw [sq]
  have he : (E fun x => doubledVec a (j,p) x * f x) = joint f (a j) p := by
    unfold joint b2 cf doubledVec ph;apply E_congr;intro;dsimp only;ring
  rw [he]

namespace Slack
variable (s : Slack ι κ)

lemma global_ex (a : α → Pv ι) :
    mix s.X (K a) = ∑ i, ∑ j, dot (a j) (b2 (s.f i)) ^ 2 := by
  unfold K;rw [mix_gram,sum_comm (f:=fun i j => dot (a j) (b2 (s.f i)) ^ 2)]
  apply sum_congr rfl;intro j _
  rw [s.nonconst (form (a j)) (form_E s.size _)]
  simp_rw [dot_cf]

lemma global_test (a : α → Pv ι) :
    mix (both s.X (K a)) (gram (ph (ι:=ι))) =
      2*s.diag_cost a - s.mu*mass a + mix (doubled a) (gram s.f) := by
  have ht : mix (both s.X (K a)) (gram (ph (ι:=ι))) = mix s.X (doubled a) := by
    unfold mix doubled both;simp_rw [mul_assoc]
  rw [ht,mix_comm (doubled a)]
  have he (x y : Finset ι) : s.X x y * doubled a x y =
      s.p x*doubled a x y + s.p y*doubled a x y - s.mu*doubled a x y +
      gram s.f x y*doubled a x y := by
    rw [s.rep];unfold mu;ring
  have hx : (E fun x => E fun y => s.p y * doubled a x y) = s.diag_cost a := by
    rw [E_swap];unfold diag_cost;apply E_congr;intro y
    rw [mul_E];simp_rw [doubled_sym a _ y,doubled_avg s.size]
  unfold mix
  simp only [he,E_add,E_sub]
  rw [hx]
  simp_rw [mul_E,doubled_avg s.size,Kdiag s.size]
  unfold diag_cost;ring

lemma global_est {a : α → Pv ι} (ha : frame a) :
    mix (both s.X (K a)) (gram (ph (ι:=ι))) ≤
      2*s.diag_cost a + 3*s.exposure a + 192 := by
  rw [s.global_test,mix_gram]
  simp_rw [doubled_form]
  have ht := sum_le_sum (s:=univ) fun i _ => joint_sum ha (s.f i) (s.ctr i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,s.ftot] at ht
  unfold exposure; linarith only [ht,mul_nonneg s.mun (mass_nn a),s.mun]

lemma short (h : s.Small) {a : α → Pv ι} (ha : frame a)
    (hk : mass a ≤ dn ι^2/10^10) :
    dn ι * mix s.X (K a) ≤ 6*s.exposure a + dn ι*s.m2/10^6 := by
  have hm := s.mpos h
  have hn := s.dn0
  have ht := s.testbound a
  have hw := err_bd s.size
  have hu : mix s.X (K a) ≤ 2/dn ι * (2*(dn ι*s.m2/10^7)+3*s.exposure a + 192) +
      120/dn ι^3 * mass a := by
    refine ht.trans (add_le_add_right ?_ _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.1) (mul_le_mul_of_nonneg_right hw.2.1 ?_)
    · linarith only [s.global_est ha,s.diag_est h ha hk]
    · have := s.exp_nn a;positivity
  have hke : 120/dn ι^3 * mass a ≤ 120/dn ι := by
    refine le_trans (mul_le_mul_of_nonneg_left (show mass a ≤ dn ι^2 by nlinarith) (by positivity)) ?_
    apply le_of_eq;field_simp;ring
  have hr := mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left hke _)) hn.le
  rw [mul_add,← mul_assoc (dn ι) (2 / dn ι),mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne'] at hr
  linarith only [hr,s.mn1 h]

