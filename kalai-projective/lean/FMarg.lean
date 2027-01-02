import FScale
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ α : Type} [Fintype κ] [Fintype α]
namespace Slack
variable (s : Slack ι κ)
def bias (x : Finset ι) := s.p x - s.mu
lemma bias_ctr : E s.bias = 0 := by
  unfold bias;rw [E_sub,E_const s.npos];exact sub_self _
lemma bias_v : (E fun x => (s.bias x)^2) ≤ s.p2 := by
  have he (x : Finset ι) : (s.bias x)^2 = s.p x^2 - 2*s.mu*s.p x + s.mu^2 := by
    unfold bias;ring
  simp_rw [he,E_add,E_sub,mul_E,E_const s.npos];unfold mu p2;nlinarith [sq_nonneg (E s.p)]

def diag_cost (a : α → Pv ι) := E fun x => s.p x * K a x x
def exposure (a : α → Pv ι) := ∑ i, loadB a (b2 (s.f i))
lemma exp_nn (a : α → Pv ι) : 0 ≤ s.exposure a :=
  sum_nonneg fun _ _ => loadB_nn _ _
lemma exp_small {a : α → Pv ι} {c : ℝ} (hw : wbdd (rows a) c) :
    s.exposure a ≤ 2*c*s.m2 := by
  unfold exposure
  refine le_trans (sum_le_sum fun i _ => load_control hw (b2 (s.f i))) ?_
  rw [← mul_sum,s.m2_eq]; exact le_rfl

lemma diag_CS {a : α → Pv ι} (ha : frame a) :
    (s.diag_cost a - s.mu * mass a)^2 ≤ mass a * (60 * dn ι * s.p2) := by
  have he : s.diag_cost a - s.mu * mass a = ∑ j, dot (a j) (joint s.bias (a j)) := by
    rw [← Kdiag s.size];unfold diag_cost
    rw [← mul_E,← E_sub]
    have hx (x : Finset ι) : s.p x * K a x x - s.mu * K a x x =
        ∑ j, (s.bias x * form (a j) x) * form (a j) x := by
      unfold K gram bias;rw [← sub_mul,mul_sum]
      apply sum_congr rfl;intro;intro;ring
    simp_rw [hx,E_sum];apply sum_congr rfl;intro j _
    exact dot_cf (fun x => s.bias x * form (a j) x) _
  rw [he]
  refine (mat_cs a (fun j => joint s.bias (a j))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mass_nn a)
  exact (load_all ha s.bias s.bias_ctr s.size).trans
    (mul_le_mul_of_nonneg_left s.bias_v (mul_nonneg (by norm_num) s.dn0.le))

lemma diag_est (h : s.Small) {a : α → Pv ι} (ha : frame a)
    (hk : mass a ≤ dn ι^2/10^10) :
    s.diag_cost a ≤ dn ι*s.m2/10^7 := by
  have hm := s.mpos h
  have hn := s.dn0
  have ht : (s.diag_cost a - s.mu*mass a)^2 ≤ 6000*dn ι*s.m2 := by
    refine (s.diag_CS ha).trans ?_
    have hw := mul_le_mul_of_nonneg_right (show mass a ≤ dn ι^2 by nlinarith)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤60) hn.le) s.p2_nn)
    linarith only [hw,mul_le_mul_of_nonneg_left (s.m_p2 h) hn.le]
  have hb : s.diag_cost a - s.mu*mass a ≤ dn ι*s.m2/10^8 := by
    have hp := mul_le_mul_of_nonneg_right (s.mn1 h) (mul_pos hn hm).le
    nlinarith only [hp,ht,mul_pos hn hm,sq_nonneg (s.diag_cost a-s.mu*mass a-dn ι*s.m2/10^8)]
  linarith only [hb, mul_le_mul_of_nonneg_left hk s.mun,
    mul_le_mul_of_nonneg_left (s.m_mu h) hn.le,mul_pos hn hm]

lemma testbound (a : α → Pv ι) :
    mix s.X (K a) ≤ (lo (N ι)-err (N ι)) * mix (both s.X (K a)) (gram (ph (ι:=ι))) +
                  err (N ι) * mass a := by
  have hv : van (both s.X (K a)) := by intro x y he;unfold both;rw [s.zero x y he,zero_mul]
  have hd (b : Finset ι) (hb : b.card≠2) (hb' : bᶜ.card≠2) :
      0 ≤ dia (both s.X (K a)) b := by
    let u : α → Fn ι := fun j x => form (a j) x * ch b x
    have ht : dia (both s.X (K a)) b = mix s.X (gram u) := by
      unfold dia bil both K mix gram u
      apply E_congr;intro x; apply E_congr;intro y
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl;intros;ring
    rw [ht,mix_gram];apply sum_nonneg;intro j _
    apply s.psd
    unfold u form ph
    simp_rw [sum_mul,E_sum,mul_assoc,mul_E,E_orth]
    apply sum_eq_zero;intro p _
    rw [if_neg (by intro e;exact hb (e ▸ p.property)),if_neg (by intro e;exact hb' (e ▸ p.property))]
    ring
  have he := quad_bound s.dvd s.size _ hv hd
  have hx : (E fun x => both s.X (K a) x x) = mass a := by
    simp_rw [both,s.diag,one_mul,Kdiag s.size]
  rw [hx] at he;exact he

