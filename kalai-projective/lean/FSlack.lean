import FQuad
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ]

structure Slack (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  size : 16 ≤ N ι
  dvd : 4 ∣ N ι
  X : KFn ι
  f : κ → Fn ι
  p : Fn ι
  ctr : ∀ j, E (f j) = 0
  xnn : ∀ x y, 0 ≤ X x y
  diag : ∀ x, X x x = 1
  zero : van X
  rep : ∀ x y, X x y = p x + p y - E p + gram f x y

namespace Slack
variable (s : Slack ι κ)

def mu := E s.p
def m2 := mix s.X (gram (ph (ι:=ι)))
include s in
lemma npos : 0 < N ι := lt_of_lt_of_le (by decide : 0<16) s.size
lemma sym (x y : Finset ι) : s.X x y = s.X y x := by
  rw [s.rep,s.rep y x, add_comm (s.p x)]
  congr 1; unfold gram; apply sum_congr rfl; intros;ring

lemma row (x : Finset ι) : (E fun y => s.X x y) = s.p x := by
  simp_rw [s.rep, gram, E_add,E_sub,E_add, E_sum, mul_E, s.ctr, E_const s.npos]
  simp
lemma pnn (x : Finset ι) : 0 ≤ s.p x := by rw [← s.row]; exact E_nn (s.xnn x)
lemma mun : 0 ≤ s.mu := E_nn s.pnn
lemma mean : (E fun x => E fun y => s.X x y) = s.mu := by simp_rw [s.row];rfl
lemma f2 (x : Finset ι) : ∑ i, (s.f i x)^2 = 1 + s.mu - 2 * s.p x := by
  have he := (s.diag x).symm.trans (s.rep x x)
  unfold mu;unfold gram at he;simp_rw [sq];linarith
lemma ftot : ∑ i, (E fun x => (s.f i x)^2) = 1 - s.mu := by
  rw [← E_sum];simp_rw [s.f2,E_sub,E_const s.npos,mul_E]
  unfold mu;ring
lemma mu1 : s.mu ≤ 1 := by
  have := sum_nonneg (s:=univ) (fun i _ => E_nn (f:=fun x => (s.f i x)^2) fun _ => sq_nonneg _)
  rw [s.ftot] at this;linarith
lemma fbd (x : Finset ι) : ∑ i, (s.f i x)^2 ≤ 2 := by rw [s.f2]; linarith [s.pnn x,s.mu1]

lemma splitX (u v : Fn ι) : bil s.X u v =
    (E fun x => s.p x*u x) * E v + E u * (E fun y => s.p y*v y) - s.mu * E u * E v
      + ∑ i, (E fun x => s.f i x * u x) * E fun y => s.f i y * v y := by
  rw [← bil_gram];unfold bil mu
  have h (x y : Finset ι) : s.X x y * (u x * v y) =
      s.p x*u x*v y + u x*(s.p y*v y) - E s.p*u x*v y + gram s.f x y * (u x*v y) := by
    rw [s.rep];ring
  simp_rw [h,E_add,E_sub,E_add,mul_E,E_mul,mul_E]

lemma nonconst (u : Fn ι) (h : E u = 0) :
    bil s.X u u = ∑ i, (E fun x => s.f i x * u x)^2 := by
  rw [s.splitX,h];simp [sq]
lemma psd (u : Fn ι) (h : E u = 0) : 0 ≤ bil s.X u u := by
  rw [s.nonconst u h];exact sum_nonneg fun _ _ => sq_nonneg _

lemma mu_low : 1 ≤ (8 * N κ + 2 : ℝ) * s.mu := by
  have hb : mix s.X (gram s.f) ≤ 2*s.mu := by
    rw [← s.mean,← mul_E];apply E_mono;intro x;rw [← mul_E];apply E_mono;intro y
    have hi : gram s.f x y ≤ 2 := by
      have he := sum_mul_sq_le_sq_mul_sq univ (fun i => s.f i x) (fun i => s.f i y)
      have hg := mul_le_mul (s.fbd x) (s.fbd y)
        (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      unfold gram;nlinarith
    nlinarith [s.xnn x y]
  rw [mix_gram] at hb
  have hv : (∑ i, (E fun x => (s.f i x)^2)^2) ≤ 2*s.mu := by
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    rw [s.nonconst _ (s.ctr i)]
    simp_rw [sq]
    exact single_le_sum (f:=fun j => (E fun x => s.f j x * s.f i x)*(E fun x => s.f j x * s.f i x))
      (fun _ _ => mul_self_nonneg _) (mem_univ i)
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1:ℝ)) (fun i => E fun x => (s.f i x)^2)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,s.ftot] at ht
  have hp : (0:ℝ)≤N κ := by positivity
  unfold N at *
  nlinarith [s.mun,mul_le_mul_of_nonneg_left hv hp,sq_nonneg s.mu]


end Slack

lemma avg_ch {a : Finset ι} (ha : a ≠ ∅) (hb : aᶜ ≠ ∅) :
    E (ch a) = 0 := by
  have he := E_orth (∅ : Finset ι) a
  simpa [Ne.symm ha, Ne.symm hb] using he

lemma ph_avg (hn : 16 ≤ N ι) (p : Pair ι) : E (ph p) = 0 := by
  apply avg_ch
  · intro he; have := p.property; simp [he] at this
  · intro he; have h := card_eq_zero.mpr he
    rw [card_compl,p.property] at h;unfold N at hn;omega

lemma ph_orth (hn : 16 ≤ N ι) (p q : Pair ι) :
    (E fun x => ph p x * ph q x) = if p=q then 1 else 0 := by
  have h : p.val ≠ q.valᶜ := by
    intro he; have := congrArg card he
    rw [card_compl,p.property,q.property] at this;unfold N at hn;omega
  unfold ph
  rw [E_orth, if_neg h, add_zero]
  simp [Subtype.val_inj]

lemma err_bd {n : ℕ} (h : 16≤n) :
    0 ≤ lo n - err n ∧ lo n - err n ≤ 2/(n:ℝ) ∧ 0 ≤ err n := by
  have hn : (16:ℝ) ≤ n := by exact_mod_cast h
  have hp : (0:ℝ)<n := by linarith
  have hl : 0<(n:ℝ)-1 := by linarith
  unfold lo err
  refine ⟨sub_nonneg.mpr ?_, le_trans (sub_le_self _ (by positivity)) ?_, by positivity⟩
  · rw [div_le_div_iff₀ (by positivity) hl]
    have he : (16:ℝ)^2 * n ≤ (n:ℝ)^3 := by
      rw [pow_succ (n:ℝ) 2];exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
    linarith
  · rw [div_le_div_iff₀ hl hp];linarith

namespace Slack
variable (s : Slack ι κ)

def coeff (i : κ) (p : Pair ι) := cf (s.f i) p.val
lemma m2_eq : s.m2 = ∑ i, ∑ p : Pair ι, (s.coeff i p)^2 := by
  unfold m2
  rw [mix_gram,sum_comm (f:=fun i p => s.coeff i p ^ 2)]
  apply sum_congr rfl;intro p _
  exact s.nonconst _ (ph_avg s.size p)
lemma m2_nn : 0 ≤ s.m2 := by
  rw [s.m2_eq];exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma diag_nn (a : Finset ι) : 0 ≤ dia s.X a := by
  by_cases ha : a=∅
  · subst a;simpa [dia,bil,s.mean] using s.mun
  by_cases hb : aᶜ=∅
  · rw [← dia_compl,hb];simpa [dia,bil,s.mean] using s.mun
  exact s.psd _ (avg_ch ha hb)
lemma mu_high : s.mu ≤ 2/(N ι:ℝ) * s.m2 + err (N ι) := by
  have he := quad_bound s.dvd s.size s.X s.zero (fun a _ _ => s.diag_nn a)
  simp_rw [s.mean,s.diag,E_const s.npos,mul_one] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_right (err_bd s.size).2.1 s.m2_nn) _)

