import FTensor
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ]
abbrev dn (ι : Type) [Fintype ι] : ℝ := (N ι : ℝ)
namespace Slack
variable (s : Slack ι κ)
def Small (_ : Slack ι κ) := 10^24 * (dn κ + 1) ≤ dn ι ^ 2
include s in
lemma dn16 : 16 ≤ dn ι := by exact_mod_cast s.size
include s in
lemma dn0 : 0 < dn ι := by linarith [s.dn16]
lemma big_mu (h : s.Small) : 10^22 ≤ dn ι ^ 2 * s.mu := by
  have hc : 0 ≤ dn κ := by unfold dn;positivity
  have hh := mul_le_mul_of_nonneg_right h s.mun
  have hl : 1 ≤ (8 * dn κ + 2) * s.mu := s.mu_low
  linarith only [hh,hl,s.mun,mul_nonneg hc s.mun]

lemma scale_est (h : s.Small) : 10^20 ≤ dn ι*s.m2 ∧ dn ι*s.mu ≤ 3*s.m2 ∧
    dn ι ^ 2 * s.p2 ≤ 100*s.m2 := by
  have hn := s.dn0
  have he : s.mu ≤ 2/dn ι*s.m2+120/dn ι^3 := s.mu_high
  replace he : dn ι ^ 3 * s.mu ≤ 2*(dn ι)^2*s.m2 + 120 := by
    refine (mul_le_mul_of_nonneg_left he (pow_pos hn 3).le).trans_eq ?_
    field_simp;ring
  have hz := mul_le_mul_of_nonneg_left (s.big_mu h) hn.le
  have hb : 10^20 ≤ dn ι*s.m2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [s.dn16,he,hz]
  refine ⟨hb,?_,?_⟩
  · have hi := mul_le_mul_of_nonneg_left hb hn.le
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [hi,he,s.dn16]
  · have hi := mul_le_mul_of_nonneg_left hb hn.le
    have hp : s.p2 ≤ 32/dn ι^2*s.m2 + 1152/dn ι^4 := s.p2_est
    replace hp : dn ι ^ 4 * s.p2 ≤ 32*(dn ι)^2*s.m2 + 1152 := by
      refine (mul_le_mul_of_nonneg_left hp (pow_pos hn 4).le).trans_eq ?_
      field_simp;ring
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [hi,hp,s.dn16]

lemma small_dim (h : s.Small) : dn κ ≤ dn ι ^ 2 / 10^24 := by unfold Small at h;linarith
lemma mpos (h : s.Small) : 0 < s.m2 := by
  by_contra! he
  linarith [(s.scale_est h).1,mul_nonpos_of_nonneg_of_nonpos s.dn0.le he]
lemma mn1 (h : s.Small) : 10^20 ≤ dn ι*s.m2 := (s.scale_est h).1
lemma m_mu (h : s.Small) : dn ι*s.mu ≤ 3*s.m2 := (s.scale_est h).2.1
lemma m_p2 (h : s.Small) : dn ι ^ 2*s.p2 ≤ 100*s.m2 := (s.scale_est h).2.2

end Slack
variable {α : Type} [Fintype α]
def K (a : α → Pv ι) := gram (fun j => form (a j))
def both (w v : KFn ι) : KFn ι := fun x y => w x y*v x y
lemma Kdiag (hn : 16 ≤ N ι) (a : α → Pv ι) : (E fun x => K a x x) = mass a := by
  unfold K gram mass;rw [E_sum];apply sum_congr rfl;intro j _
  simp_rw [← sq];exact form_2 hn _
lemma ks_sym (a : α → Pv ι) (x y : Finset ι) : K a x y = K a y x := by
  unfold K gram;exact sum_congr rfl fun _ _ => mul_comm _ _
lemma load_all {a : α → Pv ι} (ha : frame a) (f : Fn ι) (hf : E f = 0) (hn : 16 ≤ N ι) :
    ∑ j, norm2 (joint f (a j)) ≤ 60 * dn ι * E (fun x => f x^2) := by
  have h1 : 16 ≤ dn ι := by exact_mod_cast hn
  have h2 : 0 ≤ E (fun x => f x^2) := E_nn fun _ => sq_nonneg _
  have he := load_control (rows_bound ha) (b2 f)
  change loadB a (b2 f) ≤ 2*(4*dn ι)*norm2 (b2 f) at he
  linarith only [he,joint_sum ha f hf,mul_le_mul_of_nonneg_right h1 h2,
    mul_le_mul_of_nonneg_left (b2_le f) (show 0 ≤ dn ι by linarith)]

lemma mat_cs {β : Type} [Fintype β] (u v : α → β → ℝ) :
    (∑ j, ∑ p, u j p * v j p)^2 ≤ (∑ j, ∑ p, (u j p)^2) * ∑ j, ∑ p, (v j p)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun r : α × β => u r.1 r.2) (fun r => v r.1 r.2)
  simpa only [Fintype.sum_prod_type] using he

