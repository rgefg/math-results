import FLinear
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
namespace Slack
variable (s : Slack ι κ)
def quad (w : α → V ι) (v : β → V ι) := mix s.X (both (t w) (t v))
def flow (w : α → V ι) := ∑ i, ∑ r, ∑ j, (dot (B (b2 (s.f i)) j) (w r)) ^2
def linearCost (w : α → V ι) := E fun x => s.p x * t w x x

lemma linearCost_nn (w : α → V ι) : 0 ≤ s.linearCost w :=
  E_nn fun x => mul_nonneg (s.pnn x) (sum_nonneg fun _ _ => mul_self_nonneg _)
lemma lin_split (u v : V ι) :
    bil s.X (linQ u v) (linQ u v) =
      2*(E fun x => s.p x*(dot u v * (lin u x * lin v x))) - s.mu * (dot u v)^2 +
      ∑ i, (dot (b2 (s.f i)) (symb u v))^2 := by
  rw [s.splitX,lin_avg s.size]
  simp only [lin_mix,s.ctr,zero_mul,zero_add]
  have he : (E fun x => s.p x*(dot u v * (lin u x * lin v x))) =
      dot u v * (s.mu * dot u v + dot (b2 s.p) (symb u v)) := by
    unfold mu;rw [← lin_mix,← mul_E];apply E_congr;intro x;unfold linQ;ring
  rw [he]
  simp_rw [sq];unfold mu;ring

lemma general_split (w : α → V ι) (v : β → V ι) :
    s.quad w v = 2*(E fun x => s.p x * cost w v x) - s.mu * ov w v +
        ∑ i, ∑ r, ∑ j, (dot (b2 (s.f i)) (symb (w r) (v j))) ^2 := by
  unfold quad;rw [t_gram,mix_gram,Fintype.sum_prod_type]
  simp only [s.lin_split,sum_add_distrib,sum_sub_distrib]
  unfold cost ov; simp only [mul_sum,E_sum]
  congr 1
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i r => ∑ j, (dot (b2 (s.f i)) (symb (w r) (v j)))^2)]
  apply sum_congr rfl;intro r _;rw [sum_comm]

lemma cross_eq (w : α → V ι) :
    s.quad w basis = 2*s.linearCost w - s.mu * wm w + s.flow w := by
  rw [s.general_split,ov_basis]
  simp_rw [cost_basis,lin_one];rfl
lemma all_eq : s.quad basis basis = dn ι*s.mu + 2*s.m2 := by
  have hc : s.linearCost basis = s.mu * dn ι := by
    have hx (x : Finset ι) : t basis x x = dn ι := by
      simp [t,gram,lin_basis,dn,N]
    unfold linearCost;simp_rw [hx,E_mul];rfl
  have hw : wm (basis (ι:=ι)) = dn ι := by simp [wm,norm_basis,dn,N]
  have hf : s.flow basis = 2*s.m2 := by
    rw [s.m2_eq,mul_sum];unfold flow
    apply sum_congr rfl;intro i _
    simp_rw [dot_basis];rw [sum_comm];exact sum_Bsq _
  rw [s.cross_eq,hc,hw,hf];ring
lemma self_le {w : α → V ι} (hw : wbdd w 1) :
    s.quad w w ≤ 2*s.linearCost w + mix s.X (K (tensor w)) := by
  have he : (E fun x => s.p x * cost w w x) ≤ s.linearCost w :=
    E_mono fun x => mul_le_mul_of_nonneg_left (cost_self hw x) (s.pnn x)
  rw [s.general_split,s.global_ex]
  apply add_le_add
  · linarith only [he,mul_nonneg s.mun (ov_nn w w)]
  · apply sum_le_sum;intro i _;rw [Fintype.sum_prod_type]
    unfold tensor
    simp_rw [dot_sym _ (b2 (s.f i))];exact le_rfl

lemma linearCost_CS {w : α → V ι} (hw : wbdd w 1) :
    (s.linearCost w - s.mu * wm w)^2 ≤ wm w * (4*s.p2) := by
  have he : s.linearCost w - s.mu * wm w =
      ∑ r, ∑ i, w r i * dot (B (b2 s.p) i) (w r) := by
    unfold linearCost wm t gram; simp only [mul_sum,E_sum,← sum_sub_distrib]
    apply sum_congr rfl;intro r _
    have ht := lin_mix s.p (w r) (w r)
    unfold linQ at ht
    rw [ht,symb_dot];simp [norm2,dot,mu,sq]
  rw [he]
  refine (mat_cs w (fun r i => dot (B (b2 s.p) i) (w r))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (wm_nn _)
  rw [sum_comm]
  have hh := sum_le_sum (s:=univ) fun i _ => hw (B (b2 s.p) i)
  simp only [one_mul,twice] at hh
  simp_rw [dot_sym _ (w _)]
  unfold p2;linarith only [hh,b2_le s.p]

