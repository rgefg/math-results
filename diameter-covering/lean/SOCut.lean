import SOReject
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace MM.SO
open MC
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] {n : ℕ} {x : ι → E n} {p μ : ι → ℝ} {K δ : ℝ}

lemma bad_nn (h : Law μ) (p : ι → ℝ) (K : ℝ) : 0 ≤ bad p μ K := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact h.nonneg _
  · exact le_rfl

lemma cut (hp : Law p) (h : Law μ) (hk : 0<K) (hn : (0:ℝ)<n) (hd : 0<δ) (hd' : δ≤1)
    {f : ι → ℝ} (hu : ∀ i, f i ≤ 2*n) (hl : -2*n ≤ av μ f)
    (hb : bad p μ K ≤ δ/10) :
    ∃ (q : ι → ℝ) (j : ι → ι), Law q ∧ (∀ i, q i ≤ (10/δ*K)*p i)
      ∧ (∀ i, 0 < q i → j i = i) ∧ ∀ i, av μ f - n*δ ≤ f (j i) := by
  let w := fun i => if μ i ≤ K*p i ∧ av μ f - n*δ ≤ f i then μ i else 0
  let d := ∑ i, w i
  have hn' : 0 ≤ (n:ℝ)*δ := by positivity
  have hst (i : ι) : μ i*f i ≤ μ i*(av μ f-n*δ)+
      5*n*(w i+(if K*p i < μ i then μ i else 0)) := by
    have hpos := h.nonneg i
    have hx := mul_le_mul_of_nonneg_left
      (show f i ≤ av μ f-n*δ+5*n by nlinarith [hu i]) hpos
    unfold w
    split_ifs with h₁ h₂ h₂
    · exact False.elim ((not_le.mpr h₂) h₁.1)
    · linarith only [hx]
    · linarith only [hx]
    · have hlt : f i < av μ f-n*δ := lt_of_not_ge fun hi => h₁ ⟨le_of_not_gt h₂,hi⟩
      simpa using mul_le_mul_of_nonneg_left hlt.le hpos
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hst i)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,h.total,one_mul,←Finset.mul_sum,
    Finset.sum_add_distrib] at hs
  change av μ f ≤ av μ f - n*δ + 5*n*(d + bad p μ K) at hs
  have hd₁ : δ/10 ≤ d := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hs,mul_le_mul_of_nonneg_left hb hn.le]
  have hdp : 0<d := by linarith
  let q := fun i => w i / d
  have hq : Law q := by
    constructor
    · intro i
      refine div_nonneg ?_ hdp.le
      unfold w
      split_ifs
      · exact h.nonneg _
      · exact le_rfl
    · unfold q
      rw [←Finset.sum_div]
      exact div_self hdp.ne'
  have hcmp (i : ι) : w i ≤ K*p i := by
    unfold w
    split_ifs with hg
    · exact hg.1
    · exact mul_nonneg hk.le (hp.nonneg _)
  obtain ⟨a,ha⟩ := hq.some_pos
  let j := fun i => if 0 < q i then i else a
  have hj (i : ι) : 0 < q (j i) := by
    unfold j
    split_ifs <;> assumption
  refine ⟨q,j,hq,?_,fun i hi => if_pos hi,?_⟩
  · intro i
    have he : 0 ≤ w i := by
      unfold w
      split_ifs
      · exact h.nonneg _
      · exact le_rfl
    unfold q
    rw [mul_assoc,div_mul_eq_mul_div,show 10*(K*p i)/δ=K*p i/(δ/10) by ring]
    exact (div_le_div_of_nonneg_right (hcmp i) hdp.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hk.le (hp.nonneg _)) (by positivity) hd₁)
  · intro i
    apply le_of_not_gt
    intro hh
    have hq₀ : q (j i) = 0 := by
      have hg : ¬(μ (j i) ≤ K*p (j i) ∧ av μ f - n*δ ≤ f (j i)) := fun h => (not_le.mpr hh) h.2
      exact (congrArg (· / d) (if_neg hg)).trans (zero_div d)
    exact (hj i).ne' hq₀

def score (x : ι → E n) (z : E n) (i : ι) : ℝ :=
  2*⟪x i,z⟫-‖z‖^2/2
omit [Fintype ι] in
lemma score_hi (hn : ∀ i, ‖x i‖^2 ≤ (n:ℝ)) (z : E n) (i : ι) :
    score x z i ≤ 2*n := by
  have hh := sq_nonneg ‖x i+x i-z‖
  rw [norm_sub_sq_real,inner_add_left,norm_add_sq_real,real_inner_self_eq_norm_sq] at hh
  unfold score
  linarith [hn i]

lemma mean_hi (hn : ∀ i, ‖x i‖^2 ≤ (n:ℝ)) (h : Law μ) (z : E n) :
    av μ (score x z) ≤ 2*n :=
  (av_mono h (g:=fun _ => 2*n) (score_hi hn z)).trans_eq (av_const h _)
lemma mean_score (x : ι → E n) (h : Law μ) (z : E n) :
    av μ (score x z) = 2*⟪avg x μ,z⟫-‖z‖^2/2 := by
  unfold score
  rw [av_sub,av_scale,av_const h,av_inner]
#print axioms cut
end MM.SO
