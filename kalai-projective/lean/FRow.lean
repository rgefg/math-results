import FSlack
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ]
lemma numeric_lam {n k : ℕ} (hn : 16 ≤ n) (hk : k≤n) (h0 : k≠0) (h1 : n-k≠0) :
    -2/(n:ℝ) ≤ lam n k ∧ (lam n k)^2 ≤ 144/(n:ℝ)^4 +
      4/(n:ℝ)^2 * ((if k=2 then 1 else 0) + (if n-k=2 then 1 else 0)) := by
  have hb : (16:ℝ)≤n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by linarith
  by_cases ht : k=2 ∨ n-k=2
  · have he : lam n k = -1/((n:ℝ)-1) := by
      unfold lam; rw [show min k (n-k)=2 by omega, raw2]
    rw [he]
    have hu : 0<(n:ℝ)-1 := by linarith
    have hle : 1/((n:ℝ)-1) ≤ 2/n := by rw [div_le_div_iff₀ hu hp];linarith
    have hq := pow_le_pow_left₀ (by positivity) hle 2
    rw [div_pow (2:ℝ),show (2:ℝ)^2=4 by norm_num] at hq
    rw [neg_div,neg_div,neg_sq]
    refine ⟨neg_le_neg hle, hq.trans ?_⟩
    have he' : (1:ℝ) ≤ (if k=2 then 1 else 0) + (if n-k=2 then 1 else 0) := by
      split_ifs <;> norm_num
      omega
    exact le_trans (le_mul_of_one_le_right (by positivity) he') (le_add_of_nonneg_left (by positivity))
  have h := (lam_bounds hn hk h0 h1 (fun e => ht (Or.inl e)) (fun e => ht (Or.inr e))).2
  rw [if_neg (fun e => ht (Or.inl e)), if_neg (fun e => ht (Or.inr e)),add_zero,mul_zero,add_zero]
  have hle : 12/(n:ℝ)^2 ≤ 2/n := by rw [div_le_div_iff₀ (by positivity) hp];nlinarith
  refine ⟨by rw [neg_div];exact (abs_le.mp (h.trans hle)).1,?_⟩
  have hq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow,←pow_mul,show (12:ℝ)^2=144 by norm_num] at hq
  exact hq

namespace Slack
variable (s : Slack ι κ)
def p2 := E fun x => s.p x ^ 2
def rot (x y : Finset ι) := s.X x y * s.p x
def energy (a : Finset ι) := ∑ i, (cf (s.f i) a)^2
def tilt (a : Finset ι) := ∑ i, (cf (fun x => s.f i x * s.p x) a)^2
lemma energy_nn (a : Finset ι) : 0 ≤ s.energy a := sum_nonneg fun _ _ => sq_nonneg _
lemma tilt_nn (a : Finset ι) : 0 ≤ s.tilt a := sum_nonneg fun _ _ => sq_nonneg _
lemma p2_nn : 0 ≤ s.p2 := E_nn fun _ => sq_nonneg _
lemma rot_empty : dia s.rot ∅ = s.p2 := by
  unfold dia bil rot p2
  simp_rw [ch_empty,one_mul,mul_one,E_mul,s.row,sq]
lemma rot_eq {a : Finset ι} (ha : a≠∅) (hb : aᶜ≠∅) :
    dia s.rot a = (cf s.p a)^2 +
    ∑ i, cf (fun x => s.f i x*s.p x) a * cf (s.f i) a := by
  have he : dia s.rot a = bil s.X (fun x => s.p x * ch a x) (ch a) := by
    unfold dia rot bil; apply E_congr;intro;apply E_congr;intro;ring
  rw [he,s.splitX,avg_ch ha hb]
  simp only [mul_zero,zero_add, sub_zero,cf,sq,mul_assoc]
lemma energy_tot : ∑ a, s.energy a = 2*(1-s.mu) := by
  unfold energy; rw [sum_comm,← s.ftot, mul_sum]
  apply sum_congr rfl;intro i _;simp_rw [sq]; exact parseval _ _
lemma tilt_tot : ∑ a, s.tilt a ≤ 4*s.p2 := by
  unfold tilt;rw [sum_comm]
  simp_rw [sq,parseval,← mul_sum,← E_sum]
  rw [show 4*s.p2 = 2*(2*s.p2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold p2;rw [← mul_E];apply E_mono;intro x
  have he (i : κ) : s.f i x*s.p x*(s.f i x*s.p x) = (s.f i x)^2*s.p x^2 := by ring
  simp_rw [he,← sum_mul]
  exact mul_le_mul_of_nonneg_right (s.fbd x) (sq_nonneg _)
lemma energy_pairs : ∑ a, pairgrp s.energy a = 2*s.m2 := by
  rw [sum_pairgrp _ (by intro a;unfold energy;simp_rw [cf_compl]), s.m2_eq, sum_comm]
  rfl


lemma base_energy (a : Finset ι) :
    grp (dia s.rot) a ≤ lam (N ι) a.card * dia s.rot a + 2/(N ι:ℝ) * (cf s.p a)^2 +
    (1/16:ℝ) * s.tilt a + 576/(N ι:ℝ)^4 * s.energy a + 16/(N ι:ℝ)^2 * pairgrp s.energy a := by
  have h1 : a.card ≤ N ι := card_le_univ _
  have h2 : aᶜ.card = N ι-a.card := card_compl _
  have hn := s.size
  have h0 : 0 ≤ pairgrp s.energy a := by
    unfold pairgrp;split_ifs <;> linarith [s.energy_nn a]
  have he : 0 ≤ 2/(N ι:ℝ) * (cf s.p a)^2 := by positivity
  have hf : 0 ≤ (1/16:ℝ) * s.tilt a := mul_nonneg (by norm_num) (s.tilt_nn _)
  have hg : 0 ≤ 576/(N ι:ℝ)^4 * s.energy a := mul_nonneg (by positivity) (s.energy_nn _)
  have hh : 0 ≤ 16/(N ι:ℝ)^2 * pairgrp s.energy a := mul_nonneg (by positivity) h0
  unfold grp
  by_cases ha : a=∅
  · have hb : aᶜ ≠ ∅ := by intro e;have := card_eq_zero.mpr e;have := card_eq_zero.mpr ha;omega
    rw [if_pos ha,if_neg hb,card_eq_zero.mpr ha,lam,zero_min,raw];linarith
  by_cases hb : aᶜ=∅
  · rw [if_neg ha,if_pos hb,← lam_sym h1,← h2,card_eq_zero.mpr hb,lam,zero_min,raw];linarith
  rw [if_neg ha,if_neg hb,s.rot_eq ha hb]
  have hv := numeric_lam hn h1 (mt card_eq_zero.mp ha)
    (by rw [← h2];exact mt card_eq_zero.mp hb)
  have hv1 := mul_le_mul_of_nonneg_right hv.1 (sq_nonneg (cf s.p a))
  have hv2 := mul_le_mul_of_nonneg_right hv.2 (s.energy_nn a)
  rw [← h2] at hv2
  have hi : ((if a.card=2 then (1:ℝ) else 0)+(if aᶜ.card=2 then 1 else 0))*s.energy a =
      pairgrp s.energy a := by unfold pairgrp;split_ifs <;> ring
  rw [add_mul,mul_assoc _ _ (s.energy a),hi] at hv2
  have hz : 0 ≤ lam (N ι) a.card *
      (∑ i, cf (fun x => s.f i x * s.p x) a * cf (s.f i) a) +
      (1/16:ℝ)*s.tilt a + 4*(lam (N ι) a.card)^2*s.energy a := by
    unfold tilt energy;rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_nonneg;intro i _
    nlinarith [sq_nonneg ((cf (fun x => s.f i x * s.p x) a)/4 + 2*lam (N ι) a.card * cf (s.f i) a)]
  rw [neg_div] at hv1
  simp only [div_eq_mul_inv] at hv1 hv2 hz ⊢
  linarith only [hv1,hv2,hz]

lemma p2_est : s.p2 ≤ 32/(N ι:ℝ)^2 * s.m2 + 1152/(N ι:ℝ)^4 := by
  have he := sum_le_sum (s:=univ) fun a _ => s.base_energy a
  rw [sum_grp _ (dia_compl _),s.rot_empty,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,s.energy_tot,s.energy_pairs,
    dia_zero s.dvd s.npos _ (by intro x y h;unfold rot;rw [s.zero x y h,zero_mul])] at he
  have hv : (∑ a, (cf s.p a)^2) = 2*s.p2 := by unfold p2;simp_rw [sq];exact parseval _ _
  rw [hv] at he
  have hn : (16:ℝ) ≤ N ι := by exact_mod_cast s.size
  have hc := mul_le_mul_of_nonneg_right (show (2:ℝ)/N ι ≤ 1/8 from
    (div_le_iff₀ (by linarith : (0:ℝ)<N ι)).mpr (by linarith)) s.p2_nn
  have hd := mul_nonneg (show 0 ≤ 576/(N ι:ℝ)^4 by positivity) s.mun
  simp only [div_eq_mul_inv] at he hc hd ⊢
  linarith [s.tilt_tot,s.p2_nn]

