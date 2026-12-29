import FBase
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def raw (n : ℕ) : ℕ → ℝ
| 0 => 1
| 1 => 0
| k+2 => -raw n k * (k+1:ℝ) / (n - (k+1:ℝ))

def lam (n k : ℕ) := raw n (min k (n-k))

lemma raw_odd (n k : ℕ) : raw n (2*k+1) = 0 := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega, raw, ih]
    simp

lemma lam_sym {n k : ℕ} (hk : k ≤ n) : lam n (n-k) = lam n k := by
  unfold lam;rw [Nat.sub_sub_self hk, min_comm]

lemma low_rec {n k : ℕ} (hn : 4 ∣ n) (h : 0 < n) (hk : 2*k ≤ n) :
    k * lam n (k-1) + ((n:ℝ)-k) * lam n (k+1) = 0 := by
  cases k with
  | zero =>
    have h2 : 1 ≤ n-1 := by omega
    simp [lam, min_eq_left h2, raw]
  | succ k =>
    rw [Nat.succ_sub_one]
    by_cases he : 2*(k+1)=n
    · obtain ⟨l,hl⟩ := hn
      have eq : k = 2*(l-1)+1 := by omega
      have h1 : min k (n-k) = k := min_eq_left (by omega)
      have h2 : min (k.succ+1) (n-(k.succ+1)) = k := by omega
      unfold lam;rw [h1,h2, show raw n k=0 from eq.symm ▸ raw_odd n (l-1)]
      ring
    · have hp : (n:ℝ)-(k+1:ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by
        exact_mod_cast (show k+1<n by omega)))
      unfold lam
      rw [min_eq_left (show k ≤ n-k by omega), min_eq_left (show k.succ+1 ≤ n-(k.succ+1) by omega),
        show k.succ+1=k+2 by omega, raw]
      push_cast; field_simp; ring

lemma lam_rec {n k : ℕ} (hn : 4 ∣ n) (h : 0 < n) (hk : k ≤ n) :
    k * lam n (k-1) + ((n:ℝ)-k) * lam n (k+1) = 0 := by
  by_cases hl : 2*k≤n
  · exact low_rec hn h hl
  · have he := low_rec hn h (show 2*(n-k)≤n by omega)
    rw [Nat.cast_sub hk, show n-k+1 = n-(k-1) by omega, lam_sym (by omega)] at he
    by_cases heq : k=n
    · subst k; linear_combination he
    · rw [show n-k-1=n-(k+1) by omega, lam_sym (by omega)] at he
      linear_combination he

abbrev N (ι : Type) [Fintype ι] := Fintype.card ι
def edge (x y : Finset ι) := ∑ i, sgn x i * sgn y i
def ker (x y : Finset ι) := ∑ a : Finset ι, lam (N ι) a.card * (ch a x * ch a y)

lemma lam_flip (hn : 4 ∣ N ι) (h : 0 < N ι) (a : Finset ι) :
    ∑ i : ι, lam (N ι) (flip {i} a).card = 0 := by
  rw [← sum_add_sum_compl a]
  have hl (i : ι) (hi : i ∈ a) : (flip {i} a).card = a.card-1 := by
    have he : flip {i} a = a.erase i := by
      change {i} ∆ a = _; ext j
      by_cases hji : j=i <;> simp [mem_symmDiff,hji,hi]
    rw [he,card_erase_of_mem hi]
  have hr (i : ι) (hi : i ∈ aᶜ) : (flip {i} a).card = a.card+1 := by
    have hi' := mem_compl.mp hi
    have he : flip {i} a = insert i a := by
      change {i} ∆ a = _; ext j
      by_cases hji : j=i <;> simp [mem_symmDiff,hji,hi']
    rw [he,card_insert_of_not_mem hi']
  rw [sum_congr rfl (fun i hi => congrArg (lam (N ι)) (hl i hi)),
    sum_congr (s₁:=aᶜ) rfl (fun i hi => congrArg (lam (N ι)) (hr i hi)),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ a)]
  exact lam_rec hn h (card_le_univ a)

lemma edge_ker (hn : 4 ∣ N ι) (h : 0 < N ι) (x y : Finset ι) :
    edge x y * ker x y = 0 := by
  unfold edge ker
  rw [sum_mul]
  have he (i : ι) : sgn x i * sgn y i * (∑ a : Finset ι, lam (N ι) a.card * (ch a x * ch a y)) =
      ∑ a : Finset ι, lam (N ι) (flip {i} a).card * (ch a x * ch a y) := by
    rw [← Equiv.sum_comp (flip {i}) (fun a : Finset ι => lam (N ι) a.card * (ch a x * ch a y)), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hf (u : Finset ι) : ch (flip {i} a) u = sgn u i * ch a u := by
      change ch ({i} ∆ a) u = _; rw [← ch_mul, ch_one]
    simp_rw [hf];linear_combination (lam (N ι) (flip {i} a).card * (ch a x * ch a y) * (sgn y i * sgn y i)) *
      sgn_sq x i + (lam (N ι) (flip {i} a).card * (ch a x * ch a y)) * sgn_sq y i
  simp_rw [he]
  rw [sum_comm];apply sum_eq_zero;intro a _
  rw [← sum_mul,lam_flip hn h,zero_mul]


lemma raw_decay {n k : ℕ} (hk : 2*(k+2) ≤ n) : |raw n (k+2)| ≤ |raw n k| := by
  have hp : (k:ℝ)+1 < n-((k:ℝ)+1) := by
    have : (2:ℝ)*((k:ℝ)+2) ≤ n := by exact_mod_cast hk
    linarith
  rw [raw,abs_div,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<k+1 by positivity),
    abs_of_pos (show (0:ℝ)<n-((k:ℝ)+1) by linarith)]
  exact (div_le_iff₀ (by linarith : (0:ℝ)<n-((k:ℝ)+1))).mpr
    (mul_le_mul_of_nonneg_left hp.le (abs_nonneg _))

lemma raw_tail {n k : ℕ} (hk : 2*k≤n) (hl : 6≤k) : |raw n k| ≤ |raw n 6| := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h6 : k=6
    · subst k;exact le_rfl
    by_cases h7 : k=7
    · rw [h7, show 7=2*3+1 by decide,raw_odd,abs_zero];exact abs_nonneg _
    have h' := raw_decay (n:=n) (k:=k-2) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h'
    exact h'.trans (ih (k-2) (by omega) (by omega) (by omega))

lemma raw2 (n : ℕ) : raw n 2 = -1/((n:ℝ)-1) := by norm_num [raw]
lemma raw4 {n : ℕ} (h : 16≤n) : raw n 4 = 3/(((n:ℝ)-1)*(n-3)) := by
  have hn : (16:ℝ) ≤ n := by exact_mod_cast h
  norm_num [raw];field_simp
lemma raw6 {n : ℕ} (h : 16≤n) : raw n 6 = -15/(((n:ℝ)-1)*(n-3)*(n-5)) := by
  have hn : (16:ℝ) ≤ n := by exact_mod_cast h
  rw [show 6=4+2 by rfl, raw, raw4 h];norm_num;field_simp;ring

lemma lam_bounds {n k : ℕ} (hn : 16≤n) (hk : k≤n)
    (h0 : k ≠ 0) (h0' : n-k ≠ 0) (h2 : k ≠ 2) (h2' : n-k ≠ 2) :
    -(120/(n:ℝ)^3) ≤ lam n k ∧ |lam n k| ≤ 12/(n:ℝ)^2 := by
  let l := min k (n-k)
  change -(120/(n:ℝ)^3) ≤ raw n l ∧ |raw n l| ≤ 12/(n:ℝ)^2
  have hn' : (16:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  by_cases ho : l=1 ∨ l=3 ∨ l=5
  · have he : raw n l = 0 := by
      convert raw_odd n (l/2) using 2;omega
    rw [he,abs_zero];constructor
    · exact neg_nonpos.mpr (by positivity)
    · positivity
  have hl : l=4 ∨ 6≤l := by unfold l at *;omega
  rcases hl with he|hl
  · rw [he,raw4 hn]
    have hp : 0 < ((n:ℝ)-1)*(n-3) := mul_pos (by linarith) (by linarith)
    rw [abs_of_pos (by positivity)]
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [div_le_div_iff₀ hp (by positivity)];nlinarith
  · have hb := raw_tail (n:=n) (k:=l) (by unfold l; omega) hl
    have hp : 0 < ((n:ℝ)-1)*(n-3)*(n-5) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [raw6 hn,abs_div,abs_of_pos hp,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<15)] at hb
    have h6 : |raw n l| ≤ 120/(n:ℝ)^3 := by
      refine hb.trans ?_
      rw [div_le_div_iff₀ hp (by positivity)]
      have he : (n:ℝ)^3 ≤ (2*(n-1))*(2*(n-3))*(2*(n-5)) := by
        rw [pow_succ,sq]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hn0.le (by linarith))
          (by linarith) hn0.le (mul_nonneg (by linarith) (by linarith))
      linarith
    refine ⟨(abs_le.mp h6).1,h6.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show (0:ℝ)≤n-10 by linarith)]


abbrev Pair (ι : Type) := {a : Finset ι // a.card = 2}
def ph (p : Pair ι) := ch p.val
lemma sum_pair (f : Finset ι → ℝ) :
    (∑ a : Finset ι, if a.card=2 then f a else 0) = ∑ p : Pair ι, f p.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun a => by simp) _

def grp (d : Finset ι → ℝ) (a : Finset ι) :=
  (if a = ∅ then d a else 0) + (if aᶜ = ∅ then d a else 0)
def pairgrp (d : Finset ι → ℝ) (a : Finset ι) :=
  (if a.card = 2 then d a else 0) + (if aᶜ.card = 2 then d a else 0)

lemma sum_grp (d : Finset ι → ℝ) (hs : ∀ a, d aᶜ = d a) :
    (∑ a, grp d a) = 2 * d ∅ := by
  have e := Equiv.sum_comp (Function.Involutive.toPerm (fun x : Finset ι => xᶜ) compl_compl)
      (fun a => if a=∅ then d a else 0)
  simp only [Function.Involutive.coe_toPerm,hs] at e
  simp only [grp,sum_add_distrib,e];simp [two_mul]

lemma sum_pairgrp (d : Finset ι → ℝ) (hs : ∀ a, d aᶜ = d a) :
    (∑ a, pairgrp d a) = 2 * ∑ p : Pair ι, d p.val := by
  have e := Equiv.sum_comp (Function.Involutive.toPerm (fun x : Finset ι => xᶜ) compl_compl)
      (fun a => if a.card=2 then d a else 0)
  simp only [Function.Involutive.coe_toPerm,hs] at e
  simp only [pairgrp,sum_add_distrib,e,sum_pair,two_mul]

def lo (n : ℕ) : ℝ := 1/((n:ℝ)-1)
def err (n : ℕ) : ℝ := 120/(n:ℝ)^3

lemma lam_energy (hn : 16 ≤ N ι) (d : Finset ι → ℝ)
    (hs : ∀ a, d aᶜ = d a)
    (hd : ∀ a : Finset ι, a.card ≠ 2 → aᶜ.card ≠ 2 → 0 ≤ d a)
    (he : ∑ a : Finset ι, lam (N ι) a.card * d a = 0) :
    d ∅ ≤ (lo (N ι)-err (N ι)) * (∑ p : Pair ι, d p.val)
          + err (N ι) * ((∑ a, d a) / 2) := by
  have hp : 0 ≤ err (N ι) := by unfold err; positivity
  have hpt (a : Finset ι) :
      grp d a - (lo (N ι)-err (N ι))*pairgrp d a - err (N ι)*d a ≤
      lam (N ι) a.card * d a := by
    have h1 : a.card ≤ N ι := card_le_univ _
    have h2 : aᶜ.card = N ι-a.card := card_compl _
    unfold grp pairgrp
    by_cases ha : a.card = 2
    · have hh : lam (N ι) a.card = -lo (N ι) := by
        rw [ha,lam,min_eq_left (by omega),raw2,lo,neg_div]
      rw [hh,if_neg (show a ≠ ∅ by intro e; simp [e] at ha),
         if_neg (show aᶜ ≠ ∅ by intro e;rw [e,card_empty] at h2;omega),
         if_pos ha,if_neg (by omega : aᶜ.card ≠ 2)]; apply le_of_eq; ring
    by_cases hb : aᶜ.card = 2
    · have hh : lam (N ι) a.card = -lo (N ι) := by
        rw [← lam_sym h1, ← h2,hb,lam,min_eq_left (by omega),raw2,lo,neg_div]
      rw [hh,if_neg (show a ≠ ∅ by intro e;have h0 := card_eq_zero.mpr e;omega),
        if_neg (show aᶜ ≠ ∅ by intro e; simp [e] at hb),if_neg ha,if_pos hb];apply le_of_eq;ring
    have he' := mul_nonneg hp (hd a ha hb)
    rw [if_neg ha,if_neg hb]
    by_cases hz : a = ∅
    · have hu : aᶜ ≠ ∅ := by intro e;have h0 := card_eq_zero.mpr e;have h3 := card_eq_zero.mpr hz;omega
      rw [if_pos hz,if_neg hu,show a.card=0 by simp [hz]]
      simp only [lam,Nat.min_zero,zero_min,raw];linarith
    by_cases hz' : aᶜ = ∅
    · rw [if_neg hz, if_pos hz',← lam_sym h1,← h2,show aᶜ.card=0 by simp [hz']]
      simp only [lam,zero_min,raw];linarith
    rw [if_neg hz, if_neg hz']
    have hl := (lam_bounds hn h1 (mt card_eq_zero.mp hz)
      (by rw [← h2];exact mt card_eq_zero.mp hz') ha (by omega)).1
    change -err (N ι) ≤ _ at hl
    linarith [mul_le_mul_of_nonneg_right hl (hd a ha hb)]
  have H := sum_le_sum (s:=univ) (fun a _ => hpt a)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_grp d hs,sum_pairgrp d hs,he] at H
  linarith

