import DPCritical
import MACover
import GAApply
open Real Filter Metric
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 1500000
theorem expense {B D A : ℝ} (hb : 0 < B) (hb' : B < A) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k:ℝ) ≤ exp A^n ∧
      D^n < exp (k*exp (-(n:ℝ)*B)) := by
  have hgap : 0 < A - B := by linarith
  filter_upwards [poly_exp (show 0<D+2 by linarith) hgap 1,eventually_ge_atTop (1:ℕ)] with n hp hn
  let C := exp A^n
  let q := exp (-(n:ℝ)*B)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hA : C*q = exp (n*(A - B)) := by
    unfold C q
    rw [← exp_nat_mul,← exp_add]
    congr 1;ring
  refine ⟨⌊C⌋₊,Nat.floor_le (by unfold C; positivity),?_⟩
  rw [pow_one,←hA] at hp
  conv_lhs => rw [← Real.exp_log hd,← Real.exp_nat_mul]
  rw [exp_lt_exp]
  change (n:ℝ)*log D < (⌊C⌋₊:ℝ)*q
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one C) hq,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) (Nat.cast_nonneg (α:=ℝ) n)]

theorem cover {s r L A : ℝ} (hs : 0<s) (hr : √s < r)
    (hb : 0 < L) (hL : L < A) (hh : ∀ᶠ n : ℕ in atTop, Hard s L n) :
    ∀ᶠ n : ℕ in atTop, Piercing.Cover (1/2-r) (exp A^n) n := by
  let η := r-√s
  have he : 0 < η := sub_pos.mpr hr
  have hD : 0 < (η/2+1)/(η/2) := by positivity
  filter_upwards [hh,expense hb hL hD,eventually_ge_atTop (1:ℕ)] with n hhard hk hn
  intro S hbd hd
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hS : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    by rw [h,Metric.diam_empty] at hd; norm_num at hd
  obtain ⟨o,ho⟩ := hS
  have hdist (x y : E n) (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ 1 :=
    (Metric.dist_le_diam_of_mem hbd hx hy).trans_eq hd
  obtain ⟨T,ht,hcount,hn⟩ := Nets.net (fun x hx => hdist x o hx ho) he
  obtain ⟨k,hk,hk'⟩ := hk
  obtain ⟨Y,hY⟩ := Nets.greedy hn' hhard (T:=T) (fun x hx y hy =>
    hdist _ _ (ht x hx) (ht y hy)) k (hcount.trans_lt hk')
  refine ⟨k,hk,Y,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hn x hx
  obtain ⟨j,hj⟩ := hY y hy
  refine ⟨j,(dist_triangle _ _ _).trans ((add_le_add hxy hj).trans_eq ?_)⟩
  unfold η
  ring

lemma expB {s : ℝ} (hs : 0<s) : exp (B s)^2=U s /s := by
  rw [B,sq,←Real.exp_add,add_halves,Real.exp_log (by unfold U; positivity)]
#print axioms cover
end MM.DP
