import MAGreedy
import MANet
open Filter Metric Real
noncomputable section
namespace MM.MC
namespace Nets

theorem expense {B D : ℝ} (hb : 0 < B) (hb' : B < R) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k:ℝ) ≤ exp ((R+B)/2)^n ∧
      D^n < exp (k*exp (-(n:ℝ)*B)) := by
  have hgap : 0 < (R+B)/2 - B := by linarith
  filter_upwards [poly_exp (show 0<D+2 by linarith) hgap 1,eventually_ge_atTop (1:ℕ)] with n hp hn
  let A := exp ((R+B)/2)^n
  let q := exp (-(n:ℝ)*B)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hA : A*q = exp (n*((R+B)/2 - B)) := by
    unfold A q
    rw [← exp_nat_mul,← exp_add]
    congr 1;ring
  refine ⟨⌊A⌋₊,Nat.floor_le (by unfold A; positivity),?_⟩
  rw [pow_one,←hA] at hp
  conv_lhs => rw [← Real.exp_log hd,← Real.exp_nat_mul]
  rw [exp_lt_exp]
  change (n:ℝ)*log D < (⌊A⌋₊:ℝ)*q
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one A) hq,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) (Nat.cast_nonneg (α:=ℝ) n)]

theorem base_lt {B : ℝ} (hb' : B < R) : exp ((R+B)/2) < √(3/2) := by
  have hr : exp R = √(3/2) := by
    have h : exp R ^ 2 = 3/2 := by
      rw [sq,←Real.exp_add,show R+R=log (3/2) by unfold R;ring,Real.exp_log (by norm_num)]
    rw [←h,Real.sqrt_sq (Real.exp_pos _).le]
  rw [←hr,exp_lt_exp]
  linarith
end Nets

theorem balls_of_hard (s B : ℝ) (hs : 0 < s) (hs' : s < 1/4)
    (hb : 0 < B) (hb' : B < R) (hh : ∀ᶠ n : ℕ in atTop, Hard s B n) :
    ∃ c : ℝ, 1 < c ∧ c < Real.sqrt (3/2) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded S → diam S = 1 →
        ∃ k : ℕ, (k:ℝ) ≤ c^n ∧ ∃ Y : Fin k → EuclideanSpace ℝ (Fin n),
        ∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2 := by
  let η := 1/2-√s
  have he : 0 < η := sub_pos.mpr ((Real.sqrt_lt hs.le (by norm_num)).mpr (by linarith))
  have hD : 0 < (η/2+1)/(η/2) := by positivity
  refine ⟨exp ((R+B)/2),Real.one_lt_exp_iff.mpr (by linarith),Nets.base_lt hb',?_⟩
  filter_upwards [hh,Nets.expense hb hb' hD,eventually_ge_atTop (1:ℕ)] with n hhard hk hn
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
  exact ⟨j,(dist_triangle _ _ _).trans ((add_le_add hxy hj).trans_eq (sub_add_cancel _ _))⟩

#print axioms balls_of_hard
end MM.MC
