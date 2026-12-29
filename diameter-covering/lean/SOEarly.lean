import SOThreshold
noncomputable section
open Real
namespace MM.SO
open MC MC.Curve
set_option maxHeartbeats 1500000
variable {v I : ℕ → ℝ} {d t η : ℝ} {N l k : ℕ}
variable (h : Curve v I d t)
include h
lemma gap_short {k j : ℕ} (hj : j ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (he : v k * exp (J v d k) + a ≤ v j) (hv : 1/16 ≤ v j) :
    v k * exp (J v d k) - v k + (j:ℝ)*d*(a/16) ≤ S v d k := by
  refine le_trans ?_ (h.gap_sum k)
  apply add_le_add le_rfl
  have hm (i : ℕ) (hi : i < j) : a/16 ≤ v i * (v i-v k*exp (J v d k-J v d i)) := by
    have h₁ := h.dec hi.le
    have h₂ := h.Ebound (hi.le.trans hj)
    have h₃ : a ≤ v i-v k*exp (J v d k-J v d i) := by linarith
    linarith only [mul_le_mul (show 1/16 ≤ v i by linarith) h₃ ha (h.pos i)]
  have hl := Finset.sum_le_sum (s:=Finset.range j) (fun i hi => hm i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hl
  have hle := hl.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj) fun i hi _ => mul_nonneg (h.pos i)
      (sub_nonneg.mpr (h.backwards (Finset.mem_range.mp hi).le)))
  linarith only [mul_le_mul_of_nonneg_left hle h.dp.le]

lemma early (hl : (l:ℝ)*d=t) (hN : 16 ≤ N*t)
    (he : 0<η) (he' : η≤1/1000) (ht : t ≤ η^2/100000)
    (hi : ∀ r ≤ N, v (r*l) ≤ 3/32+η/2 → η-5*t ≤ I (r*l))
    (hk : 1/5 ≤ (k:ℝ)*d) (hv : F t ≤ v k*exp (J v d k))
    (hS : v k+S v d k ≤ 3/32+14*t) : False := by
  have h₀ : t ≤ η/100 := by nlinarith
  let r := ⌊η/4/t⌋₊
  let j := r*l
  have he₁ : (r:ℝ)*t ≤ η/4 := (le_div_iff₀ h.tp).mp (Nat.floor_le (by have := h.tp; positivity))
  have he₂ : η/8 ≤ (r:ℝ)*t := by
    have hle := (div_lt_iff₀ h.tp).mp (Nat.lt_floor_add_one (η/4/t))
    change η/4 < (r+1:ℝ)*t at hle
    linarith
  have hr : r ≤ N := by
    have : (r:ℝ) ≤ N := le_of_mul_le_mul_right (by linarith) h.tp
    exact_mod_cast this
  have hj : (j:ℝ)*d = (r:ℝ)*t := by rw [show j=r*l from rfl,Nat.cast_mul,mul_assoc,hl]
  have hjk : j ≤ k := by
    have : (j:ℝ) ≤ k := le_of_mul_le_mul_right (by linarith [h.Jtop k]) h.dp
    exact_mod_cast this
  have hvj : 3/32+η/2 < v j := by
    by_contra! hy
    have hle : η-5*t ≤ I j := hi _ hr hy
    linarith [h.I_bound j]
  have hgap := h.gap_plain k
  have hb := gap_short h hjk (show 0≤η/4 by positivity) (by linarith)
    (by linarith)
  rw [hj] at hb
  linarith only [mul_le_mul_of_nonneg_right he₂ he.le,hv,hb,hS,ht,
    F_lower t h.tp.le,show 0<η^2 by positivity]
#print axioms early
end MM.SO
