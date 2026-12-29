import MABase
noncomputable section
open Real
namespace MM.MC
set_option maxHeartbeats 1200000

structure Curve (v I : ℕ → ℝ) (d t : ℝ) : Prop where
  dp : 0 < d
  tp : 0 < t
  small : t ≤ 1/1000
  pos : ∀ i, 0 ≤ v i
  drop : ∀ i, d*(v i)^2 ≤ v i - v (i+1)
  zero : I 0 = 0
  info : ∀ i, I (i+1) - I i ≤ d * v i / (2*(1-t))
  refl : ∀ k, 2*v k + 4*(1-t)^2*d*(∑ i ∈ Finset.range k, v i ^ 2) ≤ 1

namespace Curve
variable {v I : ℕ → ℝ} {d t : ℝ}
def J (v : ℕ → ℝ) (d : ℝ) (k : ℕ) := d * ∑ i ∈ Finset.range k, v i
def S (v : ℕ → ℝ) (d : ℝ) (k : ℕ) := d * ∑ i ∈ Finset.range k, v i^2
variable (h : Curve v I d t)
include h
lemma dec : Antitone v := by
  apply antitone_nat_of_succ_le
  intro i
  linarith [h.drop i,mul_nonneg h.dp.le (sq_nonneg (v i))]
lemma sn (k : ℕ) : 0 ≤ S v d k :=
  mul_nonneg h.dp.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
lemma energy (k : ℕ) : 2*v k + 4*(1-t)^2*S v d k ≤ 1 := by
  rw [S, ←mul_assoc]
  exact h.refl k
lemma crude (k : ℕ) : v k ≤ 1/2 := by
  linarith [h.energy k,mul_nonneg (show 0≤4*(1-t)^2 by positivity) (h.sn k)]
lemma Jn (k : ℕ) : 0 ≤ J v d k :=
  mul_nonneg h.dp.le (Finset.sum_nonneg (fun _ _ => h.pos _))
lemma Jtop (k : ℕ) : J v d k ≤ k*d/2 := by
  have hl := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => h.crude i)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hl
  rw [J]
  linarith only [mul_le_mul_of_nonneg_left hl h.dp.le]
lemma Jinfo (k : ℕ) : I k * (2*(1-t)) ≤ J v d k := by
  have hp : 0 < 2*(1-t) := by linarith [h.small]
  induction k with
  | zero => simp [J,h.zero]
  | succ k ih =>
    rw [J,Finset.sum_range_succ,mul_add]
    rw [J] at ih
    linarith only [ih,(le_div_iff₀ hp).mp (h.info k)]
lemma Jinc (k l : ℕ) : J v d (k+l) ≤ J v d k + (l:ℝ)*d/2 := by
  have hl := Finset.sum_le_sum (s:=Finset.range l) (fun i _ => h.crude (k+i))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hl
  rw [J,J,Finset.sum_range_add,mul_add]
  linarith only [mul_le_mul_of_nonneg_left hl h.dp.le]

lemma backwards {i k : ℕ} (hi : i ≤ k) :
    v k * exp (J v d k - J v d i) ≤ v i := by
  induction k,hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : v (k+1) * exp (d * v k) ≤ v k := by
      have h₁ := Real.add_one_le_exp (-(d * v k))
      have h₂ := mul_le_mul_of_nonneg_left h₁ (h.pos k)
      rw [exp_neg] at h₂
      apply (le_div_iff₀ (exp_pos _)).mp
      rw [div_eq_mul_inv]
      nlinarith only [h₂,h.drop k]
    have hj : J v d (k+1) = d*v k + J v d k := by
      rw [J,J,Finset.sum_range_succ];ring
    rw [hj,add_sub_assoc,Real.exp_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep (exp_pos _).le).trans ih

lemma Ebound {i k : ℕ} (hi : i ≤ k) :
    v k * exp (J v d k - J v d i) ≤ v k * exp (J v d k) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (h.Jn i))) (h.pos k)

lemma gap_sum (k : ℕ) :
    v k * exp (J v d k) - v k +
      d * ∑ i ∈ Finset.range k, v i * (v i - v k * exp (J v d k - J v d i)) ≤ S v d k := by
  let F := fun i => v k * exp (J v d k - J v d i)
  have H (i : ℕ) : F i - F (i+1) + d * (v i * (v i-F i)) ≤ d*(v i)^2 := by
    have hJ : J v d (i+1) = J v d i + d * v i := by rw [J,J,Finset.sum_range_succ,mul_add]
    have hs : F (i+1) = F i * exp (-(d*v i)) := by
      dsimp only [F]
      rw [hJ,sub_add_eq_sub_sub,sub_eq_add_neg (J _ _ _ - _),exp_add,mul_assoc]
    have hn : 0 ≤ F i := mul_nonneg (h.pos _) (exp_pos _).le
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d*v i))) hn]
  have ht := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => H i)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',← Finset.mul_sum,←Finset.mul_sum] at ht
  have h₀ : F 0 = v k * exp (J v d k) := by simp [F,J]
  have hk : F k = v k := by simp [F]
  rw [h₀,hk] at ht
  exact ht

lemma gap_plain (k : ℕ) :
    v k * exp (J v d k) - v k ≤ S v d k := by
  apply le_trans _ (h.gap_sum k)
  apply le_add_of_nonneg_right
  apply mul_nonneg h.dp.le
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (h.pos _) (sub_nonneg.mpr (h.backwards (Finset.mem_range.mp hi).le))

#print axioms gap_plain
end Curve
end MM.MC
