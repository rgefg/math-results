import BUCoeff
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
set_option maxHeartbeats 1800000
private def t : ℝ := 1.35
private def r : ℝ := 0.965
private def z : ℝ := 0.965+1.35*0.176
private def H : ℝ := 1.085

variable {n : ℕ}

private lemma one_dir {l : ℝ} (B A U V : E n)
    (hb : ‖B‖ ≤ 1) (ha : ‖A‖ ≤ 1) (he : ⟪B,A⟫ ≤ -l + κ) :
    2*t*⟪B,U⟫ + 2*z*⟪A,U⟫ + 2*t^2*r*⟪B,V⟫ ≤
      t^2*(1+r^2*‖V‖^2)+‖U‖^2+z^2+2*t*z*(-l+κ)+
      2*t*r*⟪U,V⟫-2*t*z*r*⟪A,V⟫ := by
  have hp := sq_nonneg ‖t • B - U + z • A - (t*r) • V‖
  rw [← real_inner_self_eq_norm_sq] at hp
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,
    real_inner_comm B U, real_inner_comm B A,real_inner_comm A U,real_inner_comm A V,
    real_inner_comm U V,real_inner_comm B V] at hp
  simp only [real_inner_self_eq_norm_sq] at hp
  have hb' : ‖B‖^2 ≤ 1 := by nlinarith [norm_nonneg B]
  have ha' : ‖A‖^2 ≤ 1 := by nlinarith [norm_nonneg A]
  have ht : 0 ≤ t := by norm_num [t]
  have hz : 0 ≤ z := by norm_num [z]
  linear_combination hp + t^2*hb' + z^2*ha' + (2*t*z)*he

def c₁ : ℝ := 1+t*r
def c₂ : ℝ := z/t
def c₃ : ℝ := (t^2*r^2+1)/(2*t)+H/2
def c₄ (l : ℝ) := t+z^2/t-2*z*(l-κ)+(1+l+κ)/H
def c₅ : ℝ := 2*r-H
def c₆ : ℝ := z*r

lemma score_gap {l : ℝ} (hl : 0 ≤ l) :
    c₄ l + 2*c₃ < 2*(c₁+c₂)*line l := by
  unfold c₄ c₃ c₁ c₂ line t z r H κ
  ring_nf
  linarith

lemma co_pos : 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ := by
  norm_num [c₁,c₂,c₃,t,r,z,H]

lemma two_dir {l : ℝ} (B C A D U V : E n)
    (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1) (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (he : ⟪B,A⟫ ≤ -l + κ) (hf : ⟪C,D⟫ ≤ -l + κ)
    (hg : -l - κ ≤ ⟪B,C⟫) :
    c₁*(⟪B,V⟫ + ⟪C,U⟫) + c₂*(⟪A,U⟫ + ⟪D,V⟫) ≤
      c₄ l + c₃*(‖U‖^2+‖V‖^2)+c₅*⟪U,V⟫-c₆*(⟪A,V⟫+⟪D,U⟫) := by
  have h₁ := one_dir B A U V hb ha he
  have h₂ := one_dir C D V U hc hd hf
  rw [real_inner_comm U V] at h₂
  have hs := sq_nonneg ‖B-C-H • (V-U)‖
  rw [← real_inner_self_eq_norm_sq] at hs
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm B C,real_inner_comm B U,real_inner_comm C U,
    real_inner_comm B V,real_inner_comm C V,real_inner_comm U V] at hs
  simp only [real_inner_self_eq_norm_sq] at hs
  have hb' : ‖B‖^2 ≤ 1 := by nlinarith [norm_nonneg B]
  have hc' : ‖C‖^2 ≤ 1 := by nlinarith [norm_nonneg C]
  have ht : 0 < t := by norm_num [t]
  have hH : 0 < H := by norm_num [H]
  unfold c₁ c₂ c₃ c₄ c₅ c₆
  unfold H t at *
  linear_combination (1/(2*1.35))*h₁+(1/(2*1.35))*h₂+
    (1/(2*1.085))*hs+(1/(2*1.085))*hb'+(1/(2*1.085))*hc'+(1/1.085)*hg
#print axioms two_dir
end BU
