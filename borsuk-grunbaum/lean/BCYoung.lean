import BCProp

noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace BU
open AuxP
variable {n : ℕ} {ι : Type} {x : ι → E n} (P : Proposal x)
  {a : ℝ} {i j : ι}

set_option maxHeartbeats 1500000

def Proposal.scale := √(n:ℝ)*√(QC P.h)
def Proposal.weight (a : ℝ) := √(1-a^2) * (1.11/(2*P.scale))

lemma Proposal.scale_sq : P.scale^2 = (n:ℝ)*QC P.h := by
  have h := (QC_bounds P.h0 P.h1).1
  unfold Proposal.scale
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by linarith)]

lemma Proposal.scale_pos (hn : 0 < n) : 0 < P.scale := by
  have hq : 0 < QC P.h := by linarith [(QC_bounds P.h0 P.h1).1]
  unfold Proposal.scale
  positivity

lemma young_vec {v w b : E n} {l k : ℝ}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (he : ⟪v,w⟫ ≤ -l+κ) (hk : 0 < k) :
    ⟪v + (0.65:ℝ) • w,b⟫ ≤
      (1.11/(2*k))*(‖b‖^2-k^2) + k * (lineC l + 0.6*κ) := by
  let z := v + (0.65:ℝ) • w
  have h : ‖z‖^2 ≤ 1 + 2*0.65*(-l+κ) + 0.65^2 := by
    unfold z
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    nlinarith [norm_nonneg v,norm_nonneg w]
  have h₁ := sq_nonneg ‖k • z - (1.11:ℝ) • b‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by positivity)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*k ≠ 0)]
  change 2*k*⟪z,b⟫ ≤ _
  unfold lineC
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  have hκ : 0 ≤ κ*k^2 := by unfold κ; positivity
  linarith only [h₁,hh,hκ]

lemma Proposal.step_bound (hn : 0 < n) (L : Layer P.f a)
    (hi : InLayer P.f a (x i)) (hj : InLayer P.f a (x j)) (he : ⟪x i,x j⟫ ≤ δ)
    (u v : E n) :
    P.adj a j u + P.fee a i v ≤
      P.weight a * (‖P.B (u,v)‖^2 - (n:ℝ)*QC P.h) +
      √(n:ℝ)*(supportC P.h a + 0.8*κ) +
      (a*⟪P.f,P.A (u,v)⟫ - 0.65*⟪resid a P.f (x i),P.B (u,v)-P.g v⟫) := by
  have hw : 0 < 1-a^2 := L.pos
  have h₁ := young_vec (b:=P.B (u,v)) (L.n_le hj) (L.n_le hi) (L.edge hi hj he)
      (P.scale_pos hn)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (1-a^2))
  rw [← real_inner_smul_left,smul_add,smul_comm,L.ren_eq,L.ren_eq,P.scale_sq,
    inner_add_left,real_inner_smul_left] at h₂
  have hh : √P.h ≤ 1 := by nlinarith [Real.sq_sqrt P.h0,P.h1]
  have ht : βC*√P.h*⟪P.f,x j⟫ ≤ βC*√P.h*a+κ/8 := by
    have h' : βC*√P.h ≤ 1 := by unfold βC;linarith
    have h'' : 0 ≤ βC*√P.h := by unfold βC; positivity
    nlinarith [mul_le_mul_of_nonneg_left hj.hi h'',
      mul_le_mul_of_nonneg_right h' (by unfold κ; positivity : 0 ≤ κ/8)]
  have hq : √(QC P.h) ≤ 1 := by
    have h := QC_bounds P.h0 P.h1
    nlinarith [Real.sq_sqrt (show 0 ≤ QC P.h by linarith [h.1]),h.2]
  have hw' : √(1-a^2)*√(QC P.h) ≤ 1 :=
    (mul_le_of_le_one_right (sqrt_nonneg _) hq).trans
      (by nlinarith [sq_sqrt hw.le,sq_nonneg a])
  have h₃ : 0.6*κ*(√(1-a^2)*√(QC P.h)) ≤ 0.675*κ := by
    unfold κ;linarith
  have hmaj := P.major u v j
  have h₄ := mul_le_mul_of_nonneg_left ht (sqrt_nonneg (n:ℝ))
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg (n:ℝ))
  have eq : ⟪resid a P.f (x j),P.B (u,v)⟫ =
      ⟪x j,P.A (u,v)⟫ - a*⟪P.f,P.A (u,v)⟫ - P.fee a j u := by
    rw [Proposal.B,inner_sub_right,real_inner_smul_right]
    unfold resid Proposal.fee
    rw [inner_sub_left,real_inner_smul_left]
    rfl
  rw [eq] at h₂
  rw [inner_sub_right]
  unfold Proposal.adj Proposal.pay Proposal.fee Proposal.weight supportC
  unfold Proposal.fee at h₂
  unfold Proposal.scale at h₂ ⊢
  unfold level at h₂
  linarith only [h₂,hmaj,h₄,h₅]
end BU
