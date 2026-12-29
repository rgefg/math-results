import DPNet
import DPInterfaces
open Real Filter Metric MeasureTheory
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 1800000

lemma vol_control {n : ℕ} {S : Set (E n)} {P : Finset (E n)} {r : ℝ} (hr : 0≤r)
    (hp : ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ r) :
    volume.real S ≤ (P.card:ℝ)*r^n*C.vol n := by
  have hs : S ⊆ ⋃ y ∈ P, closedBall y r := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hp x hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr hd⟩
  have hf : volume (⋃ y ∈ P, closedBall y r) ≠ ⊤ :=
    (measure_biUnion_lt_top P.finite_toSet (fun _ _ => measure_closedBall_lt_top)).ne
  refine (measureReal_mono hs hf).trans ((measureReal_biUnion_finset_le P (fun y => closedBall y r)).trans ?_)
  simp only [Measure.addHaar_real_closedBall _ _ hr,finrank_euclideanSpace_fin,Finset.sum_const,nsmul_eq_mul]
  rw [mul_assoc]; rfl

lemma dimensions {D : ℝ} (hd : 0<D) (hd' : D<2) :
    ∃ s r A : ℝ, 0<s ∧ s ≤ 1/4 ∧ √s < r ∧ B s < A ∧ exp A*(D*r)<1 := by
  have he : 0 < min (1/4:ℝ) ((1-D^2/4)/D^2) :=
    lt_min (by norm_num) (div_pos (by nlinarith) (by positivity))
  obtain ⟨s,hs,hs'⟩ := exists_between he
  have hu := hs'.trans_le (min_le_left _ _)
  have hd₀ := (lt_div_iff₀ (by positivity : 0<D^2)).mp (hs'.trans_le (min_le_right _ _))
  have hx : exp (B s)*D*√s < 1 := by
    have hq : (exp (B s)*D*√s)^2 < 1 := by
      rw [mul_pow,mul_pow,expB hs,Real.sq_sqrt hs.le,div_mul_eq_mul_div,
        div_mul_cancel₀ _ hs.ne',U]
      nlinarith [show 0 < s * D^2 by positivity]
    nlinarith
  obtain ⟨r,hr,hrr⟩ := exists_between ((lt_div_iff₀ (by positivity : 0<exp (B s)*D)).mpr
    (by linarith : √s*(exp (B s)*D)<1))
  have hr₀ : 0<r := (Real.sqrt_nonneg _).trans_lt hr
  have hy : B s < log (1/(D*r)) := by
    rw [← exp_lt_exp,Real.exp_log (by positivity),lt_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity : 0<exp (B s)*D)).mp hrr]
  obtain ⟨A,hA,hA'⟩ := exists_between hy
  refine ⟨s,r,A,hs,hu.le,hr,hA,?_⟩
  rw [←lt_div_iff₀ (by positivity : 0<D*r),←Real.exp_log (by positivity : 0<1/(D*r)),Real.exp_lt_exp]
  exact hA'

theorem small : SmallVolume := by
  intro D hd hd'
  obtain ⟨s,r,A,hs,hs',hr,ha,hA⟩ := dimensions hd hd'
  obtain ⟨L,hL,hL'⟩ := exists_between ha
  have hc := cover hs hr (by linarith [B_lo hs hs'] : 0<L) hL' (weak_hard hs hs' hL)
  have hr' : 0<r := (sqrt_nonneg _).trans_lt hr
  let a := -log (exp A * (D*r))
  have ha' : 0<a := neg_pos.mpr (log_neg (by positivity) hA)
  refine ⟨a,ha',?_⟩
  filter_upwards [hc] with n hn
  intro S hS
  have he : 0 ≤ 1/2 - (1/2-r) := by linarith
  have hh : 1 ≤ exp A ^ n := one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith [B_lo hs hs']))
  obtain ⟨P,hP,hp⟩ := Piercing.cover_le hd.le he hh hn hS
  rw [sub_sub_cancel] at hp
  refine (vol_control (by positivity : 0≤D*r) hp).trans ?_
  have hz : exp (-(n:ℝ)*a) = exp A ^ n * (D*r)^n := by
    unfold a
    rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log (by positivity),mul_pow]
  rw [hz]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity)) (C.vol_pos n).le
#print axioms small
end MM.DP
