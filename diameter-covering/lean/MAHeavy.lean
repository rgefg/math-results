import MCSphere
noncomputable section
open Real Filter Metric
namespace MM.MC.Nets
variable {n : ℕ} {s B : ℝ} {T : Finset (E n)}

theorem heavy (hn : (0:ℝ)<n) (hh : Hard s B n)
    (hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1) (hT : T.Nonempty) :
    ∃ y : E n, exp (-(n:ℝ)*B) * T.card < ((T.filter (fun x => dist x y ≤ √s)).card:ℝ) := by
  obtain ⟨o,ho⟩ := hT
  let r := √(n:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hrs : r^2 = (n:ℝ) := Real.sq_sqrt hn.le
  let f := fun x : E n => r • (x-o)
  let p := fun _ : T => (T.card:ℝ)⁻¹
  have hc : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr (show T.Nonempty from ⟨o,ho⟩)
  have hp : Law p := by
    refine ⟨fun _ => by unfold p; positivity,?_⟩
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  have hnorm (x y : E n) : ‖f x - f y‖^2 = (n:ℝ)*(dist x y)^2 := by
    rw [show f x - f y = r • (x-y) by unfold f; rw [←smul_sub,sub_sub_sub_cancel_right],
      norm_smul,Real.norm_eq_abs,sq,dist_eq_norm]
    rw [←sq,mul_pow,sq_abs,hrs]
  have hD (x y : E n) (hx : x ∈ T) (hy : y ∈ T) : ‖f x-f y‖^2 ≤ (n:ℝ) := by
    rw [hnorm]
    exact mul_le_of_le_one_right hn.le (by simpa using pow_le_pow_left₀ dist_nonneg (hd x hx y hy) 2)
  have hF (i : T) : ‖f i‖^2 ≤ (n:ℝ) := by
    have h := hD _ _ i.2 ho
    rw [show f o = 0 by simp [f],sub_zero] at h
    exact h
  have hl := hh (fun i : T => f i) p hp hF (fun i j => hD _ _ i.2 j.2)
  unfold Light at hl
  push_neg at hl
  obtain ⟨z,hz⟩ := hl
  let y := o + r⁻¹ • z
  have hy : f y = z := by
    rw [show f y = r • (o+r⁻¹ • z-o) from rfl,add_sub_cancel_left,smul_smul,
      mul_inv_cancel₀ hr.ne',one_smul]
  have hdist (x : E n) (h : ‖f x-z‖^2 ≤ n*s) : dist x y ≤ √s := by
    rw [←hy,hnorm] at h
    exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_left h hn)
  refine ⟨y,?_⟩
  let G := fun x : E n => if dist x y ≤ √s then (T.card:ℝ)⁻¹ else 0
  have hcomp : exp (-(n:ℝ)*B) < ∑ i : T, G i := by
    apply lt_of_lt_of_le hz
    apply Finset.sum_le_sum
    intro i _
    dsimp only [p,G]
    split_ifs with h hd'
    · exact le_rfl
    · exact (hd' (hdist i h)).elim
    · positivity
    · exact le_rfl
  rw [Finset.univ_eq_attach T,Finset.sum_attach T G] at hcomp
  unfold G at hcomp
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv,lt_div_iff₀ hc] at hcomp
  exact hcomp
end MM.MC.Nets
