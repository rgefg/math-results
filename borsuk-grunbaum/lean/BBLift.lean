import BBGrid
noncomputable section
open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
namespace BU.Grid
variable {n : ℕ}

def embed (a : ℝ) (x : E n) : E (n+1) :=
  (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm
    (Fin.cons (α := fun _ => ℝ) (√(1/2-a)) (fun i => x i))

lemma embed_inner (a : ℝ) (ha : a ≤ 1/2) (x y : E n) :
    ⟪embed a x, embed a y⟫ = (1/2-a) + ⟪x,y⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  change ⟪√(1/2-a),√(1/2-a)⟫ + ∑ i, ⟪x i,y i⟫ = _
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]

lemma embed_norm {a : ℝ} {x : E n} (ha : a ≤ ‖x‖^2) (hx : ‖x‖^2 ≤ 1/2) :
    1/2 ≤ ‖embed a x‖ := by
  have h := embed_inner a (ha.trans hx) x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (embed a x)]

def point (a : ℝ) (x : E n) := ‖embed a x‖⁻¹ • embed a x
lemma point_unit {a : ℝ} {x : E n} (ha : a ≤ ‖x‖^2) (hx : ‖x‖^2 ≤ 1/2) :
    ‖point a x‖ = 1 := by
  have hp : 0 < ‖embed a x‖ := lt_of_lt_of_le (by norm_num) (embed_norm ha hx)
  rw [point, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']

lemma point_pos {a : ℝ} {x y : E n} (hax : a ≤ ‖x‖^2) (hay : a ≤ ‖y‖^2)
    (hx : ‖x‖^2 ≤ 1/2) (h : dist x y ≤ 1) : 0 ≤ ⟪point a x,point a y⟫ := by
  have h' := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_eq_norm, norm_sub_sq_real] at h'
  rw [point, point, real_inner_smul_left, real_inner_smul_right,
    embed_inner a (hax.trans hx)]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))

lemma point_small {a : ℝ} {x y : E n}
    (hax : a ≤ ‖x‖^2) (hay : a ≤ ‖y‖^2)
    (hbx : ‖x‖^2 ≤ a + δ) (hby : ‖y‖^2 ≤ a + δ)
    (hx : ‖x‖^2 ≤ 1/2) (hy : ‖y‖^2 ≤ 1/2) (h : 1 - 3*δ ≤ dist x y) :
    ⟪point a x,point a y⟫ ≤ 1/1000000000 := by
  have h' := pow_le_pow_left₀ (show 0 ≤ 1-3*δ by rw [δ_val]; norm_num) h 2
  rw [dist_eq_norm, norm_sub_sq_real] at h'
  rw [point, point, real_inner_smul_left, real_inner_smul_right,
    embed_inner a (hax.trans hx), ← mul_assoc, ← mul_inv, inv_mul_eq_div]
  have hn := mul_le_mul (embed_norm hax hx) (embed_norm hay hy) (by norm_num)
    (norm_nonneg _)
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hn)).mpr
  rw [δ_val] at h' hbx hby
  linarith

def tier (x : E n) := bin q (‖x‖^2 * q)
def base (t : Fin (q+1)) : ℝ := t.val / (q:ℝ)
lemma tier_bounds {x : E n} (hx : ‖x‖^2 ≤ 1/2) :
    base (tier x) ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ base (tier x) + δ := by
  have hq : (0:ℝ) < q := by exact_mod_cast q_pos
  have hh := bin_bounds q (x := ‖x‖^2*q) (by positivity)
    (mul_le_of_le_one_left hq.le (by linarith))
  unfold base tier δ
  rw [div_le_iff₀ hq, ← add_div, le_div_iff₀ hq]
  exact ⟨hh.1, hh.2.le⟩
end BU.Grid
