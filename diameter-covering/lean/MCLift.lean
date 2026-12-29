import MCFinite
import MACaps
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1800000

variable {n : ℕ} {W r : ℝ} {x y : E n}

def put (a : ℝ) (x : E n) : E (n+1) :=
  (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm (Fin.cons (α:=fun _ => ℝ) a (fun i => x i))
def tail (z : E (n+1)) : E n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => z i.succ)
def top (W : ℝ) (x : E n) := put (√(W-‖x‖^2)) x
def sky (W : ℝ) (x : E n) := (√W)⁻¹ • top W x

lemma tail_put (a : ℝ) (x : E n) : tail (put a x) = x := by
  ext j
  rfl
lemma tail_norm (z : E (n+1)) : ‖tail z‖^2 ≤ ‖z‖^2 := by
  rw [norm_sq,norm_sq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)
lemma tail_sub (z z' : E (n+1)) : tail (z-z') = tail z - tail z' := by ext;rfl
lemma put_dist (a b : ℝ) (x y : E n) :
    ‖put a x - put b y‖^2=(a-b)^2+‖x-y‖^2 := by
  rw [norm_sq,norm_sq,Fin.sum_univ_succ]
  rfl

lemma top_norm (hx : ‖x‖^2 ≤ W) : ‖top W x‖^2=W := by
  rw [norm_sq,Fin.sum_univ_succ]
  change (√(W-‖x‖^2))^2 + ∑ i, (x i)^2 = _
  rw [Real.sq_sqrt (by linarith),←norm_sq];ring
lemma sky_norm (hw : 0 < W) (hx : ‖x‖^2 ≤ W) : ‖sky W x‖=1 := by
  have he : ‖top W x‖=√W := by
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (top_norm hx))
  rw [sky,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),he,inv_mul_cancel₀ (by positivity)]

lemma height {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a-b ≤ 1) (h' : b-a ≤ 1) :
    (√a - √b)^2 ≤ 1 := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  rcases le_total (√a) (√b) with hl|hl
  · nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg a)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg b)]

lemma sky_dot (hw : (n:ℝ)+1 ≤ (8/3)*W)
    (hx : ‖x‖^2 ≤ W) (hy : ‖y‖^2 ≤ W)
    (hl : ‖x‖^2-‖y‖^2 ≤ 1) (hr : ‖y‖^2-‖x‖^2 ≤ 1)
    (hd : ‖x-y‖^2 ≤ n) : -(1/3:ℝ) ≤ ⟪sky W x,sky W y⟫ := by
  have hw' : 0<W := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have hn : ‖top W x-top W y‖^2 ≤ (8/3)*W := by
    rw [top,top,put_dist]
    linarith [height (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (by linarith) (by linarith)]
  rw [norm_sub_sq_real,top_norm hx,top_norm hy] at hn
  rw [sky,sky,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      ←mul_inv,←sq,Real.sq_sqrt hw'.le,inv_mul_eq_div]
  rw [le_div_iff₀ hw']
  linarith

lemma sky_cap (hw : 0<W) (hx : ‖x‖^2 ≤ W) (hr : 0≤r)
    {z : E (n+1)} (hz : ‖z‖=1) (hh : r≤⟪sky W x,z⟫) :
    ‖x-tail ((r*√W) • z)‖^2 ≤ W*(1-r^2) := by
  have hn := tail_norm (top W x - (r*√W) • z)
  rw [tail_sub,show tail (top W x)=x from tail_put _ _] at hn
  apply hn.trans
  rw [norm_sub_sq_real,top_norm hx,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),hz,mul_one,mul_pow,Real.sq_sqrt hw.le,
      real_inner_smul_right]
  rw [sky,real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
  have he := mul_le_mul_of_nonneg_left hh (show 0≤r*√W by positivity)
  rw [←sq,mul_pow,Real.sq_sqrt hw.le] at he
  linarith
#print axioms sky_dot
#print axioms sky_cap
end MM.MC
