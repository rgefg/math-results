import BUCoeff
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type}
set_option maxHeartbeats 600000

def δ : ℝ := 1/1000000000
def level (a : ℝ) := a^2/(1-a^2)
def resid (a : ℝ) (f x : E n) := x - a • f
def ren (a : ℝ) (f x : E n) := (√(1-a^2))⁻¹ • resid a f x
structure Layer (f : E n) (a : ℝ) : Prop where
  unit : ‖f‖ = 1
  lo : 0 ≤ a
  hi : a^2 ≤ 1/2
structure InLayer (f : E n) (a : ℝ) (x : E n) : Prop where
  unit : ‖x‖ = 1
  lo : a ≤ ⟪f,x⟫
  hi : ⟪f,x⟫ ≤ a+κ/8

variable {f x y : E n} {a : ℝ}
lemma layer_cap (hf : ‖f‖ = 1) (ha : 0 ≤ a)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫ ≤ δ)
    (hlx : a ≤ ⟪f,x⟫) (hly : a ≤ ⟪f,y⟫) :
    ∃ b, Layer f b ∧ b ≤ a ∧ a+δ ≤ b+κ/8 := by
  have h : 2*a ≤ ‖x+y‖ := by
    have e := real_inner_le_norm f (x+y)
    rw [hf,one_mul,inner_add_right] at e
    linarith
  have e : ‖x+y‖^2 = 2 + 2*⟪x,y⟫ := by
    rw [norm_add_sq_real,hx,hy]
    ring
  unfold δ at he ⊢
  unfold κ
  by_cases hs : a^2 ≤ 1/2
  · exact ⟨a,⟨hf,ha,hs⟩,le_rfl,by linarith⟩
  · let b := √(1/2)
    have hb : 0 ≤ b := sqrt_nonneg _
    have hb' : b^2 = 1/2 := sq_sqrt (by norm_num)
    have hb'' : 0.5 ≤ b := by nlinarith
    have hu : a^2 ≤ 1/2 + 1/1000000000 := by nlinarith
    refine ⟨b,⟨hf,hb,hb'.le⟩,by nlinarith,?_⟩
    nlinarith
lemma Layer.w (L : Layer f a) : 1/2 ≤ 1-a^2 := by linarith [L.hi]
lemma Layer.pos (L : Layer f a) : 0 < 1-a^2 := by linarith [L.w]
lemma Layer.one (L : Layer f a) : a ≤ 1 := by nlinarith [L.hi]
lemma Layer.l0 (L : Layer f a) : 0 ≤ level a := div_nonneg (sq_nonneg _) L.pos.le
lemma Layer.l1 (L : Layer f a) : level a ≤ 1 :=
  (div_le_iff₀ L.pos).mpr (by linarith [L.hi])
lemma Layer.r_dot (L : Layer f a) :
    ⟪resid a f x,resid a f y⟫ = ⟪x,y⟫-a*⟪f,x⟫-a*⟪f,y⟫+a^2 := by
  simp only [resid,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x f,real_inner_self_eq_norm_sq f,L.unit]
  ring
lemma Layer.cost (L : Layer f a) (hx : InLayer f a x) :
    ‖resid a f x‖^2 ≤ 1-a^2 := by
  rw [← real_inner_self_eq_norm_sq,L.r_dot,real_inner_self_eq_norm_sq,hx.unit]
  nlinarith [mul_le_mul_of_nonneg_left hx.lo L.lo]
lemma Layer.ren_eq (L : Layer f a) (x : E n) :
    √(1-a^2) • ren a f x = resid a f x := by
  rw [ren,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.2 L.pos).ne',one_smul]
lemma Layer.n_le (L : Layer f a) (hx : InLayer f a x) : ‖ren a f x‖ ≤ 1 := by
  have hu := L.cost hx
  rw [← L.ren_eq x,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt L.pos.le] at hu
  have h : ‖ren a f x‖^2 ≤ 1 := le_of_mul_le_mul_left (by simpa using hu) L.pos
  nlinarith
lemma Layer.r_scale (L : Layer f a) (x y : E n) :
    ⟪resid a f x,resid a f y⟫ = (1-a^2)*⟪ren a f x,ren a f y⟫ := by
  rw [← L.ren_eq x,← L.ren_eq y,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← pow_two,sq_sqrt L.pos.le]
lemma Layer.edge (L : Layer f a) (hx : InLayer f a x) (hy : InLayer f a y)
    (he : ⟪x,y⟫ ≤ δ) :
    ⟪ren a f y,ren a f x⟫ ≤ -level a+κ := by
  apply le_of_mul_le_mul_left _ L.pos
  rw [real_inner_comm (ren a f x) (ren a f y),← L.r_scale,L.r_dot,mul_add,mul_neg,level,
    mul_div_cancel₀ _ L.pos.ne']
  unfold δ at he
  unfold κ
  linarith [mul_le_mul_of_nonneg_left hx.lo L.lo,mul_le_mul_of_nonneg_left hy.lo L.lo,L.w]
lemma Layer.pair (L : Layer f a) (hx : InLayer f a x) (hy : InLayer f a y)
    (hp : 0 ≤ ⟪x,y⟫) :
    -level a-κ ≤ ⟪ren a f x,ren a f y⟫ := by
  apply le_of_mul_le_mul_left _ L.pos
  rw [← L.r_scale,L.r_dot,mul_sub,mul_neg,level,mul_div_cancel₀ _ L.pos.ne']
  have h := mul_le_mul_of_nonneg_left hx.hi L.lo
  have h' := mul_le_mul_of_nonneg_left hy.hi L.lo
  unfold κ at *
  linarith [L.w,L.one]
lemma Layer.gain (L : Layer f a) (hx : InLayer f a x) (hy : InLayer f a y)
    (he : ⟪x,y⟫ ≤ δ) :
    1-κ ≤ ⟪x-y,resid a f x⟫ := by
  rw [resid,inner_sub_right,real_inner_smul_right,real_inner_comm f (x-y),
    inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hx.unit,real_inner_comm x y]
  have h := mul_le_mul_of_nonneg_left hx.hi L.lo
  have h' := mul_le_mul_of_nonneg_left hy.lo L.lo
  unfold κ at *
  unfold δ at he
  linarith [L.one]
#print axioms Layer.pair
#print axioms Layer.gain
end BU
