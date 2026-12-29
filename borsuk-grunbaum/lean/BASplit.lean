import BALift
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP

section
variable {n : ℕ} {f g : E n → E n} {s r a b t : ℝ}

private def branch (f : E n → E n) (r a : ℝ) (u x : E n) := f (a • u + r • x)

private theorem lip_branch (hf : LipschitzWith 1 f) (hr : r^2 ≤ 1) (a : ℝ) (u : E n) :
    LipschitzWith 1 (branch f r a u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hf.dist_le_mul (a • u + r • x) (a • u + r • y)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs] at hh
  have hle : |r| ≤ 1 := le_of_sq_le_sq (by simpa using hr) zero_le_one
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hle)

private def block (f : E n → E n) (r a b t : ℝ) (u : E n) :=
  pair (ga n) (branch f r a u) (heat t (branch f r b u))

private def pol (s : ℝ) (f g : E n → E n) := (1/2:ℝ) • (f + s • g)

private theorem lip_pol (hs : s = 1 ∨ s = -1) (hf : LipschitzWith 1 f)
    (hg : LipschitzWith 1 g) : LipschitzWith 1 (pol s f g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh : ‖s‖ = 1 := by rcases hs with rfl|rfl <;> simp
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [dist_eq_norm] at h1 h2
  simp only [pol,Pi.smul_apply,Pi.add_apply,dist_eq_norm,← smul_sub,
    add_sub_add_comm,norm_smul]
  rw [dist_eq_norm] at h1 h2
  have hn := norm_add_le (f x-f y) (s • (g x-g y))
  rw [norm_smul,hh] at hn
  norm_num
  norm_num at h1 h2
  linarith

theorem pair_mul_right {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Ω → E n) (a : ℝ) : pair μ u (a • v) = a * pair μ u v := by
  simp only [pair,Pi.smul_apply,real_inner_smul_right,integral_const_mul]

theorem pair_mul_left {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Ω → E n) (a : ℝ) : pair μ (a • u) v = a * pair μ u v := by
  simp only [pair,Pi.smul_apply,real_inner_smul_left,integral_const_mul]

variable [IsProbabilityMeasure (ga n)]

private theorem covary_pol (h : Law n) (hs : s = 1 ∨ s = -1) (ht : t^2 ≤ 1)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    covary (pol s f g) t =
      (pair (ga n) f (heat t f) + pair (ga n) g (heat t g) + s *
      (pair (ga n) f (heat t g) + pair (ga n) g (heat t f))) / 4 := by
  have he : heat t (pol s f g) = pol s (heat t f) (heat t g) := by
    funext x
    have hi : Integrable (fun y => s • g (mix t (x,y))) (ga n) := (mix_int h hg t x).smul s
    simp only [pol,heat,Pi.smul_apply,Pi.add_apply,integral_smul,
      integral_add (mix_int h hf t x) hi]
  have hu := lip_mem h hf
  have hv := lip_mem h hg
  have hp := lip_mem h (heat_lip h ht hf)
  have hq := lip_mem h (heat_lip h ht hg)
  rw [covary,he,pol,pol,pair_mul_left,pair_mul_right,
    add_pair hu (hv.const_smul s) (hp.add (hq.const_smul s)),pair_mul_left,
    pair_add hu hp (hq.const_smul s),pair_add hv hp (hq.const_smul s),pair_mul_right,pair_mul_right]
  rcases hs with rfl|rfl <;> ring

private theorem block_mean (h : Law n) (hf : LipschitzWith 1 f) (hr : 0 ≤ r)
    (ha : a^2+r^2=1) (hb : b^2+r^2=1) (ht : t^2 ≤ 1) :
    Integrable (block f r a b t) (ga n) ∧
    (∫ u, block f r a b t u ∂ga n) = covary f (a*b+r^2*t) := by
  have hl : b^2+(r*t)^2 ≤ 1 := by
    rw [mul_pow]
    exact (add_le_add_left (mul_le_of_le_one_right (sq_nonneg r) ht) (b^2)).trans hb.le
  have hs : √(1-(b^2+(r*t)^2)) = r*sine t := by
    have h1 : 1-(b^2+(r*t)^2) = r^2*(1-t^2) := by rw [mul_pow]; linarith
    rw [h1,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr,sine]
  have he : ∀ u x, heat t (branch f r b u) x = lift₂ f b (r*t) (u,x) := by
    intro u x
    simp only [lift₂,heat,mix,branch,smul_add,smul_smul,hs,add_assoc]
  have hi := inner_int (lift₂_mem h hf ha.le) (lift₂_mem h hf hl)
  have hj := lift₂_pair h hf ha.le hl
  rw [show r*(r*t)=r^2*t by ring,pair,integral_prod _ hi] at hj
  have hk := hi.integral_prod_left
  rw [lift₂_boundary f ha] at hj hk
  unfold block pair
  simp only [he,Function.comp_apply,lin₂,branch] at hj hk ⊢
  exact ⟨hk,hj⟩
end

theorem split_cov {n : ℕ} [IsProbabilityMeasure (ga n)] (h : Law n) {f : E n → E n}
    (hf : LipschitzWith 1 f) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ G : E n → E n → E n, (∀ u, LipschitzWith 1 (G u)) ∧
      ∀ t : ℝ, |t| ≤ 1 → Integrable (fun u => covary (G u) t) (ga n) ∧
       (∫ u, covary (G u) t ∂ga n) =
         (covary f ((1-d)*t+d) + s * covary f ((1-d)*t-d))/2 := by
  let a := √d
  let r := √(1-d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r^2 = 1-d := Real.sq_sqrt (sub_nonneg.mpr hd')
  have hr'' : r^2 ≤ 1 := by linarith
  have ha : a^2=d := Real.sq_sqrt hd
  have hp : a^2+r^2=1 := by linarith
  have hm : (-a)^2+r^2=1 := by rw [neg_sq,hp]
  refine ⟨fun u => pol s (branch f r a u) (branch f r (-a) u),
    fun u => lip_pol hs (lip_branch hf hr'' _ u) (lip_branch hf hr'' _ u),?_⟩
  intro t ht
  have ht' : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
  obtain ⟨h1,e1⟩ := block_mean h hf hr hp hp ht'
  obtain ⟨h2,e2⟩ := block_mean h hf hr hm hm ht'
  obtain ⟨h3,e3⟩ := block_mean h hf hr hp hm ht'
  obtain ⟨h4,e4⟩ := block_mean h hf hr hm hp ht'
  simp only [covary_pol h hs ht' (lip_branch hf hr'' _ _) (lip_branch hf hr'' _ _)]
  refine ⟨((h1.add h2).add ((h3.add h4).const_mul s)).div_const _,?_⟩
  have h12 : Integrable (fun u => block f r a a t u + block f r (-a) (-a) t u) (ga n) := h1.add h2
  have h34 : Integrable (fun u => s*(block f r a (-a) t u + block f r (-a) a t u)) (ga n) :=
    (h3.add h4).const_mul s
  change (∫ u, (block f r a a t u + block f r (-a) (-a) t u +
    s*(block f r a (-a) t u + block f r (-a) a t u))/4 ∂ga n) = _
  rw [integral_div,integral_add h12 h34,
    integral_add h1 h2,integral_const_mul,integral_add h3 h4,e1,e2,e3,e4,
    neg_mul_neg,mul_neg,neg_mul,← sq,ha,hr',add_comm d,add_comm (-d),← sub_eq_add_neg]
  ring

#print axioms split_cov
end BU.AuxP
