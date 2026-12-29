import BAKernel
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} [IsProbabilityMeasure (ga n)] {f : E n → E n} {t : ℝ}

private theorem pair_cross (hf : MemLp f 2 (ga n)) (hz : (∫ x, f x ∂ga n) = 0) :
    pair (ga₂ n) (f ∘ Prod.fst) (f ∘ Prod.snd) = 0 := by
  have hi := inner_int (hf.comp_measurePreserving (fst_m n)) (hf.comp_measurePreserving (snd_m n))
  unfold pair
  rw [integral_prod _ hi]
  simp only [Function.comp_apply, integral_inner (hf.integrable (by norm_num)),hz,inner_zero_right,
    integral_zero]

/-- One 45-degree rotation gives the sharp correlation estimate for even functions. -/
theorem heat_half (h : Law n) (ht : t^2 = 1/2) (ht0 : 0 ≤ t)
    (hl : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x) (hz : (∫ x, f x ∂ga n) = 0) :
    pair (ga n) f (heat t f) ≤ pair (ga n) f f / 2 := by
  have ht1 : t^2 ≤ 1 := by linarith
  have heq : sine t = t := by
    rw [sine, show 1-t^2 = t^2 by linarith,Real.sqrt_sq ht0]
  let u := (f ∘ Prod.fst : E n × E n → E n)
  let v := (f ∘ Prod.snd : E n × E n → E n)
  let p := u ∘ rotate t
  let q := v ∘ rotate t
  have hf := lip_mem h hl
  have hu := hf.comp_measurePreserving (fst_m n)
  have hv := hf.comp_measurePreserving (snd_m n)
  have hp := hu.comp_measurePreserving (rot_m h ht1)
  have hq := hv.comp_measurePreserving (rot_m h ht1)
  have hs : MeasurePreserving Prod.swap (ga₂ n) (ga₂ n) := Measure.measurePreserving_swap
  have ep : p ∘ Prod.swap = p := by
    funext z
    simp [p,u,rotate,mix,heq,add_comm]
  have eq : q ∘ Prod.swap = q := by
    funext z
    simp only [q,v,Function.comp_apply,rotate,Prod.fst_swap,Prod.snd_swap,heq]
    rw [← neg_sub,he]
  let N : E n × E n → E n × E n := Prod.map id (fun y => -y)
  have hn : MeasurePreserving N (ga₂ n) (ga₂ n) := (MeasurePreserving.id _).prod h.neg
  have en : p ∘ N = q := by
    funext z
    simp [p,u,q,v,N,rotate,mix,heq,sub_eq_add_neg]
  have svp : pair (ga₂ n) v p = pair (ga₂ n) u p := by
    have e : pair (ga₂ n) (u ∘ Prod.swap) (p ∘ Prod.swap) = pair (ga₂ n) u p :=
      map_pair hs hu hp
    rw [ep] at e
    exact e
  have svq : pair (ga₂ n) v q = pair (ga₂ n) u q := by
    have e : pair (ga₂ n) (u ∘ Prod.swap) (q ∘ Prod.swap) = pair (ga₂ n) u q :=
      map_pair hs hu hq
    rw [eq] at e
    exact e
  have suq : pair (ga₂ n) u q = pair (ga₂ n) u p := by
    have e : pair (ga₂ n) (u ∘ N) (p ∘ N) = pair (ga₂ n) u p :=
      map_pair hn hu hp
    rw [en] at e
    exact e
  have norm_uv : pair (ga₂ n) (u+v) (u+v) = 2 * pair (ga n) f f := by
    rw [pair_add_sq hu hv, pair_cross hf hz, map_pair (fst_m n) hf hf,map_pair (snd_m n) hf hf]
    ring
  have norm_pq : pair (ga₂ n) (p+q) (p+q) = 2 * pair (ga n) f f :=
    (map_pair (rot_m h ht1) (hu.add hv) (hu.add hv)).trans norm_uv
  have mix_uv : pair (ga₂ n) (u+v) (p+q) = 4 * pair (ga n) f (heat t f) := by
    have e : pair (ga₂ n) u p = pair (ga n) f (heat t f) := (heat_pair h ht1 hf hl).symm
    rw [add_pair hu hv (hp.add hq),pair_add hu hp hq,pair_add hv hp hq,svp,svq,suq,e]
    ring
  have b : 2 * 1 * 1 * pair (ga₂ n) (u+v) (p+q) ≤
      (1:ℝ)^2 * pair (ga₂ n) (u+v) (u+v) + 1^2 * pair (ga₂ n) (p+q) (p+q) :=
    pair_cauchy (hu.add hv) (hp.add hq) 1 1
  rw [norm_uv,norm_pq,mix_uv] at b
  linarith
#print axioms heat_half
end BU.AuxP
