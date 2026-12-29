import BUDef
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace BU

namespace Jung
variable {n : ℕ}
def lift (x : E n) := (x, ‖x‖^2)
def v (x : E n × ℝ) := x.2 - ‖x.1‖^2
def d (x y : E n × ℝ) := x.2 + y.2 - 2*⟪x.1,y.1⟫

theorem symm (x y : E n × ℝ) : d x y = d y x := by
  unfold d
  rw [real_inner_comm, add_comm]

theorem step {S : Set (E n × ℝ)} {x y : E n × ℝ}
    (hy : y ∈ convexHull ℝ S) (h : ∀ z ∈ S, d x z ≤ 1) : d x y ≤ 1 := by
  suffices convexHull ℝ S ⊆ {z | d x z ≤ 1} from this hy
  refine convexHull_min (fun z hz => h z hz) ?_
  intro u hu w hw a b ha hb he
  change d x u ≤ 1 at hu
  change d x w ≤ 1 at hw
  change d x (a • u + b • w) ≤ 1
  have heq : d x (a • u + b • w) = a * d x u + b * d x w := by
    simp only [d, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      inner_add_right, real_inner_smul_right]
    linear_combination -x.2 * he
  rw [heq, ← he]
  exact add_le_add (mul_le_of_le_one_right ha hu) (mul_le_of_le_one_right hb hw)

theorem var_le {S : Set (E n)} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {p : E n × ℝ} (hp : p ∈ convexHull ℝ (lift '' S)) : v p ≤ 1/2 := by
  have hpp : d p p ≤ 1 := by
    apply step hp
    rintro _ ⟨x,hx,rfl⟩
    rw [symm]
    apply step hp
    rintro _ ⟨y,hy,rfl⟩
    have hh := pow_le_pow_left₀ dist_nonneg (h x hx y hy) 2
    rw [dist_eq_norm, norm_sub_sq_real] at hh
    change ‖x‖^2 + ‖y‖^2 - 2*⟪x,y⟫ ≤ 1
    linarith
  rw [d, real_inner_self_eq_norm_sq] at hpp
  unfold v
  linarith

theorem variation (p : E n × ℝ) (x : E n) (t : ℝ) :
    v ((1-t) • p + t • lift x) =
      v p + t * (‖x-p.1‖^2 - v p - t*‖x-p.1‖^2) := by
  simp only [v, lift, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm p.1 x]
  ring

theorem radius_le {S : Set (E n × ℝ)} {p : E n × ℝ} {x : E n}
    (hp : p ∈ convexHull ℝ S) (hx : lift x ∈ S)
    (hm : IsMaxOn v (convexHull ℝ S) p) : ‖x-p.1‖^2 ≤ v p := by
  by_contra! h
  let a := ‖x-p.1‖^2 - v p
  have ha : 0 < a := sub_pos.mpr h
  let b := a + 1 + ‖x-p.1‖^2
  have hb : 0 < b := by unfold b; positivity
  let t := a / b
  have ht : 0 < t := div_pos ha hb
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ hb).mpr
    unfold b
    linarith [sq_nonneg ‖x-p.1‖]
  have hh := hm ((convex_convexHull ℝ S) hp (subset_convexHull ℝ S hx)
    (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _))
  have hlt : t*‖x-p.1‖^2 < a := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (show ‖x-p.1‖^2 < b by unfold b; linarith) ht)
    exact div_mul_cancel₀ _ hb.ne'
  change v ((1-t) • p + t • lift x) ≤ v p at hh
  rw [variation] at hh
  exact (not_lt.mpr hh) (lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hlt)))
end Jung

theorem jung {n : ℕ} {S : Set (E n)} (hf : S.Finite)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) : ∃ c, ∀ x ∈ S, ‖x-c‖^2 ≤ 1/2 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨0, by simp [hS]⟩
  have hm := (hf.image Jung.lift).isCompact_convexHull
  obtain ⟨p, hp, hmax⟩ := hm.exists_isMaxOn
    ((hS.image Jung.lift).mono (subset_convexHull ℝ _))
    (show Continuous Jung.v from by unfold Jung.v; fun_prop).continuousOn
  exact ⟨p.1, fun x hx => (Jung.radius_le hp (Set.mem_image_of_mem _ hx) hmax).trans
    (Jung.var_le h hp)⟩
end BU
