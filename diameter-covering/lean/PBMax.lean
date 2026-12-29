import PBG

noncomputable section
open Complex Set Metric

namespace PB

lemma max_aux {A : Set ℂ} {f u : ℂ → ℂ} (hA : Bornology.IsBounded A) (hAc : IsClosed A)
    (hf : DifferentiableOn ℂ f A) (hu : DifferentiableOn ℂ u A)
    (hfront : ∀ z ∈ frontier A, ‖f z‖ ≤ Real.exp (u z).re) :
    ∀ z ∈ A, ‖f z‖ ≤ Real.exp (u z).re := by
  let F : ℂ → ℂ := fun z => f z * Complex.exp (-u z)
  have hiff (z : ℂ) : ‖F z‖ ≤ 1 ↔ ‖f z‖ ≤ Real.exp (u z).re := by
    dsimp [F]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
  have hdf : DifferentiableOn ℂ F (closure A) := by
    rw [hAc.closure_eq]
    exact hf.mul (Complex.differentiable_exp.comp_differentiableOn hu.neg)
  intro z hz
  exact (hiff z).1 (Complex.norm_le_of_forall_mem_frontier_norm_le hA hdf.diffContOnCl
    (fun w hw => (hiff w).2 (hfront w hw)) (subset_closure hz))

lemma max_scale {A : Set ℂ} {f u : ℂ → ℂ} (hA : Bornology.IsBounded A) (hAc : IsClosed A)
    (hf : DifferentiableOn ℂ f A) (hu : DifferentiableOn ℂ u A) (n : ℝ)
    (hfront : ∀ z ∈ frontier A, ‖f z‖ ≤ Real.exp (n * (u z).re)) :
    ∀ z ∈ A, ‖f z‖ ≤ Real.exp (n * (u z).re) := by
  have hm := max_aux hA hAc hf (differentiableOn_const (c := (n : ℂ)) |>.mul hu)
  simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using
    hm (by simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using hfront)

def disk (r : ℝ) := {z : ℂ | ‖z‖ ≤ r}

lemma disk_bdd (r : ℝ) : Bornology.IsBounded (disk r) :=
  (Metric.isBounded_closedBall (x := (0:ℂ)) (r := r)).subset fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz

lemma disk_closed (r : ℝ) : IsClosed (disk r) :=
  isClosed_le continuous_norm continuous_const

lemma disk_max {f u : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (disk r))
    (hu : DifferentiableOn ℂ u (disk r)) (n : ℝ)
    (hfront : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ Real.exp (n * (u z).re)) :
    ∀ z ∈ disk r, ‖f z‖ ≤ Real.exp (n * (u z).re) :=
  max_scale (disk_bdd r) (disk_closed r) hf hu n fun z hz =>
    hfront z (frontier_le_subset_eq continuous_norm continuous_const hz)

def half := disk 1 ∩ {z : ℂ | 0 ≤ z.re}

lemma half_max {f u : ℂ → ℂ} (hf : DifferentiableOn ℂ f (disk 1))
    (hu : DifferentiableOn ℂ u (disk 1)) (n : ℝ)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → ‖f z‖ ≤ Real.exp (n * (u z).re))
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re = 0 → ‖f z‖ ≤ Real.exp (n * (u z).re)) :
    ∀ z ∈ half, ‖f z‖ ≤ Real.exp (n * (u z).re) := by
  have ss : half ⊆ disk 1 := inter_subset_left
  have cl : IsClosed half := (disk_closed _).inter (isClosed_le continuous_const continuous_re)
  apply max_scale ((disk_bdd 1).subset ss) cl (hf.mono ss) (hu.mono ss) n
  intro z hz
  have h := cl.frontier_subset hz
  rcases frontier_inter_subset (disk 1) {z : ℂ | 0 ≤ z.re} hz with hk | hk
  · exact hc z (frontier_le_subset_eq continuous_norm continuous_const hk.1) h.2
  · exact hd z h.1 (Eq.symm (frontier_le_subset_eq continuous_const continuous_re hk.2))

end PB
