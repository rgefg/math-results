import MASlab
noncomputable section
open Real Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace
namespace MM.C

def root := √((1:ℝ)/3)
def base := Real.log (2/3) / 2
theorem root_pos : 0 < root := by unfold root; positivity
theorem root_sq : root^2 = 1/3 := Real.sq_sqrt (by norm_num)
structure Patch where
  b : ℝ
  a : ℝ
  d : ℝ
  ρ : ℝ
  K : ℝ
  ha : 0 ≤ a
  hr : 0 < ρ
  hk : 0 ≤ K
  cost : ∀ {n : ℕ} (v : E n), ‖v‖ = 1 →
      ρ^n * vol n ≤ K * volume.real (slice v d)

def hit (P : Patch) (s : ℝ) :=
  2*P.b*s + 2*P.a*P.d*√(1+P.b^2-2*P.b*s) - P.b^2 - P.a^2

def good (P : Patch) (δ ε s : ℝ) : Prop :=
  (root+δ)^2 < hit P s ∧ base + δ < rate s + log P.ρ + ε/2

theorem patch_at {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    ∃ P : Patch, good P 0 ε t := by
  let u := max (2/3) (1-t^2)
  have hu : 0 < u := lt_max_of_lt_left (by norm_num)
  let m := exp (base - rate t)
  have hm : 0 < m := exp_pos _
  have hm2 : m^2 = (2/3)/u := by
    rw [show m^2 = exp (log (2/3) - log u) by
          rw [sq,← Real.exp_add]
          congr 1
          unfold base rate u
          ring, Real.exp_sub,Real.exp_log (by norm_num),Real.exp_log hu]
  have hm1 : m^2 ≤ 1 := by
    rw [hm2,div_le_iff₀ hu,one_mul]
    exact le_max_left _ _
  let ρ := exp (base - rate t - ε/4)
  have hr : 0 < ρ := exp_pos _
  have hrm : ρ^2 < m^2 := by
    have hlt : ρ < m := Real.exp_lt_exp.2 (by linarith)
    nlinarith
  let d := √(1 - (m^2+ρ^2)/2)
  have hd : 0 ≤ d := sqrt_nonneg _
  have hd2 : d^2 = 1 - (m^2+ρ^2)/2 := Real.sq_sqrt (by linarith)
  obtain ⟨K,hk,hK⟩ := lower hd hr (by linarith)
  let a := d*√(1-t^2)
  let P : Patch := ⟨t,a,d,ρ,K,by unfold a; positivity,hr,hk,hK⟩
  refine ⟨P,?_,?_⟩
  · rw [add_zero,root_sq]
    change 1/3 < 2*t*t + 2*a*d*√(1+t^2-2*t*t) - t^2 - a^2
    rw [show 1+t^2-2*t*t = 1-t^2 by ring,show 2*t*t + 2*a*d*√(1-t^2) - t^2 - a^2 =
      t^2 + d^2 * (√(1-t^2))^2 by unfold a; ring]
    by_cases ht : 1-t^2 ≤ 0
    · linarith [mul_nonneg (sq_nonneg d) (sq_nonneg √(1-t^2))]
    · rw [Real.sq_sqrt (le_of_not_ge ht)]
      have hm3 : m^2 * (1-t^2) ≤ 2/3 := by
        refine (mul_le_mul_of_nonneg_left (le_max_right (2/3) (1-t^2)) (sq_nonneg m)).trans ?_
        rw [hm2,show max (2/3) (1-t^2)=u from rfl,div_mul_cancel₀ _ hu.ne']
      linarith [mul_lt_mul_of_pos_right (show 1-m^2 < d^2 by linarith) (lt_of_not_ge ht)]
  · change base + 0 < rate t + log (exp (base - rate t - ε/4)) + ε/2
    rw [log_exp]
    linarith

theorem rate_cont : Continuous rate := by
  unfold rate
  apply Continuous.div_const
  apply Continuous.log
  · fun_prop
  · intro t
    exact (show 0 < max (2/3) (1 - t^2) from lt_max_of_lt_left (by norm_num)).ne'

theorem good_open (P : Patch) (δ ε : ℝ) : IsOpen {s | good P δ ε s} := by
  have hc : Continuous (hit P) := by unfold hit; fun_prop
  exact (isOpen_lt continuous_const hc).inter
    (isOpen_lt continuous_const ((rate_cont.add continuous_const).add continuous_const))

theorem patch_pos {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    ∃ P : Patch, ∃ δ : ℝ, 0 < δ ∧ good P δ ε t := by
  obtain ⟨P,h1,h2⟩ := patch_at he t
  have hgo : ∀ᶠ δ in 𝓝 (0:ℝ), good P δ ε t :=
    (show ∀ᶠ δ in 𝓝 (0:ℝ), (root+δ)^2 < hit P t from
      (continuousAt_const.add continuousAt_id |>.pow 2).eventually_lt continuousAt_const h1).and
      (show ∀ᶠ δ in 𝓝 (0:ℝ), base+δ < rate t + log P.ρ + ε/2 from
      (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const h2)
  obtain ⟨δ,hg,hδ⟩ := ((hgo.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioi 0)).exists
  exact ⟨P,δ,hδ,hg⟩
end MM.C
