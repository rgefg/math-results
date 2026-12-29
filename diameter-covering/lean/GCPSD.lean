import GCCont
open Filter Topology
noncomputable section
namespace GC.Jet
set_option maxHeartbeats 2200000
variable {n m j : ℕ} {ι : Type} [Fintype ι]

def Positive (m j n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → Vec n) (c : ι → ℝ),
      0 ≤ ∑ s, ∑ t, c s * c t * H m (dot (x s) (x t)) (N (x s)*N (x t)) j

def shifted (i : Fin n) (h : ℝ) (x : Vec n) (a : Bool) : Vec n :=
  if a then bump x i h else x
def weight (m j : ℕ) (i : Fin n) (h : ℝ) (x : Vec n) (a : Bool) : ℝ :=
  if a then -N x else h*L m j*x i+N x

lemma expand (m j : ℕ) (i : Fin n) (h : ℝ) (x y : Vec n) (r s : ℝ) :
    (∑ a, ∑ b, (r * weight m j i h x a)*(s * weight m j i h y b)*
      H m (dot (shifted i h x a) (shifted i h y b))
        (N (shifted i h x a)*N (shifted i h y b)) j) =
      h^2 * (r*s*partialK m j i h x y) := by
  have uu := (evaluate m j x y i (h:=h) (s:=h) (t:=h) (.inr rfl) (.inr rfl)).1
  have uv := (evaluate m j x y i (h:=h) (s:=h) (t:=0) (.inr rfl) (.inl rfl)).1
  have vu := (evaluate m j x y i (h:=h) (s:=0) (t:=h) (.inl rfl) (.inr rfl)).1
  have vv := (evaluate m j x y i (h:=h) (s:=0) (t:=0) (.inl rfl) (.inl rfl)).1
  simp only [bump_zero] at uv vu vv
  simp only [Fintype.sum_bool,shifted,weight,if_false,if_true,Bool.false_eq_true,
    ←uu,←uv,←vu,←vv,ev,partialK]
  ring

lemma switch (f : ι → Bool → ι → Bool → ℝ) :
    (∑ s : ι × Bool, ∑ t : ι × Bool, f s.1 s.2 t.1 t.2) =
      ∑ s, ∑ t, ∑ a, ∑ b, f s a t b := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma diff_pos (hp : Positive m j n) (i : Fin n) (x : ι → Vec n) (c : ι → ℝ)
    (h : ℝ) (hh : 0<h) :
    0 ≤ ∑ s, ∑ t, c s*c t*partialK m j i h (x s) (x t) := by
  have hs := hp (fun w : ι × Bool => shifted i h (x w.1) w.2)
     (fun w => c w.1 * weight m j i h (x w.1) w.2)
  refine nonneg_of_mul_nonneg_right ?_ (pow_pos hh 2)
  rw [switch (fun s a t b =>
      c s*weight m j i h (x s) a * (c t*weight m j i h (x t) b) *
      H m (dot (shifted i h (x s) a) (shifted i h (x t) b))
        (N (shifted i h (x s) a)*N (shifted i h (x t) b)) j)] at hs
  simp only [expand,←Finset.mul_sum] at hs
  exact hs

lemma deriv_pos (hp : Positive m j n) (i : Fin n) (x : ι → Vec n) (c : ι → ℝ) :
    0 ≤ ∑ s, ∑ t, c s*c t*partialK m j i 0 (x s) (x t) := by
  let f := fun h => ∑ s, ∑ t, c s*c t*partialK m j i h (x s) (x t)
  have hc : Continuous f := by
    unfold f
    exact continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun t _ =>
      continuous_const.mul (partialK_cont _ _ _ _ _)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
  exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin
    (fun h hh => diff_pos hp i x c h hh))

lemma positive (hm : 0<m) (hn : n=2*m+2) (j : ℕ) : Positive m j n := by
  induction j with
  | zero =>
    intro ι inst x c
    simp only [Hz,mul_one,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_self_nonneg _
  | succ j ih =>
    intro ι inst x c
    have hl : 0 < L m j := by unfold L;positivity
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos hl (dpos j))
    have ht := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => deriv_pos ih i x c)
    rw [Finset.sum_comm] at ht
    simp only [Finset.mul_sum]
    refine ht.trans_eq (Finset.sum_congr rfl fun s _ => ?_)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [←Finset.mul_sum,partialK_sum _ _ _ _ hn]
    ring
#print axioms positive
end GC.Jet
