import BBCov
noncomputable section
open MeasureTheory Filter Real
open scoped RealInnerProductSpace Topology
namespace BU.AuxP
open BU.Walsh

def CanSplit (n : ℕ) :=
  ∀ {f : E n → E n}, LipschitzWith 1 f → ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 →
  ∀ s : ℝ, s = 1 ∨ s = -1 →
    ∃ G : E n → E n → E n, (∀ u, LipschitzWith 1 (G u)) ∧
      ∀ t : ℝ, |t| ≤ 1 → Integrable (fun u => covary (G u) t) (ga n) ∧
       (∫ u, covary (G u) t ∂ga n) =
         (covary f ((1-d)*t+d) + s * covary f ((1-d)*t-d))/2

def shift (n : ℕ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (f (step n 1 x) + s*f (step n (-1) x))/2

lemma walk_split (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    walk (n+1) f t = walk n (shift n 1 f) t + t * walk n (shift n (-1) f) t := by
  have hh (s) : shift n s f = fun x =>
      (1/2)*(f ∘ step n 1) x + (s/2)*(f ∘ step n (-1)) x := by
    funext x
    simp only [shift,Function.comp_apply]
    ring
  rw [walk,hh,hh,walk_lin,walk_lin]
  ring

variable {n : ℕ} [IsProbabilityMeasure (ga n)] {f : E n → E n}
variable {ι : Type} [Fintype ι] {x w : ι → ℝ}

def moment_test (x w : ι → ℝ) := ∀ k : ℕ, 0 ≤ ∑ i, w i * x i ^ k

lemma walk_positive (h : Law n) (hc : CanSplit n) (hf : LipschitzWith 1 f)
    (hx : ∀ i, |x i| ≤ 1) (hw : moment_test x w) (m : ℕ) :
    0 ≤ ∑ i, w i * walk m (covary f) (x i) := by
  induction m generalizing f w with
  | zero =>
    have hh := hw 0
    simp only [pow_zero,mul_one] at hh
    rw [show (fun i => w i * walk 0 (covary f) (x i)) =
      fun i => w i * covary f 0 from rfl,← Finset.sum_mul]
    exact mul_nonneg hh (covary_zero h hf)
  | succ m ih =>
    have aux (s : ℝ) (hs : s=1 ∨ s= -1) (v : ι → ℝ) (hv : moment_test x v) :
        0 ≤ ∑ i, v i * walk m (shift m s (covary f)) (x i) := by
      obtain ⟨G,hg,he⟩ := hc hf (d:=1/((m:ℝ)+1)) (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) m]) s hs
      have ha : ∀ t, |t| ≤ 1 → Integrable (fun u => covary (G u) t) (ga n) ∧
          (∫ u, covary (G u) t ∂ga n) = shift m s (covary f) t := by
        intro t ht
        simpa only [shift,step,neg_div,sub_eq_add_neg] using he t ht
      have hu (i : ι) := walk_integral (F:=fun u => covary (G u)) ha m (x i)
      have hi : 0 ≤ ∫ u, ∑ i, v i * walk m (covary (G u)) (x i) ∂ga n :=
        integral_nonneg (fun u => ih (hg u) hv)
      rw [integral_finset_sum _ (fun i _ => (hu i).1.const_mul (v i))] at hi
      simp_rw [integral_const_mul,fun i => (hu i).2] at hi
      exact hi
    have h' : moment_test x (fun i => w i*x i) := by
      intro k
      simpa only [pow_succ',mul_assoc] using hw (k+1)
    simp_rw [walk_split,mul_add,← mul_assoc,Finset.sum_add_distrib]
    exact add_nonneg (aux 1 (Or.inl rfl) w hw) (aux (-1) (Or.inr rfl) _ h')

theorem covary_positive (h : Law n) (hc : CanSplit n) (hf : LipschitzWith 1 f)
    (hx : ∀ i, |x i| ≤ 1) (hw : moment_test x w) : 0 ≤ ∑ i, w i * covary f (x i) := by
  have hh : Tendsto (fun j => ∑ i, w i * walk (j+1) (covary f) (x i)) atTop
      (𝓝 (∑ i, w i * covary f (x i))) :=
    tendsto_finset_sum _ (fun i _ => (covary_tendsto h hf _ (hx i)).const_mul _)
  exact ge_of_tendsto' hh (fun j => walk_positive h hc hf hx hw (j+1))

end BU.AuxP
