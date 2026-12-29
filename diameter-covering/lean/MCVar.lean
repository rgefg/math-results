import MABase
open Real
noncomputable section
namespace MM.MC
set_option maxHeartbeats 1000000
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → ℝ} {q : κ → ℝ}

def ex (p : ι → ℝ) (f : ι → ℝ) := ∑ i, p i * f i
def vv (p : ι → ℝ) (f : ι → ℝ) := ex p (fun i => f i ^2) - (ex p f)^2

lemma ex_const (hp : Law p) (a : ℝ) : ex p (fun _ => a) = a := by
  rw [ex,← Finset.sum_mul,hp.total,one_mul]

lemma ex_sub (p f g : ι → ℝ) : ex p (fun i => f i - g i) = ex p f - ex p g := by
  simp only [ex,mul_sub,Finset.sum_sub_distrib]

lemma ex_add (p f g : ι → ℝ) : ex p (fun i => f i + g i) = ex p f + ex p g := by
  simp only [ex,mul_add,Finset.sum_add_distrib]

lemma ex_smul (p f : ι → ℝ) (a : ℝ) : ex p (fun i => a * f i) = a * ex p f := by
  simp only [ex,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma ex_mono (hp : Law p) {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : ex p f ≤ ex p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i)

lemma ex_bound (hp : Law p) {f : ι → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : ex p f ≤ a :=
  (ex_mono hp (g:=fun _ => a) h).trans_eq (ex_const hp a)

lemma ex_nonneg (hp : Law p) {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ ex p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.nonneg i) (h i)

lemma ex_swap (p : ι → ℝ) (q : κ → ℝ) (f : ι → κ → ℝ) :
    ex p (fun i => ex q (f i)) = ex q (fun j => ex p (fun i => f i j)) := by
  simp only [ex,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma ex_sq (hp : Law p) (f : ι → ℝ) (a : ℝ) :
    ex p (fun i => (f i - a)^2) = vv p f + (ex p f - a)^2 := by
  have h : (fun i => (f i - a)^2) = (fun i => f i ^ 2 - (2*a)*f i + a^2) := by
    funext i;ring
  rw [h,ex_add,ex_sub,ex_const hp,ex_smul,vv];ring

lemma var_add (hp : Law p) (f : ι → ℝ) (a : ℝ) :
    vv p (fun i => a + f i) = vv p f := by
  have h := ex_sq hp f (-a)
  rw [vv,ex_add,ex_const hp]
  simp_rw [sub_neg_eq_add,add_comm _ a] at h
  linarith

lemma ex_cauchy (hp : Law p) (f : ι → ℝ) :
    (ex p f)^2 ≤ ex p (fun i => f i^2) := by
  have h := ex_nonneg hp (f:=fun i => (f i - ex p f)^2) fun _ => sq_nonneg _
  rw [ex_sq hp,sub_self,vv] at h
  linarith

lemma tensor (hp : Law p) (hq : Law q) (F : ι → κ → ℝ) (g : κ → ℝ)
    {A B : ℝ} (hA : ∀ i, vv q (F i) ≤ A)
    (hB : ∀ j, ex p (fun i => (F i j - g j)^2) ≤ B) :
    ex p (fun i => ex q (fun j => F i j ^2)) - (ex p (fun i => ex q (F i)))^2 ≤ A+B := by
  have haux := ex_bound hp hA
  unfold vv at haux
  rw [ex_sub] at haux
  have h := ex_mono hp (f:=fun i => (ex q (F i) - ex q g)^2)
    (g:=fun i => ex q (fun j => (F i j - g j)^2)) fun i => by
      dsimp only
      rw [← ex_sub]
      exact ex_cauchy hq _
  rw [ex_sq hp,ex_swap p q (fun i j => (F i j-g j)^2),vv] at h
  have he := ex_bound hq hB
  linarith [sq_nonneg (ex p (fun i => ex q (F i)) - ex q g)]
#print axioms tensor
end MM.MC
