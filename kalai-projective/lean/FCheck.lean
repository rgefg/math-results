import FEven
open Finset
open scoped BigOperators Classical symmDiff
noncomputable section
namespace FinDiam
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped RealInnerProductSpace
variable {κ : Type} [Fintype κ]
def unitSign (x : Finset ι) := (Real.sqrt (dn ι))⁻¹ • vec (sgn x)
lemma norm_unitSign (h : 0 < N ι) (x : Finset ι) : ‖unitSign x‖ = 1 := by
  have h1 : 0 < dn ι := by exact_mod_cast h
  have ht : ‖vec (sgn x)‖^2 = dn ι := by rw [vec_sq];simp [norm2,sq,dn,N]
  have he : ‖vec (sgn x)‖ = Real.sqrt (dn ι) := by
    conv_rhs => rw [← ht,Real.sqrt_sq (norm_nonneg _)]
  rw [unitSign,norm_smul,he,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
lemma orth_sign {x y : Finset ι} (h : edge x y=0) : ⟪unitSign x, unitSign y⟫ = 0 := by
  rw [unitSign,unitSign,real_inner_smul_left,real_inner_smul_right,vec_inner]
  change _ * (_ * edge x y) = 0;rw [h];ring

abbrev Rn (n : ℕ) := Eu (Fin n)
def Admits (n m : ℕ) :=
  ∃ (f : Rn n → Rn m) (D : ℝ), 0 < D ∧
    (∀ x y, ‖x‖=1 → ‖y‖=1 → dist (f x) (f y) ≤ D) ∧
    (∀ x y, ‖x‖=1 → ‖y‖=1 → ⟪x,y⟫=0 → dist (f x) (f y) = D)

theorem arbitrary {n m : ℕ} (hn : 0<n) (hd : 4 ∣ n) (h : Admits n m) :
    (n:ℝ)^2 < 10^24*((m:ℝ)+1) := by
  obtain ⟨f,D,hD,hg,ho⟩ := h
  have ht : 0 < N (Fin n) := by simpa [N]
  have he := sign_bound hD (ι:=Fin n) (by simpa [N]) (fun x => f (unitSign x))
    (fun x y => hg _ _ (norm_unitSign ht x) (norm_unitSign ht y))
    (fun x y hy => ho _ _ (norm_unitSign ht x) (norm_unitSign ht y) (orth_sign hy))
  simpa [dn,N] using he

theorem no_subquadratic (m : ℕ → ℕ)
    (h : ∃ L, ∀ n : ℕ, L ≤ n → Admits n (m n)) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ L, ∀ n : ℕ, L ≤ n → (m n : ℝ) ≤ ε * (n:ℝ)^2) := by
  rintro hv
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := hv (1/10^25) (by norm_num)
  let n := 4*(10^12+L+M)
  have hd : 4 ∣ n := ⟨_,rfl⟩
  have hu : (4:ℝ)*10^12≤n := by exact_mod_cast (show 4*10^12≤n by unfold n;omega)
  have he := arbitrary (n:=n) (by unfold n;omega) hd (hL n (by unfold n;omega))
  have hx := hM n (by unfold n;omega)
  nlinarith only [he,hx,hu]

#print axioms even_bound
#print axioms arbitrary
#print axioms no_subquadratic

