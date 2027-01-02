import FCheck

open Finset FinDiam
open scoped Classical symmDiff
noncomputable section
namespace Independent

abbrev V (n : ℕ) := {x : Finset (Fin n) // Even x.card}

theorem hadamard_bound {n m : ℕ} (hn : 4 ∣ n)
    (f : V n → EuclideanSpace ℝ (Fin m)) (D : ℝ) (hd : 0 < D)
    (h1 : ∀ x y, dist (f x) (f y) ≤ D)
    (h2 : ∀ x y : V n, 2 * (x.val ∆ y.val).card = n → dist (f x) (f y) = D) :
    (n:ℝ)^2 < 10^24*((m:ℝ)+1) := by
  have hpar (x : Finset (Fin n)) (hx : ch univ x = 1) : Even x.card := by
    rw [parity] at hx
    exact (neg_one_pow_eq_one_iff_even (show (-1:ℝ) ≠ 1 by norm_num)).mp hx
  let g (x : Finset (Fin n)) := if h : Even x.card then f ⟨x,h⟩ else 0
  have h := even_bound hd (show 4 ∣ N (Fin n) by simpa [N]) g
  have r : dn (Fin n)^2 < 10^24*(dn (Fin m)+1) := by
    apply h
    · intro x y hx hy
      simp only [g,dif_pos (hpar x hx),dif_pos (hpar y hy)]
      exact h1 _ _
    · intro x y hx hy e
      simp only [g,dif_pos (hpar x hx),dif_pos (hpar y hy)]
      apply h2
      have e' : (n:ℝ) - 2*(x ∆ y).card = 0 := by simpa [edge_card,dn,N] using e
      change 2*(x ∆ y).card = n
      exact_mod_cast (sub_eq_zero.mp e').symm
  simpa [dn,N] using r

#print axioms hadamard_bound
#check hadamard_bound
#check FinDiam.arbitrary
#check FinDiam.no_subquadratic
