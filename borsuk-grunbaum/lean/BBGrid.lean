import BUDef
noncomputable section
open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
namespace BU.Grid

def q : ℕ := 10^12
def δ : ℝ := 1/q
lemma q_pos : 0 < q := by norm_num [q]
lemma δ_pos : 0 < δ := by unfold δ; exact one_div_pos.mpr (by exact_mod_cast q_pos)
lemma δ_val : δ = 1/1000000000000 := by norm_num [δ, q]

def bin (m : ℕ) (x : ℝ) : Fin (m+1) := ⟨min ⌊x⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma bin_val (m : ℕ) {x : ℝ} (hx : x ≤ m) : (bin m x).val = ⌊x⌋₊ :=
  min_eq_left (Nat.floor_le_of_le hx)

lemma bin_bounds (m : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ m) :
    ((bin m x).val:ℝ) ≤ x ∧ x < (bin m x).val + (1:ℝ) := by
  rw [bin_val m h₁]
  exact ⟨Nat.floor_le h₀, Nat.lt_floor_add_one _⟩

variable {n : ℕ}
abbrev Pixels (n : ℕ) := Fin n → Fin (2*q*n+1)
def pixel (x : E n) : Pixels n := fun i => bin (2*q*n) ((x i+1)*q*n)

lemma pixel_bounds {x : E n} (hx : ‖x‖ ≤ 1) (i : Fin n) :
    ((pixel x i).val:ℝ) ≤ (x i+1)*q*n ∧ (x i+1)*q*n < (pixel x i).val + (1:ℝ) := by
  have ht : |x i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  apply bin_bounds
  · exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity)

lemma pixel_close (hn : 1 ≤ n) {x y : E n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : pixel x = pixel y) : dist x y ≤ δ := by
  have hq : (0:ℝ) < q := by exact_mod_cast q_pos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh (i : Fin n) : ‖(x-y) i‖ ≤ δ/n := by
    have hx' := pixel_bounds hx i
    have hy' := pixel_bounds hy i
    rw [he] at hx'
    rw [PiLp.sub_apply, Real.norm_eq_abs, show δ/(n:ℝ)=1/((q:ℝ)*n) by unfold δ; ring, abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have h : ‖x-y‖^2 ≤ δ^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin n, (δ/n)^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)
      _ = (n:ℝ) * (δ/n)^2 := by simp
      _ ≤ _ := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
          (sq_nonneg δ)]
  rw [dist_eq_norm]
  nlinarith [δ_pos, norm_nonneg (x-y)]

lemma net (hn : 1 ≤ n) {S : Set (E n)} (hs : S.Nonempty) (hb : ∀ x ∈ S, ‖x‖ ≤ 1) :
    ∃ r : Pixels n → E n, (∀ i, r i ∈ S) ∧ ∀ x ∈ S, dist x (r (pixel x)) ≤ δ := by
  classical
  have h (i : Pixels n) : ∃ y ∈ S, ∀ x ∈ S, pixel x = i → pixel y = i := by
    by_cases hi : ∃ y ∈ S, pixel y = i
    · obtain ⟨y,hy,he⟩ := hi
      exact ⟨y,hy,fun _ _ _ => he⟩
    · obtain ⟨y,hy⟩ := hs
      exact ⟨y,hy,fun x hx he => (hi ⟨x,hx,he⟩).elim⟩
  choose r hr he using h
  exact ⟨r,hr,fun x hx => pixel_close hn (hb x hx) (hb _ (hr _)) (he _ x hx rfl).symm⟩

lemma card (n : ℕ) : Fintype.card (Pixels n) ≤ (10^40 * (n+1)^3)^(n+1) := by
  simp only [Pixels, Fintype.card_fun, Fintype.card_fin]
  have hc : 2*q ≤ 10^40 := by norm_num [q]
  have h' : 2*q*n+1 ≤ 10^40*(n+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right n hc) (by norm_num)
  have h'' : n+1 ≤ (n+1)^3 := Nat.le_self_pow (by norm_num) _
  apply (Nat.pow_le_pow_left (h'.trans (Nat.mul_le_mul_left _ h'')) n).trans
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

end BU.Grid
