import BACoverC
import BBGauss
noncomputable section
open MeasureTheory Real
namespace BU
theorem prob_color {n : ℕ} (hn : 10^50 ≤ n) {ι : Type} [Fintype ι]
    (hc : Fintype.card ι ≤ (10^40 * n^3)^n)
    (A : ι → Set (E n)) (ha : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, (1:ℝ) / (2*bC^n) ≤ (ga n).real (A i)) :
    ∃ (k : ℕ) (c : ι → Fin k), (k:ℝ) ≤ 10^18 * (n:ℝ)^4 * bC^n ∧
      ∀ i j, Disjoint (A i) (A j) → c i ≠ c j := by
  have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ (10:ℕ)^50) hn
  have hn2 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hb : 1 ≤ bC^n := one_le_pow₀ (by norm_num [bC])
  have hp' : 0 < bC^n := by linarith
  let k := ⌈1000 * (n:ℝ)^2 * bC^n⌉₊
  have hk : 1000 * (n:ℝ)^2 * bC^n ≤ k := Nat.le_ceil _
  obtain ⟨z,hz⟩ := AuxC.simultaneous (ga n) A ha hp (AuxC.num_bound hn1 hc hk)
  choose c h using hz
  refine ⟨k,c,?_,?_⟩
  · have hk' : (k:ℝ) < 1000 * (n:ℝ)^2 * bC^n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hu : 1 ≤ (n:ℝ)^2 * bC^n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn2) hb
    calc
      _ ≤ 1001 * (n:ℝ)^2 * bC^n := by linarith
      _ ≤ _ := by gcongr <;> norm_num <;> assumption
  · intro i j hd e
    have hx := h i
    rw [e] at hx
    exact Set.disjoint_left.mp hd hx (h j)

#print axioms prob_color
end BU
