import BBFiniteC
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace
namespace BU
namespace Grid
variable {n : ℕ}

lemma unit_ball (hn : 1 ≤ n) (hc : UnitColor (n+1))
    (S : Set (E n)) (hs : S.Nonempty) (hb : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∃ c : E n → Fin (size n),
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → dist x y ≤ 1-δ := by
  obtain ⟨r,hr,ht⟩ := net hn hs hb
  obtain ⟨c,he⟩ := finite_color hc r (fun i j => hd _ (hr i) _ (hr j))
  refine ⟨fun x => c (pixel x), ?_⟩
  intro x hx y hy heq
  have h := he (pixel x) (pixel y) heq
  have h₁ := dist_triangle x (r (pixel x)) y
  have h₂ := dist_triangle (r (pixel x)) (r (pixel y)) y
  rw [dist_comm (r (pixel y)) y] at h₂
  linarith only [h₁, h₂, h, ht x hx, ht y hy]

lemma arbitrary (hn : 1 ≤ n) (hc : UnitColor (n+1)) (S : Set (E n))
    (hb : Bornology.IsBounded S) (hd : 0 < diam S) :
    ∃ c : E n → Fin (size n), ∀ j, diam {x ∈ S | c x = j} < diam S := by
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, diam_empty] at hd
    exact lt_irrefl _ hd
  obtain ⟨o,ho⟩ := hs
  let f : E n → E n := fun x => (diam S)⁻¹ • (x-o)
  have he (x y : E n) : dist (f x) (f y) = dist x y / diam S := by
    unfold f
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div,
      dist_eq_norm, sub_sub_sub_cancel_right, dist_eq_norm]
  have ht : ∀ x ∈ f '' S, ∀ y ∈ f '' S, dist x y ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he, div_le_iff₀ hd, one_mul]
    exact dist_le_diam_of_mem hb hx hy
  have hz : (0 : E n) ∈ f '' S := ⟨o,ho, by simp [f]⟩
  obtain ⟨c,hc'⟩ := unit_ball hn hc _ ⟨0,hz⟩
    (fun x hx => by simpa using ht x hx 0 hz) ht
  refine ⟨fun x => c (f x), ?_⟩
  intro j
  have hδ : 0 ≤ 1-δ := by rw [δ_val]; norm_num
  apply lt_of_le_of_lt (diam_le_of_forall_dist_le (mul_nonneg hδ hd.le) _)
  · exact mul_lt_of_lt_one_left hd (by linarith [δ_pos])
  rintro x ⟨hx,hcx⟩ y ⟨hy,hcy⟩
  have hxy := hc' _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
    (hcx.trans hcy.symm)
  rw [he, div_le_iff₀ hd] at hxy
  exact hxy

lemma asymptotic : ∀ᶠ n : ℕ in atTop, (size n : ℝ) ≤ (1.16039:ℝ)^n := by
  let a := (1.16039:ℝ)
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < bC := by norm_num [bC]
  let C : ℝ := ((q:ℝ)+1)*10^40*a
  have hC : 0 < C := by unfold C; positivity
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show 0 ≤ bC/a by positivity) (show bC/a < 1 by norm_num [a,bC])
  have h' := h.eventually_lt_const (show 0 < 1/C by positivity)
  have hm : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [hm.eventually h'] with n hn
  have hf : (cap (n+1) : ℝ) ≤ 10^40*((n+1:ℕ):ℝ)^4*bC^(n+1) := Nat.floor_le (by positivity)
  have h₁ : (size n : ℝ) ≤ ((q:ℝ)+1)*(10^40*((n+1:ℕ):ℝ)^4*bC^(n+1)) := by
    rw [size, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  apply h₁.trans
  change ((n+1:ℕ):ℝ)^4 * (bC/a)^(n+1) < 1/C at hn
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hC] at hn
  rw [pow_succ a] at hn
  change _ ≤ a^n
  apply le_of_mul_le_mul_right _ ha
  unfold C at hn
  linarith only [hn]

end Grid
theorem borsuk (hc : ∀ n : ℕ, 10^50 ≤ n → UnitColor n) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (E n), Bornology.IsBounded S → 0 < diam S →
      ∃ (k : ℕ) (c : E n → Fin k), (k:ℝ) ≤ (1.16039:ℝ)^n ∧
        ∀ j, diam {x ∈ S | c x = j} < diam S := by
  filter_upwards [eventually_ge_atTop (10^50:ℕ), Grid.asymptotic] with n hn hsize
  intro S hb hd
  have hn' : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨c,he⟩ := Grid.arbitrary hn' (hc _ (hn.trans (Nat.le_succ _))) S hb hd
  exact ⟨Grid.size n, c, hsize, he⟩

#print axioms borsuk
end BU
