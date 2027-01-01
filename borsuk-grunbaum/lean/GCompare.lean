import GLower
open Filter Metric
namespace G3

def PartitionBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
    Bornology.IsBounded S → 0 < diam S →
    ∃ (k : ℕ) (c : EuclideanSpace ℝ (Fin n) → Fin k), (k:ℝ) ≤ (1.16039:ℝ)^n ∧
      ∀ j, diam {x ∈ S | c x = j} < diam S

def ExponentialGap : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ∃ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
      (k:ℝ) ≤ (1.16039:ℝ)^n ∧
      (∀ T : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded T → 0 < diam T →
        ∃ c : EuclideanSpace ℝ (Fin n) → Fin k, ∀ j, diam {x ∈ T | c x = j} < diam T) ∧
      S.Finite ∧ diam S = 1 ∧
      ∀ (m : ℕ) (Y : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2) →
        (1.160434:ℝ)^n < (m:ℝ) ∧ (1.000037:ℝ)^n * (k:ℝ) < (m:ℝ)

lemma compare (h : PartitionBound) : ExponentialGap := by
  unfold PartitionBound at h
  unfold ExponentialGap
  filter_upwards [h, covering_lower] with n hn hL
  obtain ⟨S,hS,hD,hY⟩ := hL
  let k := ⌊(1.16039:ℝ)^n⌋₊
  have hk : (k : ℝ) ≤ (1.16039:ℝ)^n := Nat.floor_le (by positivity)
  refine ⟨k,S,hk,?_,hS,hD,?_⟩
  · intro T hb hd
    obtain ⟨l,c,hl,hc⟩ := hn T hb hd
    have hlk : l ≤ k := Nat.le_floor hl
    refine ⟨fun x => Fin.castLE hlk (c x), fun j => ?_⟩
    by_cases hej : ∃ i, Fin.castLE hlk i = j
    · obtain ⟨i,rfl⟩ := hej
      have heq : {x ∈ T | (fun y => Fin.castLE hlk (c y)) x = Fin.castLE hlk i} =
          {x ∈ T | c x = i} := by
        ext x
        exact and_congr_right fun _ => ⟨fun he => Fin.ext (congrArg (fun j : Fin k => j.val) he), congrArg _⟩
      rw [heq]
      exact hc i
    · have heq : {x ∈ T | (fun y => Fin.castLE hlk (c y)) x = j} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ => hej ⟨c x,hx.2⟩)
      rw [heq,diam_empty]
      exact hd
  · intro m Y hy
    have hm := hY m Y hy
    refine ⟨hm, lt_of_le_of_lt ?_ hm⟩
    calc
      (1.000037:ℝ)^n * (k:ℝ) ≤ (1.000037:ℝ)^n * 1.16039^n :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (1.160434:ℝ)^n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
#print axioms compare
end G3
