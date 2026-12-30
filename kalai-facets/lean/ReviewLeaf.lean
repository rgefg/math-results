import KMain

open KM Nat
noncomputable section
namespace Independent
set_option maxHeartbeats 800000

lemma pointwise {k l p : ℕ} (h : k+l+2 ≤ 3*p) :
    2 * ((k+1)*(l+1)) ≤ (4*p-k)*(4*p-l) := by
  have hk : k ≤ 4*p := by omega
  have hl : l ≤ 4*p := by omega
  zify [hk,hl] at h ⊢
  have hi : ((k:ℤ)+l+2)^2 ≤ (3*(p:ℤ))^2 := by gcongr
  nlinarith [sq_nonneg ((k:ℤ)-l), mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)]

lemma pair {k l p : ℕ} (h : k+l+2 ≤ 3*p) :
    2 * ((4*p).choose k * (4*p).choose l) ≤
      (4*p).choose (k+1) * (4*p).choose (l+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+1)*(l+1) by positivity)
  calc
    _ = (4*p).choose k * (4*p).choose l * (2*((k+1)*(l+1))) := by ring
    _ ≤ (4*p).choose k * (4*p).choose l * ((4*p-k)*(4*p-l)) :=
      Nat.mul_le_mul_left _ (pointwise h)
    _ = ((4*p).choose k * (4*p-k)) * ((4*p).choose l * (4*p-l)) := by ring
    _ = _ := by rw [←Nat.choose_succ_right_eq, ←Nat.choose_succ_right_eq]; ring

lemma gain (p j k l : ℕ) (hm : k+2*j≤l) (hs : k+l+1≤3*p) (hr : l≤2*p) :
    2^j * (4*p).choose k ≤ (4*p).choose l := by
  induction j generalizing k l with
  | zero =>
    simp only [pow_zero,one_mul]
    have h : k ≤ l := by omega
    clear hm hs
    induction l, h using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  | succ j ih =>
    cases l with
    | zero => omega
    | succ l =>
      have ht := ih (k+1) l (by omega) (by omega) (by omega)
      have hp := pair (k:=k) (l:=l) (p:=p) (by omega)
      apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show l ≤ 4*p by omega))
      calc
        _ = 2^j * (2 * ((4*p).choose k * (4*p).choose l)) := by ring
        _ ≤ 2^j * ((4*p).choose (k+1) * (4*p).choose (l+1)) := Nat.mul_le_mul_left _ hp
        _ = (4*p).choose (l+1) * (2^j * (4*p).choose (k+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem family (p : ℕ) [Fact p.Prime] :
    Polytope (met (Fin (4*p))) ∧ (facets (met (Fin (4*p)))).Finite ∧
    (facets (met (Fin (4*p)))).ncard ≤ 256*p^3 ∧
    ∀ (m : ℕ) (U : Fin m → Set (E (Fin (4*p)))),
       met (Fin (4*p)) ⊆ ⋃ i, U i →
       (∀ i, EMetric.diam (U i) < EMetric.diam (met (Fin (4*p)))) → 2^(p/2) ≤ m := by
  obtain ⟨hf,hb⟩ := bound_faces (Fin (4*p))
  refine ⟨isPoly _,hf,hb.trans (by rw [Fintype.card_fin]; exact le_of_eq (by ring)),?_⟩
  intro m U hu hd
  have hp := (Fact.out : p.Prime).pos
  have h := obstruction (p:=p) hp (Fintype.card_fin _) U hu (fun i => by
    have hU : Bornology.IsBounded (U i) :=
      Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_lt (hd i))
    exact ⟨hU,(ENNReal.toReal_lt_toReal hU.ediam_ne_top bounded.ediam_ne_top).mpr (hd i)⟩)
  rw [Fintype.card_fin] at h
  have hl := gain p (p/2) (p-1) (2*p-1) (by omega) (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_right (hl.trans h) (Nat.choose_pos (by omega))

lemma localIdentity {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : b ≤ a) (h₂ : c ≤ a) (h : a + b + c ≤ 2) : b^2 + c^2 ≤ 1 - (1-a)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hb, mul_le_mul_of_nonneg_right h₂ hc,
    mul_le_mul_of_nonneg_left h (hb.trans h₁)]

#print axioms localIdentity
#print axioms family
#check family
end Independent
