import Bridge
open Filter Metric
noncomputable section
namespace Independent
open G3

def permInv {n : ℕ} (S : Set (Ambient n)) : Prop :=
  ∀ x ∈ S, ∀ σ : Equiv.Perm (Fin n), ∃ y ∈ S, ∀ i, y i = x (σ i)

lemma symmetric_layer {n : ℕ} (i : Bucket n) : permInv (layer i) := by
  rintro _ ⟨u,hu,rfl⟩ σ
  have h : bucket (u ∘ σ) = i := by
    rw [← eq_bucket (i:=i) (u:=u) hu]
    apply Fin.ext
    exact Equiv.sum_comp σ (fun j => (num (u j))^2)
  exact ⟨point (u ∘ σ),⟨u ∘ σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩,fun _ => rfl⟩

theorem symmetric_hard (h : ExponentialGap) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Ambient n), S.Finite ∧ permInv S ∧ 0 < diam S ∧
      (∀ x ∈ S, ∀ i, x i ∈ ({0,1.608405,3.643568} : Set ℝ)) ∧
      IsLeast {k | parts S k} (bPoint S) ∧
      ∀ m : ℕ, ∀ Y : Fin m → Ambient n, S ⊆ ⋃ j, closedBall (Y j) (diam S / 2) →
        (1.000037:ℝ)^n * bPoint S < m := by
  unfold ExponentialGap at h
  filter_upwards [h,large] with n H hL
  obtain ⟨k,_,hk,hc,_⟩ := H
  obtain ⟨i,hi⟩ := exists_heavy n hL
  have hd := nontriv grid hi
  have hbk : parts (layer i) k := hc _ (finite i).isBounded hd
  have hmin : IsLeast {j | parts (layer i) j} (bPoint (layer i)) :=
    ⟨Nat.sInf_mem ⟨k,hbk⟩,fun _ hx => Nat.sInf_le hx⟩
  refine ⟨layer i,finite i,symmetric_layer i,hd,?_,hmin,?_⟩
  · rintro _ ⟨u,_,rfl⟩ j
    change val (u j) ∈ _
    generalize u j = t
    fin_cases t <;> simp [val,mid,top]
  · intro m Y hy
    have hcov : Cover (layer i) Y := by
      intro x hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hy hx)
      exact ⟨j,mem_closedBall.mp hj⟩
    have hh := hi.trans_le (charge grid i hcov)
    have hp : (bPoint (layer i) : ℝ) ≤ k := Nat.cast_le.mpr (hmin.2 hbk)
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (hp.trans hk) (by positivity)).trans ?_) hh
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [rb]) _
#print axioms symmetric_hard
end Independent
