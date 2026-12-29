import SpAux
open Finset Real
open scoped Classical
noncomputable section
namespace SL
set_option maxHeartbeats 450000

private lemma sp_digits {k n : ℕ} (hn : 0<n) (v : Fin k → ℝ)
    (h : ∀ i, 0 ≤ v i) (hs : (∑ i, v i) ≤ 2*k) :
    ∃ a ∈ lists k (2*n^2), ∀ i,
      (a i:ℝ)/(2*n^2) ≤ v i ∧ v i ≤ ((a i:ℝ)+1)/(2*n^2) := by
  let r := 2*(n:ℝ)^2
  have hr : 0 < r := by unfold r; positivity
  let a := fun i => ⌊v i * r⌋₊
  have hl (i : Fin k) : (a i:ℝ) ≤ v i * r := Nat.floor_le (mul_nonneg (h i) hr.le)
  have hu (i : Fin k) : v i * r < (a i:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : (∑ i, a i) ≤ 2*k*(2*n^2) := by
    have h₁ : ((∑ i, a i : ℕ):ℝ) ≤ 2*k*(2*(n:ℝ)^2) := by
      rw [Nat.cast_sum]
      apply (sum_le_sum (fun i _ => hl i)).trans
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right hs hr.le
    exact_mod_cast h₁
  refine ⟨a,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hc⟩,fun i =>
    ⟨(div_le_iff₀ hr).mpr (hl i),(le_div_iff₀ hr).mpr (hu i).le⟩⟩
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  exact (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc

theorem digitBound : DigitBound := by
  intro k n hn _ s t hs ht hsum tsum
  obtain ⟨a,ha,h₁⟩ := sp_digits hn s hs (by linarith only [hsum,Nat.cast_nonneg (α:=ℝ) k])
  obtain ⟨b,hb,h₂⟩ := sp_digits hn (fun i => t i+s i+1) ht (by
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith only [hsum,tsum])
  have hstep (x : ℝ) : (x+1)/(2*(n:ℝ)^2) = x/(2*n^2) + (1/(n:ℝ)^2)/2 := by
    field_simp
    ring
  refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,fun i => (h₁ i).2,?_,?_,?_⟩
  · intro i
    change t i ≤ ((b i:ℝ)+1)/(2*n^2) - (a i:ℝ)/(2*n^2) - 1
    linarith only [(h₁ i).1,(h₂ i).2]
  · have hle (i : Fin k) : sr n (a i) ≤ s i+1/(n:ℝ)^2 := by
      unfold sr
      rw [hstep]
      linarith only [(h₁ i).1,show 0 ≤ 1/(n:ℝ)^2 by positivity]
    apply (sum_le_sum (fun i _ => hle i)).trans
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hsum]
  · have hle (i : Fin k) : tr n (a i) (b i) ≤ t i+1/(n:ℝ)^2 := by
      unfold tr
      rw [hstep]
      have hsa := (h₁ i).2
      rw [hstep] at hsa
      linarith only [hsa,(h₂ i).1]
    apply (sum_le_sum (fun i _ => hle i)).trans
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [tsum]
#print axioms digitBound
end SL
