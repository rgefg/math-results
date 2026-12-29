import BCBase
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxC

theorem simultaneous {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    {p : ℝ} (hp : ∀ i, p ≤ μ.real (A i))
    {k : ℕ} (h : (Fintype.card ι : ℝ) * exp (-(k:ℝ) * p) < 1) :
    ∃ z : Fin k → Ω, ∀ i, ∃ j, z j ∈ A i := by
  classical
  let M : Measure (Fin k → Ω) := Measure.pi (fun _ => μ)
  haveI : IsProbabilityMeasure M := by unfold M; infer_instance
  let bad (i : ι) := Set.pi Set.univ (fun _ : Fin k => (A i)ᶜ)
  have hbad (i : ι) : M.real (bad i) ≤ exp (-(k:ℝ) * p) := by
    have e : M.real (bad i) = (μ.real (A i)ᶜ)^k := by
      simp [M,bad,measureReal_def,Measure.pi_pi,ENNReal.toReal_pow]
    rw [e,show -(k:ℝ)*p=(k:ℝ)*(-p) by ring,exp_nat_mul]
    apply pow_le_pow_left₀ measureReal_nonneg
    rw [measureReal_compl (hm i),show μ.real Set.univ = 1 by simp]
    linarith [add_one_le_exp (-p),hp i]
  have hu : M.real (⋃ i, bad i) < 1 := by
    apply lt_of_le_of_lt (measureReal_iUnion_fintype_le bad)
    apply lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hbad i))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  by_contra! hn
  have hu' : (⋃ i, bad i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,hi⟩ := hn z
    exact Set.mem_iUnion.mpr ⟨i,fun j _ => hi j⟩
  rw [hu',show M.real Set.univ = 1 by simp] at hu
  exact lt_irrefl _ hu

theorem num_bound {n k l : ℕ} (hn : 1 ≤ n) (hl : l ≤ (10^40 * n^3)^n)
    (hk : 1000 * (n:ℝ)^2 * bC^n ≤ k) :
    (l:ℝ) * exp (-(k:ℝ) * (1/(2*bC^n))) < 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (l:ℝ) ≤ ((10:ℝ)^40 * n^3)^n := by exact_mod_cast hl
  have h10 : (10:ℝ) ≤ exp 10 := by linarith [add_one_le_exp 10]
  have hn2 : (n:ℝ) ≤ exp (n:ℝ) := by linarith [add_one_le_exp n]
  have h₁ : (l:ℝ) ≤ (exp 10 ^ 40 * exp n ^ 3) ^ n := by
    apply hl'.trans
    gcongr
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul] at h₁
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
  rw [← exp_add,Real.exp_lt_one_iff]
  have hb : 0 < bC^n := pow_pos (by norm_num [bC]) _
  have h₂ : (500:ℝ) * n^2 ≤ k * (1/(2*bC^n)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith
  norm_num at h₂ ⊢
  nlinarith
#print axioms simultaneous
#print axioms num_bound
end BU.AuxC
