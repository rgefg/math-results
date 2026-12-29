import MAConv
noncomputable section
namespace GC
open Complex
namespace A
theorem roots (t : ℝ) (ht : |t| ≤ 1) :
    ∃ r s : ℂ, r+s = 2*t ∧ r*s=1 ∧ ‖r‖=1 ∧ ‖s‖=1 := by
  let v := Real.sqrt (1-t^2)
  have hsq : v^2 = 1-t^2 :=
    Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  have hc : (v:ℂ)^2 = 1-(t:ℂ)^2 := by exact_mod_cast hsq
  refine ⟨t+v*I,t-v*I,by ring,?_,?_,?_⟩
  · rw [show ((t:ℂ)+v*I)*(t-v*I) = (t:ℂ)^2 - (v:ℂ)^2*I^2 by ring,I_sq,hc];ring
  all_goals
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    nlinarith

theorem factor {r s : ℂ} {t : ℝ} (ha : r+s = 2*t) (hb : r*s = 1) (z : ℂ) :
    PB.quad t z = (1-s*z)*(1-r*z) := by
  unfold PB.quad
  rw [←ha]
  linear_combination -(z^2)*hb

theorem zero_seq (t : ℝ) :
    (fun k => (H 0 t 1 k : ℂ)) = (fun k => if k = 0 then 1 else 0) := by
  apply unique (Rzero 0 t)
  · funext k
    rcases k with _|_|k
    all_goals simp [R,delay]
  · simp [Hz]

theorem all_m (m : ℕ) (t : ℝ) (ht : |t| ≤ 1) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (H m t 1 k : ℂ) * z^k) ((PB.quad t z ^ m)⁻¹) := by
  induction m with
  | zero =>
    rw [pow_zero,inv_one]
    apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
    intro k
    have h : (H 0 t 1 k : ℂ) = if k=0 then 1 else 0 := congrFun (zero_seq t) k
    rw [h]
    split_ifs with h₀ <;> simp [*]
  | succ m ih =>
    obtain ⟨r,s,ha,hb,hr,hs⟩ := roots t ht
    have h := geo (f:=G s (fun k => (H m t 1 k : ℂ)))
      (geo (f:=fun k => (H m t 1 k : ℂ)) ih hs hz) hr hz
    rw [twice ha hb] at h
    rw [pow_succ,mul_inv,show (PB.quad t z)⁻¹=(1-s*z)⁻¹*(1-r*z)⁻¹ by
      rw [factor ha hb,mul_inv],←mul_assoc]
    exact h
end A

theorem generating (m : ℕ) (_hm : 0 < m) (t : ℝ) (ht : |t|≤1) (z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun k : ℕ => (H m t 1 k : ℂ)*z^k) ((PB.quad t z ^ m)⁻¹) :=
  A.all_m m t ht z hz

#print axioms generating
end GC
