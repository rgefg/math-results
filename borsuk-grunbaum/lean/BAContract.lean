import BAHalf
import BASemi
noncomputable section
open Filter MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU.AuxP
variable {n : ℕ} [IsProbabilityMeasure (ga n)] {f : E n → E n}

theorem rho4 : (ρ^2)^2 = 1/2 := by rw [rho_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
theorem rho2pos : 0 < ρ^2 := pow_pos (by linarith [rho_bounds.1]) _
theorem rhole : ρ^2 ≤ 1 := by nlinarith [rho_bounds.1,rho_bounds.2]

theorem heat_energy (h : Law n) (hl : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (hz : (∫ x, f x ∂ga n) = 0) :
    pair (ga n) f (heat ρ f) ≤ ρ^2 * pair (ga n) f f := by
  have hp := lip_mem h (heat_lip h rhole hl)
  have hc := pair_cauchy (lip_mem h hl) hp (ρ^2) 1
  rw [heat_norm h rhole hl,rho4] at hc
  have h2 := heat_half h rho4 rho2pos.le hl he hz
  apply le_of_mul_le_mul_left _ rho2pos
  rw [← mul_assoc,← sq,rho4]
  linarith

theorem heat_energy_sq (h : Law n) (hl : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (hz : (∫ x, f x ∂ga n) = 0) :
    pair (ga n) (heat ρ f) (heat ρ f) ≤ ρ^2 * pair (ga n) f (heat ρ f) := by
  have hs := Real.sq_sqrt (show 0 ≤ ρ by linarith [rho_bounds.1])
  have ha : (√ρ)^2 ≤ 1 := by linarith [rho_bounds.2]
  have hk := heat_energy h (heat_lip h ha hl) (heat_even h _ hl he)
    ((heat_mean h ha (lip_mem h hl)).trans hz)
  rw [heat_norm h ha hl,hs] at hk
  have ht := heat_sq h ha hl
  rw [hs] at ht
  rw [← ht,heat_norm h ha (heat_lip h ha hl),hs,ht]
  exact hk

def correction (f : E n → E n) := s • f - β • heat ρ f

theorem correction_bound (h : Law n) (hl : LipschitzWith 1 f) (he : ∀ x, f (-x) = f x)
    (hz : (∫ x, f x ∂ga n) = 0) :
    pair (ga n) (correction f) (correction f) ≤ (β*ρ^2-s)^2 * pair (ga n) f f := by
  have hc := heat_energy h hl he hz
  have hd := heat_energy_sq h hl he hz
  have hn : 0 ≤ β^2*ρ^2-2*s*β := by
    unfold β s
    nlinarith [rho_bounds.1]
  unfold correction
  rw [pair_lin (lip_mem h hl) (lip_mem h (heat_lip h rhole hl))]
  linear_combination (β^2*ρ^2-2*s*β)*hc + β^2*hd
#print axioms correction_bound
end BU.AuxP
