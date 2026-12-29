import DPCurve
open Real Filter Topology
noncomputable section
namespace MM.DP
open MC MC.Curve
set_option maxHeartbeats 1600000
variable {v I : ℕ → ℝ} {d t s A η : ℝ} {N l : ℕ}

theorem rigidity (h : Curve v I d t) (hs : 0<s)
    (hs' : t ≤ s/4) (hl : (l:ℝ)*d=t) (hn : 8 ≤ (N:ℝ)*t*s^2)
    (hN : 1 ≤ N*t)
    (ha : 1/7 ≤ A) (he : 0<η) (he' : η≤1/10) (ht : t ≤ η^2/1000)
    (hpay : U s - s - η^2/1000 ≤ pay s A t)
    (hc : ∀ r ≤ N, v (r*l) ≤ s-2*t → A-5*t ≤ I (r*l))
    (hi : ∀ r ≤ N, v (r*l) ≤ U s+η/2 → η-5*t ≤ I (r*l)) : False := by
  obtain ⟨k,hv,hJ,hp⟩ := near h hl hs hs' hn ha hc
  have h₀ : t ≤ η/100 := by nlinarith
  let r := ⌊η/4/t⌋₊
  let j := r*l
  have he₁ : (r:ℝ)*t ≤ η/4 := (le_div_iff₀ h.tp).mp (Nat.floor_le (by have := h.tp; positivity))
  have he₂ : η/8 ≤ (r:ℝ)*t := by
    have hle := (div_lt_iff₀ h.tp).mp (Nat.lt_floor_add_one (η/4/t))
    change η/4 < (r+1:ℝ)*t at hle
    linarith
  have hr : r ≤ N := by
    have : (r:ℝ) ≤ N := le_of_mul_le_mul_right (by linarith) h.tp
    exact_mod_cast this
  have hj : (j:ℝ)*d = (r:ℝ)*t := by rw [show j=r*l from rfl,Nat.cast_mul,mul_assoc,hl]
  have hjk : j ≤ k := by
    have : (j:ℝ) ≤ k := le_of_mul_le_mul_right (by linarith [h.Jtop k]) h.dp
    exact_mod_cast this
  have hvj : U s+η/2 < v j := by
    by_contra! hy
    have hle : η-5*t ≤ I j := hi _ hr hy
    linarith [h.I_bound j]
  have ht₀ := h.energy' k
  have hgap := h.gap_plain k
  have hl₁ : U s - s - η^2/1000 ≤ v k*exp (J v d k)-v k := hpay.trans hp
  have hu : v k*exp (J v d k) ≤ U s + η/4 := by
    unfold U at *
    nlinarith only [hl₁,ht₀,hgap,ht,he,he']
  have hb := h.gap_early hjk (show 0≤η/4 by positivity) (by linarith)
    (by unfold U at hvj;linarith)
  rw [hj] at hb
  unfold U at *
  nlinarith only [mul_le_mul_of_nonneg_right he₂ he.le,hv,hl₁,hb,ht₀,ht,he]
end MM.DP
