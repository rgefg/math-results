import SLBase
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Real Topology
noncomputable section
namespace SL

def amp (v : ℕ → ℝ) (n : ℕ) := √(n:ℝ) * v n ^ (1/(n:ℝ))

def reduce (v : ℕ → ℝ) (d : ℕ → ℝ) (n : ℕ) := √(n:ℝ) * (d n * v n) ^ (1/(n:ℝ))

lemma scaled_div (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => ((m/n:ℕ):ℝ) / m) atTop (𝓝 (1 / (n:ℝ))) := by
  have h : Tendsto (fun m : ℕ => 1 / (n:ℝ) - 1 / (m:ℝ)) atTop
      (𝓝 (1 / (n:ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (n:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hle : (m:ℝ) ≤ (m/n:ℕ) * (n:ℝ) + n := by
      exact_mod_cast (show m ≤ m/n * n + n by
        have a := Nat.div_add_mod m n
        rw [Nat.mul_comm] at a
        have b := Nat.mod_lt m hn
        omega)
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hle : ((m/n:ℕ):ℝ) * n ≤ (m:ℝ) := by exact_mod_cast Nat.div_mul_le_self m n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma root_factor (C : ℝ) (hC : 0 < C) :
    Tendsto (fun m : ℕ => (C * m) ^ (1 / (m:ℝ))) atTop (𝓝 1) := by
  have hc : Tendsto (fun m : ℕ => C ^ (1 / (m:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl hC.ne')
  have hm : Tendsto (fun m : ℕ => (m:ℝ) ^ (1 / (m:ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  simpa [Real.mul_rpow hC.le (Nat.cast_nonneg (α := ℝ) _)] using hc.mul hm

def majorant (a : ℝ) (n m : ℕ) : ℝ :=
    √(((↑(m / n : ℕ) : ℝ) / m)⁻¹) * a ^ ((↑(m / n : ℕ) : ℝ) / m) *
    ((4 * (m:ℝ)) ^ (1 / (m:ℝ))) ^ n

lemma majorant_limit (a : ℝ) (n : ℕ) (hn : 0 < n) :
    Tendsto (majorant a n) atTop (𝓝 (√(n:ℝ) * a ^ (1 / (n:ℝ)))) := by
  have h := scaled_div n hn
  have hp := (tendsto_const_nhds (x := a)).rpow h (Or.inr (by positivity))
  have hs := (h.inv₀ (by positivity)).sqrt
  have hi : (1 / (n:ℝ))⁻¹ = (n:ℝ) := by simp
  simpa only [hi, one_pow, mul_one] using (hs.mul hp).mul ((root_factor 4 (by norm_num)).pow n)

lemma majorant_bound (a : ℝ) (ha : 0 ≤ a) (v : ℕ → ℝ) (m n : ℕ)
    (hn : 0 < n) (hm : n ≤ m) (hv : 0 ≤ v m)
    (h : (√(↑(m / n : ℕ) : ℝ))^m * v m ≤
          a^(m/n) * (4*√(↑(m / n : ℕ) : ℝ))^(m%n)) :
    amp v m ≤ majorant a n m := by
  have hk : 0 < m / n := Nat.div_pos hm hn
  have hm0 : 0 < m := hn.trans_le hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  have hkm : (↑(m / n : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m n
  have hs : √(↑(m / n : ℕ) : ℝ) ≤ (m:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hkm.trans (by nlinarith)⟩
  have h' : (√(↑(m / n : ℕ) : ℝ))^m * v m ≤ a^(m/n) * (4*(m:ℝ))^n := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs
      (show (0:ℝ) ≤ 4 by norm_num)) (m % n)).trans ?_
    exact pow_le_pow_right₀ (by linarith) (Nat.mod_lt m hn).le
  have hi := Real.rpow_le_rpow (by positivity) h' (show (0:ℝ) ≤ 1 / (m:ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) hv, Real.mul_rpow (by positivity) (by positivity),
    one_div, Real.pow_rpow_inv_natCast (by positivity) hm0.ne',
    ← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul (show (0:ℝ) ≤ 4*m by positivity) n,
    mul_comm (n:ℝ), Real.rpow_mul_natCast (by positivity)] at hi
  unfold amp majorant
  rw [inv_div, Real.sqrt_div (by positivity), one_div, div_eq_mul_inv]
  have hc : 0 < √(↑(m / n : ℕ) : ℝ) := by positivity
  calc
    _ = √(m:ℝ) * (√(↑(m / n : ℕ) : ℝ))⁻¹ *
        (√(↑(m / n : ℕ) : ℝ) * v m ^ (m:ℝ)⁻¹) := by
      rw [mul_assoc, ← mul_assoc _ _ (v m ^ (m:ℝ)⁻¹), inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ _ := by
      simp only [div_eq_mul_inv, one_mul]
      apply le_of_le_of_eq (mul_le_mul_of_nonneg_left hi
        (show 0 ≤ √(m:ℝ) * (√(↑(m / n : ℕ) : ℝ))⁻¹ by positivity))
      ring

theorem amp_limit (v d : ℕ → ℝ) (hv : ∀ m, 0 < m → 0 ≤ v m)
    (hd : ∀ m, 0 < m → 0 < d m)
    (hd1 : Tendsto (fun m : ℕ => (d m) ^ (1 / (m:ℝ))) atTop (𝓝 1))
    (h : ∀ n k j : ℕ, 0 < n → 0 < k → j < n →
      (√(k:ℝ))^(k*n+j) * v (k*n+j) ≤ (d n * v n)^k * (4*√(k:ℝ))^j) :
    ∃ r : ℝ, Tendsto (amp v) atTop (𝓝 r) := by
  let S := (reduce v d) '' (Set.Ioi 0)
  have hs : S.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact mul_nonneg (sqrt_nonneg _) (Real.rpow_nonneg (mul_nonneg (hd n hn).le (hv n hn)) _)
  refine ⟨sInf S, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    have hu : Tendsto (fun m : ℕ => a * (d m) ^ (1 / (m:ℝ))) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).mul hd1
    filter_upwards [hu.eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with m hl hm
    have ht : sInf S ≤ reduce v d m := csInf_le hb ⟨m, hm, rfl⟩
    have he : reduce v d m = amp v m * (d m) ^ (1 / (m:ℝ)) := by
      unfold reduce amp
      rw [Real.mul_rpow (hd m hm).le (hv m hm)]
      ring
    rw [he] at ht
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hl ht) (Real.rpow_nonneg (hd m hm).le _)
  · intro a ha
    obtain ⟨_, ⟨n, hn, rfl⟩, hl⟩ := exists_lt_of_csInf_lt hs ha
    have hn' : 0 < n := hn
    have hu := majorant_limit (d n * v n) n hn'
    filter_upwards [hu.eventually (gt_mem_nhds hl), eventually_ge_atTop n] with m hm hnm
    refine lt_of_le_of_lt (majorant_bound _ (mul_nonneg (hd n hn).le (hv n hn))
      v m n hn hnm (hv _ (hn'.trans_le hnm)) ?_) hm
    have ht := h n (m/n) (m%n) hn' (Nat.div_pos hnm hn') (Nat.mod_lt m hn')
    rwa [Nat.mul_comm, Nat.div_add_mod] at ht
end SL
