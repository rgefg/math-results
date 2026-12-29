import MAFormal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
namespace GC.A
set_option maxHeartbeats 600000

def G (r : ℂ) (f : Seq) : Seq :=
  fun k => ∑ i ∈ Finset.range (k+1), f i * r^(k-i)

theorem G0 (r : ℂ) (f : Seq) : G r f 0 = f 0 := by simp [G]

theorem Gs (r : ℂ) (f : Seq) (k : ℕ) : G r f (k+1) = f (k+1) + r*G r f k := by
  unfold G
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h : k+1-i = k-i+1 := by have := Finset.mem_range.mp hi; omega
  rw [h,pow_succ];ring

theorem QG {t r s : ℂ} (hr : r+s = 2*t) (hs : r*s = 1) (f : Seq) :
    Q t (G r (G s f)) = f := by
  funext k
  rcases k with _|_|k
  · simp [Q,delay,G0]
  · simp only [Q,delay,Gs,G0,←hr]
    ring
  · simp only [Q,delay,←hr]
    rw [Gs r _ (k+1),Gs s _ (k+1)]
    have h : G s f (k+1) = G r (G s f) (k+1)-r*G r (G s f) k := by rw [Gs r _ k];ring
    rw [h]
    linear_combination -(G r (G s f) k) * hs

theorem twice {t : ℝ} {r s : ℂ} (hr : r+s = 2*t) (hs : r*s = 1) (m : ℕ) :
    G r (G s (fun k => (H m t 1 k : ℂ))) = (fun k => (H (m+1) t 1 k : ℂ)) := by
  apply injective (t:ℂ)
  rw [QG hr hs,Q_H]

theorem geo {r z a : ℂ} {f : Seq} (hf : HasSum (fun k : ℕ => f k * z^k) a)
    (hr : ‖r‖ = 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => G r f k * z^k) (a * (1-r*z)⁻¹) := by
  have hrz : ‖r*z‖ < 1 := by rw [norm_mul,hr,one_mul];exact hz
  have hg := hasSum_geometric_of_norm_lt_one hrz
  have hp := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable)
  rw [hf.tsum_eq,hg.tsum_eq] at hp
  apply hp.congr_fun
  intro k
  rw [G,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [mul_pow]
  calc
    _ = f i * r ^ (k-i) * (z ^ i * z ^ (k-i)) := by rw [←pow_add,h]
    _ = _ := by ring
end GC.A
