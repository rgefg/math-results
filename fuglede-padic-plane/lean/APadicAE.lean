import AActualPadic
import AAETile
import Mathlib.Tactic.Positivity
open Set MeasureTheory
namespace AIndependent.Fug
variable (p n : ℕ) [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "I" => ℤ_[p]
noncomputable def radius : ℝ := (p:ℝ)^(-(n:ℤ))

theorem small_kernel {x:P} (hx : ‖x‖ < radius p n) :
    ∃ z : I, (embedZ p) z = x ∧ (padicReduction p n) z = 0 := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hrad : radius p n ≤ 1 := by
    dsimp [radius]; rw [zpow_neg,zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  let z : I := ⟨x,(hx.le.trans hrad)⟩
  refine ⟨z,rfl,?_⟩
  change (PadicInt.toZModPow (p:=p) n) z=0
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hx.le

/-- The standard almost-everywhere tiling statement on the entire real-valued p-adic Haar probability class: valid more generally for every measure positive on nonempty opens. -/
theorem padic_plane_ae_tiling [MeasurableSpace (P × P)] (μ : Measure (P × P)) [μ.IsOpenPosMeasure]
    (A : Set (ZMod (p^n) × ZMod (p^n))) :
   AETile μ ((embedPair p) '' ((padicPair p n) ⁻¹' A)) ↔ Tile A := by
  let U : Set (P×P) := {d | ‖d.1‖ < radius p n ∧ ‖d.2‖ < radius p n}
  have hu : IsOpen U := (isOpen_lt (continuous_fst.norm) continuous_const).inter
                          (isOpen_lt (continuous_snd.norm) continuous_const)
  have positive : 0<radius p n := by
    change 0<(p:ℝ)^(-(n:ℤ));have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    exact zpow_pos hp _
  have hzero : (0:P×P)∈U := by simpa [U] using And.intro positive positive
  apply Iff.trans (ae_iff_exact_of_invariant μ _ U hu hzero ?_) (padic_plane_exact_tiling p n A)
  rintro ⟨d,e⟩ hd x
  obtain ⟨u,hu,ku⟩ := small_kernel p n hd.1
  obtain ⟨v,hv,kv⟩ := small_kernel p n hd.2
  let s : I×I := (u,v)
  have es : embedPair p s=(d,e) := Prod.ext hu hv
  have ks : padicPair p n s=0 := Prod.ext ku kv
  constructor
  · rintro ⟨a,ha,eq⟩
    refine ⟨a-s,?_,?_⟩
    · change padicPair p n (a-s)∈A;rw [map_sub,ks,sub_zero];exact ha
    · rw [map_sub,eq,es];abel
  · rintro ⟨a,ha,eq⟩
    refine ⟨a+s,?_,?_⟩
    · change padicPair p n (a+s)∈A;rw [map_add,ks,add_zero];exact ha
    · rw [map_add,eq,es]
#print axioms padic_plane_ae_tiling
#check padic_plane_ae_tiling
end AIndependent.Fug
