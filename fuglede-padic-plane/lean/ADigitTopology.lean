import ACharFibres
import APadicCharSeparation
import ACharToCircle
namespace AIndependent.Fug.Analysis
open Set MeasureTheory Topology
variable (p:ℕ) [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
private theorem homogeneous_close (n:ℕ) (x y:I) (h:dist x y < radius p n) :
  PadicInt.toZModPow n x=PadicInt.toZModPow n y := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa only [dist_eq_norm] using h.le
theorem res_open (n:ℕ) (S:Set (ZMod (p^n) × ZMod (p^n))) : IsOpen ((padicPair p n) ⁻¹' S) := by
  apply Metric.isOpen_iff.mpr; intro x hx
  refine ⟨radius p n,?_,?_⟩
  · exact zpow_pos (show (0:ℝ)<p by exact_mod_cast (Fact.out : Nat.Prime p).pos) _
  · intro y hy
    have h : padicPair p n y=padicPair p n x:= Prod.ext
      (homogeneous_close p n _ _ ((le_max_left _ _).trans_lt (show max (dist y.1 x.1) (dist y.2 x.2) < _ from hy)))
      (homogeneous_close p n _ _ ((le_max_right _ _).trans_lt (show max (dist y.1 x.1) (dist y.2 x.2) < _ from hy)))
    change padicPair p n y∈S;rw [h];exact hx
theorem source_onto (n:ℕ) : Function.Surjective (padicPair p n) := by
  rintro ⟨a,b⟩;obtain ⟨x,hx⟩:=reduction_onto p n a;obtain ⟨y,hy⟩:=reduction_onto p n b
  exact ⟨(x,y),Prod.ext hx hy⟩
theorem exists_kernel_lift (n:ℕ) : ∃ φ: Char (padicPair p n).ker→ Char (I×I),
  ∀ τ,res (φ τ) (padicPair p n).ker=τ := by
  classical
  have op : IsOpen ((padicPair p n).ker:Set (I×I)) := res_open p n {0}
  choose φ h using (actual_char_extension (padicPair p n).ker op)
  exact ⟨φ,fun a => Subtype.ext (ContinuousMap.ext (h a))⟩
#print axioms exists_kernel_lift
end AIndependent.Fug.Analysis
