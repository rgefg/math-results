import ACompactCharacters
import APadicAE
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import AHaarCharBasis
import Mathlib.NumberTheory.Padics.ProperSpace
namespace AIndependent.Fug.Analysis
open Set MeasureTheory
open scoped ENNReal
variable (p : ℕ) [Fact p.Prime]
local notation "I" => ℤ_[p]
local instance : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
private theorem res_close (n:ℕ) (x y:I) (h : dist x y < radius p n) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa only [dist_eq_norm] using h.le
private noncomputable def digitChar (n:ℕ) : Char I := by
  refine ⟨⟨fun x => ZMod.stdAddChar (PadicInt.toZModPow n x),?_⟩,?_,?_⟩
  · apply Metric.continuous_iff.mpr
    intro a ε hε
    refine ⟨radius p n,?_,?_⟩
    · have hP : (0:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
      exact zpow_pos hP _
    · intro b h
      simpa only [res_close p n b a h,dist_self] using hε
  · intro x y; simp [AddChar.map_add_eq_mul]
  · intro x; exact Circle.norm_coe _
theorem int_separates (x y:I) (h:x≠y) : ∃ c:Char I, c.val x ≠ c.val y := by
  classical
  obtain ⟨n,hn⟩ : ∃ n:ℕ, PadicInt.toZModPow n x ≠ PadicInt.toZModPow n y := by
    by_contra! h1; exact h (PadicInt.ext_of_toZModPow.mp h1)
  refine ⟨digitChar p n,?_⟩
  change ZMod.stdAddChar (PadicInt.toZModPow n x) ≠ ZMod.stdAddChar (PadicInt.toZModPow n y)
  exact fun e => hn (ZMod.injective_stdAddChar e)
def onFst {G K : Type*} [TopologicalSpace G] [TopologicalSpace K] [AddCommGroup G] [AddCommGroup K] (χ:Char G) : Char (G×K) :=
 ⟨⟨fun z => χ.val z.1,χ.val.continuous.comp continuous_fst⟩,fun x y => χ.prop.1 x.1 y.1,fun x => χ.prop.2 x.1⟩
def onSnd {G K : Type*} [TopologicalSpace G] [TopologicalSpace K] [AddCommGroup G] [AddCommGroup K] (χ:Char K) : Char (G×K) :=
 ⟨⟨fun z => χ.val z.2,χ.val.continuous.comp continuous_snd⟩,fun x y => χ.prop.1 x.2 y.2,fun x => χ.prop.2 x.2⟩
theorem pair_separates (x y:I×I) (h:x≠y) : ∃ c:Char (I×I), c.val x ≠ c.val y := by
  by_cases e:x.1=y.1
  · obtain ⟨c,hc⟩ := int_separates p x.2 y.2 (fun s => h (Prod.ext e s));exact ⟨onSnd c,hc⟩
  · obtain ⟨c,hc⟩ := int_separates p x.1 y.1 e;exact ⟨onFst c,hc⟩
theorem padic_int_pair_l2_total [MeasurableSpace (I×I)] [BorelSpace (I×I)]
    (μ:Measure (I×I)) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    (Submodule.span ℂ (Set.range (toL2 μ))).topologicalClosure = ⊤ :=
  l2_total μ (pair_separates p)
theorem padic_int_pair_l2_basis [MeasurableSpace (I×I)] [BorelSpace (I×I)]
    (μ:Measure (I×I)) [IsProbabilityMeasure μ] [μ.WeaklyRegular] [μ.IsAddLeftInvariant] :
    ∃ B : HilbertBasis (Char (I×I)) ℂ (Lp ℂ 2 μ), (⇑B) = toL2 μ :=
  complete_basis_as_characters μ (pair_separates p)
#print axioms padic_int_pair_l2_basis
#print axioms padic_int_pair_l2_total
end AIndependent.Fug.Analysis
