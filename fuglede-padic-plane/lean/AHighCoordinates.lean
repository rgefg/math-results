import AGeneralReverse
import ATwoDirections
open Set MeasureTheory Topology TopologicalSpace UniversalFuglede Function
namespace AIndependent.Fug.Analysis
noncomputable section
variable (p:ℕ) [Fact p.Prime] (d:ℕ)
local notation "I" => ℤ_[p]
local notation "P" => ℚ_[p]
def coordinatesIn : (Fin d → I) →+ (Fin d → P) where
 toFun x i := (x i:P)
 map_zero' := rfl
 map_add' _ _ :=rfl
theorem coord_embedding : IsOpenEmbedding (coordinatesIn p d) := by
 have un:IsOpen {x:P | ‖x‖≤1} := by
   simpa [Metric.closedBall,dist_zero_right] using (IsUltrametricDist.isOpen_closedBall (0:P) (one_ne_zero: (1:ℝ) ≠ 0))
 let single := un.isOpenEmbedding_subtypeVal
 apply IsOpenEmbedding.of_continuous_injective_isOpenMap
 · exact continuous_pi (fun i=>single.continuous.comp (continuous_apply i))
 · intro x y h;funext i;exact Subtype.ext (congrFun h i)
 · change IsOpenMap (Pi.map (fun _ : Fin d=> (Subtype.val:I→P)))
   apply IsOpenMap.piMap (fun _=>single.isOpenMap)
   simp
theorem coord_separates (x y:Fin d→I) (h:x≠y) : ∃ c:Char (Fin d→I),c.val x≠c.val y := by
 classical
 obtain ⟨i,ne⟩ : ∃ i,x i≠y i := by by_contra! h';exact h (funext h')
 obtain ⟨c,hc⟩:=int_separates p _ _ ne
 exact ⟨⟨⟨fun z=>c.val (z i),c.val.continuous.comp (continuous_apply i)⟩,fun a b=>c.prop.1 (a i) (b i),fun a=>c.prop.2 (a i)⟩,hc⟩
def firstPair (i j:Fin d) : (Fin d→ I) →+ (I×I) where
 toFun x := (x i,x j)
 map_zero' := rfl
 map_add' _ _:=rfl
theorem firstPair_on (i j:Fin d) (h:i≠j) : Surjective (firstPair p d i j) := by
 rintro ⟨u,v⟩
 refine ⟨fun k=>if k=i then u else v,?_⟩
 change ((if i=i then u else v),(if j=i then u else v))=(u,v)
 simp [h.symm]
variable {d}
def highR (q n:ℕ) (eq:q=p^n) (i j:Fin d) := (aligned p q n eq).comp (firstPair p d i j)
theorem highR_open (q n:ℕ) (eq:q=p^n) (i j:Fin d) (A:Set (ZMod q×ZMod q)) : IsOpen ((highR p q n eq i j) ⁻¹' A) := by
 have C : Continuous (fun x:Fin d→I => (x i,x j)) := (continuous_apply i).prodMk (continuous_apply j)
 exact (aligned_open p q n eq A).preimage C
theorem highR_on (q n:ℕ) (eq:q=p^n) (i j:Fin d) (h:i≠j) : Surjective (highR p q n eq i j) := (aligned_onto p q n eq).comp (firstPair_on p d i j h)
#print axioms coord_embedding
#print axioms coord_separates
#print axioms highR_on
end
end AIndependent.Fug.Analysis
