import BCCone
import BCSupport

open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {x : ι → E n} (P : Proposal x) {e : ι → ι → Prop}
set_option maxHeartbeats 700000
lemma Proposal.win (hn : 10^50 ≤ n)
    (he : ∀ i j, e i j → ⟪x i,x j⟫ ≤ δ)
    {a : ℝ} {S : Finset ι} (L : Layer P.f a) (hX : ∀ i ∈ S, InLayer P.f a (x i))
    (hl : P.Low a S e)
    (i : ι) (hi : i ∈ S) :
    (1:ℝ) / (2*bC^n) ≤ (ga n).real (Wins x e S i) := by
  classical
  let N := S.filter (fun j => e i j)
  by_cases iso : N.Nonempty
  · let V := fun (j : ι) (z : E n) => ⟪x j,shift P.R P.m z⟫
    obtain ⟨g,mg,_,hg,hg'⟩ := choose_max N iso V (fun j => mi measurable_const P.measurable)
    have hg₁ (z) := (Finset.mem_filter.mp (hg z)).1
    have hg₂ (z w) := hg' w _ (hg z)
    obtain ⟨iG,eG⟩ := P.average hX hl i hi g mg (fun z => Finset.mem_filter.mp (hg z))
    let u := push n a P.h P.f (x i)
    have hLip : LipschitzWith 10 (gap P a i g) :=
      P.maxlip i g (hX i hi).unit (fun z => (hX _ (hg₁ z)).unit) hg₂ _
    refine local_mass hn P.hR (sC • P.m + u) _ (wins_meas _ _ _ _) _ hLip iG eG ?_
      (P.cost u).1 ((P.cost u).2.trans (L.push_cost (hX i hi) P.h0 P.h1))
    intro z hz r hr j hj hij
    have hpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have gain := L.push_gain (hX i hi) (hX j hj) (he i j hij) hpos P.h0 P.h1
    have hm : ⟪x j,shift P.R P.m z⟫ ≤ ⟪x (g z),shift P.R P.m z⟫ :=
      hg' z j (Finset.mem_filter.mpr ⟨hj,hij⟩)
    rw [inner_sub_left] at gain
    unfold gap at hz
    rw [real_inner_smul_right,real_inner_smul_right]
    apply mul_lt_mul_of_pos_left _ hr
    rw [←add_assoc]
    change ⟪x j, shift P.R P.m z + u⟫ < ⟪x i, shift P.R P.m z + u⟫
    rw [inner_add_right,inner_add_right]
    unfold u
    unfold κ at hz gain
    linarith only [hz,hm,gain]
  · apply win_iso
    exact fun j hj hij => iso ⟨j,Finset.mem_filter.mpr ⟨hj,hij⟩⟩
#print axioms Proposal.win
end BU
