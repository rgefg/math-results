import BCWin
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {ι : Type} [Fintype ι]
  {x : ι → E n} (P : Proposal x) {e : ι → ι → Prop}
set_option maxHeartbeats 900000

def Good (x : ι → E n) (e : ι → ι → Prop) (S : Finset ι) :=
  ∀ i ∈ S, (1:ℝ)/(2*bC^n) ≤ (ga n).real (Wins x e S i)

abbrev Part := Option (Fin JCount)
abbrev Label := Fin JCount × Part

lemma Proposal.good_pieces (hn : 10^50 ≤ n)
    (hx : ∀ i, ‖x i‖ = 1)
    (he : ∀ i j, e i j → ⟪x i,x j⟫ ≤ δ)
    (X : Finset ι) (a : ℝ) (ha : 0 ≤ a)
    (hX : ∀ i ∈ X, a ≤ ⟪P.f,x i⟫ ∧ ⟪P.f,x i⟫ ≤ a+δ) :
    ∃ (tag : ι → Part) (S : Part → Finset ι),
      (∀ i ∈ X, i ∈ S (tag i)) ∧ ∀ l, Good x e (S l) := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  by_cases has : ∃ i ∈ X, ∃ j ∈ X, e i j
  · obtain ⟨i,hi,j,hj,hij⟩ := has
    obtain ⟨b,L,hb,hb'⟩ := layer_cap P.unit ha (hx i) (hx j) (he _ _ hij)
      (hX i hi).1 (hX j hj).1
    have hl (u) (hu : u ∈ X) : InLayer P.f b (x u) :=
      ⟨hx u,hb.trans (hX u hu).1,(hX u hu).2.trans hb'⟩
    let N := fun i => X.filter (e i)
    have hN (i j) : j ∈ N i ↔ j ∈ X ∧ e i j := Finset.mem_filter
    have hp : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have H (i : ι) : ∃ z : Part, (z = none → ¬(N i).Nonempty) ∧
        ∀ k, z = some k → P.Grouped b (N i) k := by
      by_cases h : (N i).Nonempty
      · obtain ⟨k,hk⟩ := P.group hp L (N i) h (fun j hj => hl _ ((hN _ _).mp hj).1)
        exact ⟨some k,by simp [hk]⟩
      · exact ⟨none,by simp [h]⟩
    choose c hc hc' using H
    let S := fun z => X.filter (fun i => c i = z)
    refine ⟨c,S,fun u hu => Finset.mem_filter.mpr ⟨hu,rfl⟩,?_⟩
    intro z
    have sS : S z ⊆ X := Finset.filter_subset _ _
    cases z with
    | none =>
      intro u hu
      apply win_iso
      intro v hv huv
      exact hc u (Finset.mem_filter.mp hu).2 ⟨v,(hN _ _).mpr ⟨sS hv,huv⟩⟩
    | some k =>
      have hg := P.group_low hp L X (S (some k)) sS hl he N hN k
        (fun u hu => hc' u k (Finset.mem_filter.mp hu).2)
      exact P.win hn he L (fun u hu => hl _ (sS hu)) hg
  · have h : Good x e X := fun i hi => win_iso x e X i
      (fun j hj hij => has ⟨i,hi,j,hj,hij⟩)
    exact ⟨fun _ => none,fun _ => X,fun _ hi => hi,fun _ => h⟩

lemma Proposal.layers (hn : 10^50 ≤ n) (hx : ∀ i, ‖x i‖ = 1)
    (he : ∀ i j, e i j → ⟪x i,x j⟫ ≤ δ) (P : Proposal x) :
    ∃ (c : ι → Label) (S : Label → Finset ι),
      (∀ i, i ∈ S (c i)) ∧ ∀ l, Good x e (S l) := by
  classical
  have aux (i : ι) := interval (P.nonneg i)
    ((real_inner_le_norm _ _).trans (by rw [P.unit,hx,one_mul]))
  choose tag htag using aux
  let X := fun (j : Fin JCount) => Finset.univ.filter (fun i => tag i = j)
  have hX (j : Fin JCount) (i : ι) (hi : i ∈ X j) :
      (j.val:ℝ)*δ ≤ ⟪P.f,x i⟫ ∧ ⟪P.f,x i⟫ ≤ j.val*δ+δ := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact htag i
  have h (j : Fin JCount) := P.good_pieces hn hx he (X j) (j.val * δ)
    (by unfold δ; positivity) (hX j)
  choose c S hS hG using h
  refine ⟨fun i => (tag i,c (tag i) i),fun l => S l.1 l.2,?_,fun l => hG l.1 l.2⟩
  exact fun i => hS (tag i) i (by simp [X])
end BU
