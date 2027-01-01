import BUExpect
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace BU
variable {n : ℕ} {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

lemma joint_meas {f : ι → Ω → E n} (hf : ∀ i, Measurable (f i))
    {g : Ω → ι} (hg : Measurable g) :
    Measurable (fun z : Ω × Ω => f (g z.1) z.2) := by
  intro s hs
  have h : (fun z : Ω × Ω => f (g z.1) z.2) ⁻¹' s =
      ⋃ i, (g ⁻¹' {i}) ×ˢ ((f i) ⁻¹' s) := by
    ext z
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    (hg (measurableSet_singleton i)).prod (hf i hs)

lemma choose_max (S : Finset ι) (h : S.Nonempty) (V : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (V i)) :
    ∃ g : Ω → ι, Measurable g ∧ Measurable (fun z => V (g z) z) ∧
      (∀ z, g z ∈ S) ∧ ∀ z, ∀ i ∈ S, V i z ≤ V (g z) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert i S _ ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨g,mg,mv,hg,hg'⟩ := ih hS
      let p (z : Ω) := V (g z) z ≤ V i z
      have mp : MeasurableSet {z | p z} := measurableSet_le mv (hm i)
      refine ⟨fun z => if p z then i else g z, Measurable.ite mp measurable_const mg, ?_, ?_, ?_⟩
      · have m : Measurable (fun z => if p z then V i z else V (g z) z) := Measurable.ite mp (hm i) mv
        convert m using 1
        funext z
        by_cases hz : p z <;> simp [hz]
      · intro z
        by_cases hz : p z <;> simp [hz,hg]
      · intro z j hj
        dsimp only
        rcases Finset.mem_insert.mp hj with rfl | hin
        · split
          · exact le_rfl
          · exact le_of_not_ge ‹¬p z›
        · split
          · exact (hg' z j hin).trans ‹p z›
          · exact hg' z j hin
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => i,measurable_const,hm i,by simp,by simp⟩

def Low (S : Finset ι) (e : ι → ι → Prop) (v : ι → E n) (μ : Measure Ω)
    (U : Ω → E n) (l : ℝ) :=
  ∀ i ∈ S, ∀ f : Ω → ι, Measurable f → (∀ z, f z ∈ S ∧ e i (f z)) →
    (∫ z, ⟪v (f z),U z⟫ ∂μ) ≤ line l

lemma split_low [DecidableEq ι] [IsProbabilityMeasure μ] {l : ℝ} (hl : 0 ≤ l)
    {U : Ω → E n} (hU : Field μ U) (X : Finset ι) (e : ι → ι → Prop) (v : ι → E n)
    (hv : ∀ i ∈ X, ‖v i‖ ≤ 1)
    (he : ∀ i ∈ X, ∀ j ∈ X, e i j → ⟪v j,v i⟫ ≤ -l+κ)
    (hp : ∀ i ∈ X, ∀ j ∈ X, -l-κ ≤ ⟪v i,v j⟫) :
    ∃ S T : Finset ι, S ⊆ X ∧ T ⊆ X ∧ X ⊆ S ∪ T ∧ Low S e v μ U l ∧ Low T e v μ U l := by
  classical
  let bad (i : ι) := ∃ f : Ω → ι, Measurable f ∧ (∀ z, f z ∈ X ∧ e i (f z)) ∧
    line l < ∫ z, ⟪v (f z),U z⟫ ∂μ
  let T := X.filter bad
  let S := X.filter (fun i => ¬bad i)
  have sS : S ⊆ X := Finset.filter_subset _ _
  have sT : T ⊆ X := Finset.filter_subset _ _
  refine ⟨S,T,sS,sT,?_,?_,?_⟩
  · intro i hi
    by_cases h : bad i <;> simp [S,T,h,hi]
  · intro i hi f mf hf
    exact le_of_not_gt fun hb => (Finset.mem_filter.mp hi).2
      ⟨f,mf,fun z => ⟨sS (hf z).1,(hf z).2⟩,hb⟩
  · intro i hi f mf hf
    have h : ∀ j, ∃ g : Ω → ι, Measurable g ∧ (j ∈ T →
        (∀ z, g z ∈ X ∧ e j (g z)) ∧ line l < ∫ z, ⟪v (g z),U z⟫ ∂μ) := by
      intro j
      by_cases hj : j ∈ T
      · obtain ⟨g,mg,hg,eg⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨g,mg,fun _ => ⟨hg,eg⟩⟩
      · exact ⟨f,mf,fun hh => False.elim (hj hh)⟩
    choose g mg hg using h
    have hx (z) := sT (hf z).1
    have hy (z w) := (hg (f z) (hf z).1).1 w
    apply le_of_not_gt
    intro hbad
    exact second hU hl (fun z => v (f z)) (fun z => v (g (f z.1) z.2))
      ((measurable_of_countable v).comp mf)
      (joint_meas (f:=fun j y => v (g j y)) (fun j => (measurable_of_countable v).comp (mg j)) mf)
      (fun z => hv _ (hx z)) (fun z => hv _ (hy z.1 z.2).1)
      (fun z => he _ (hx z.1) _ (hy z.1 z.2).1 (hy z.1 z.2).2)
      (fun z => hp _ (hy z.1 z.2).1 _ (hy z.2 z.1).1)
      hbad.le (fun z => (hg (f z) (hf z).1).2.le)
#print axioms split_low
end BU
