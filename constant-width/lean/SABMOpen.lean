import SABMStep
import Mathlib.Topology.MetricSpace.Thickening
noncomputable section
open Set MeasureTheory Real Filter
namespace SL.Grid
variable {n : ℕ} {A B C : Set (F n)} {t : ℝ}
set_option maxHeartbeats 850000

theorem approx_fig (ha : IsCompact A) {U : Set (F n)} (hu : IsOpen U) (hs : A ⊆ U) :
    ∃ X T, Fig X T ∧ A ⊆ X ∧ X ⊆ U := by
  classical
  obtain ⟨d,hd,hd'⟩ := ha.exists_thickening_subset_open hu hs
  have h0 : 0 < d/2 := half_pos hd
  obtain ⟨S,hS⟩ := ha.elim_finite_subcover (fun x : A => Metric.ball (x:F n) (d/2))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self h0⟩)
  let a := fun x : A => fun i => x.val i - d/2
  let b := fun x : A => fun i => x.val i + d/2
  let X := ⋃ x ∈ S, box (a x) (b x)
  let T : Finset (Fin n × ℝ) :=
    S.biUnion fun x => Finset.univ.biUnion fun i => {(i,a x i),(i,b x i)}
  have H (x : A) (i : Fin n) (hx : x ∈ S) :
      (i,a x i) ∈ T ∧ (i,b x i) ∈ T := by
    constructor
    · exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩⟩
  have hclose (z : F n) (x : A) (hz : z ∈ box (a x) (b x)) : dist z x.val < d := by
    apply (dist_pi_lt_iff hd).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    have h := inbox.mp hz i
    dsimp [a,b] at h
    constructor <;> linarith
  refine ⟨X,T,?_,?_,?_⟩
  · refine ⟨S.measurableSet_biUnion (fun _ _ => mbox _ _),?_⟩
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0:F n)).mp ha.isBounded
    refine ⟨fun _ => -(r+d),fun _ => r+d,?_,?_⟩
    · intro z hz
      obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hz
      have hzd : dist z 0 < r + d :=
        (dist_triangle z x.val 0).trans_lt
          ((add_lt_add (hclose z x hx) (Metric.mem_ball.mp (hr x.property))).trans_eq (add_comm _ _))
      have hp : 0 < r+d := (dist_nonneg (x:=z) (y:=(0:F n))).trans_lt hzd
      apply inbox.mpr
      intro i
      have hi := (dist_pi_lt_iff hp).mp hzd i
      rw [Pi.zero_apply,Real.dist_eq,sub_zero,abs_lt] at hi
      exact ⟨hi.1,hi.2.le⟩
    · intro z hz y _ hy
      obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp hz
      refine mem_iUnion₂.mpr ⟨x,hx,inbox.mpr (fun i => ?_)⟩
      have h := inbox.mp hxz i
      have hl : z i ≤ a x i ↔ y i ≤ a x i := hy _ (H x i hx).1
      have hu : z i ≤ b x i ↔ y i ≤ b x i := hy _ (H x i hx).2
      exact ⟨lt_of_not_ge (fun h' => not_le_of_gt h.1 (hl.mpr h')),hu.mp h.2⟩
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp (hS hz)
    refine mem_iUnion₂.mpr ⟨x,hx,inbox.mpr (fun i => ?_)⟩
    have h := (dist_pi_lt_iff h0).mp (Metric.mem_ball.mp hxz) i
    rw [Real.dist_eq,abs_lt] at h
    dsimp [a,b]
    constructor <;> linarith
  · intro z hz
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hz
    exact hd' (Metric.mem_thickening_iff.mpr ⟨x.val,x.property,hclose z x hx⟩)

theorem compact_bound (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (ht : 0 < t) (ht' : t < 1) (hm : ∀ x ∈ A, ∀ y ∈ B, mix t x y ∈ C) :
    vol A^(1-t)*vol B^t ≤ vol C := by
  apply le_of_not_gt
  intro h
  let r := vol A^(1-t)*vol B^t
  have hlt : volume C < ENNReal.ofReal r := (ENNReal.lt_ofReal_iff_toReal_lt hc.measure_lt_top.ne).mpr h
  obtain ⟨W,hw,ho,hf⟩ := hc.exists_isOpen_lt_of_lt _ hlt
  let f : F n × F n → F n := fun z => mix t z.1 z.2
  have hop : IsOpen (f ⁻¹' W) := ho.preimage (show Continuous f by unfold f mix; fun_prop)
  obtain ⟨U,V,hu,hv,hAU,hBV,hsub⟩ := generalized_tube_lemma ha hb hop
    (fun z hz => hw (hm z.1 hz.1 z.2 hz.2))
  obtain ⟨X,T,hx,hax,hxu⟩ := approx_fig ha hu hAU
  obtain ⟨Y,S,hy,hby,hyv⟩ := approx_fig hb hv hBV
  have hfin := (hf.trans ENNReal.ofReal_lt_top).ne
  have hg := claim n (T.card + S.card) (C:=W) le_rfl hx hy hfin ht ht'
    (fun x hx y hy => hsub (show (x,y) ∈ U ×ˢ V from ⟨hxu hx,hyv hy⟩))
  have hl : vol A ≤ vol X := measureReal_mono hax hx.fin
  have hk : vol B ≤ vol Y := measureReal_mono hby hy.fin
  have hp : r ≤ vol W := (mul_le_mul
    (Real.rpow_le_rpow (vn A) hl (sub_nonneg.mpr ht'.le))
    (Real.rpow_le_rpow (vn B) hk ht.le)
    (Real.rpow_nonneg (vn B) _) (Real.rpow_nonneg (vn X) _)).trans hg
  exact (not_lt_of_ge hp) ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hf)

end SL.Grid
