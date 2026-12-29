import PBQuad
import PBAngle

noncomputable section
open Complex Metric Set Filter Topology

namespace PB

lemma tail_angle (x y t θ δ : ℝ) (hx : |x| ≤ 0.01) (hd : |δ| ≤ 0.01)
    (ht : t^2 ≤ 1/3) (hθ : 10 ≤ |θ|) :
    B x y t θ δ ≤ y^2-x^2 := by
  have hm : ‖u x y θ δ‖ ≤ 0.4 := u_small (by linarith [abs_le.mp hx, abs_le.mp hd])
  have ht' : |t| ≤ 1 := by nlinarith [sq_abs t]
  have he := den_lower ht' (by linarith : ‖u x y θ δ‖ ≤ 0.5)
  have hf : 0.25 ≤ ‖quad t (u x y θ δ)‖ := by nlinarith
  have hp : 0 < ‖quad t (u x y θ δ)‖ := by linarith
  have ht₀ : 0 < 1-t^2 := by linarith
  have hc : Real.log (1-t^2) - Real.log ‖quad t (u x y θ δ)‖ ≤ 3 := by
    rw [← Real.log_div ht₀.ne' hp.ne']
    have hc' : (1-t^2)/‖quad t (u x y θ δ)‖ ≤ 4 :=
      (div_le_iff₀ hp).mpr (by nlinarith)
    linarith [Real.log_le_sub_one_of_pos (div_pos ht₀ hp)]
  change (δ^2-θ^2)/15+Real.log (1-t^2)/2-Real.log ‖quad t (u x y θ δ)‖/2 ≤ _
  nlinarith [sq_abs θ,sq_abs x,sq_abs δ, abs_nonneg x, abs_nonneg δ]

def Away (η : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1^2 ≤ 1/3 ∧ |z.2| ≤ 10 ∧ (η ≤ |z.1-1/3| ∨ η ≤ |z.2|)}

lemma compact_away (η : ℝ) : IsCompact (Away η) := by
  have h₁ : IsClosed (Away η) := by
    unfold Away
    exact (isClosed_le (show Continuous (fun z : ℝ × ℝ => z.1^2) by fun_prop) continuous_const).inter
      ((isClosed_le (show Continuous (fun z : ℝ × ℝ => |z.2|) by fun_prop) continuous_const).inter
        ((isClosed_le continuous_const (show Continuous (fun z : ℝ × ℝ => |z.1-1/3|) by fun_prop)).union
        (isClosed_le continuous_const (show Continuous (fun z : ℝ × ℝ => |z.2|) by fun_prop))))
  apply IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-10:ℝ)) (b := 10))) h₁
  rintro ⟨t,θ⟩ ⟨ht,hθ,_⟩
  exact ⟨⟨by nlinarith,by nlinarith⟩, abs_le.mp hθ⟩

abbrev Variables := ℝ × ℝ × ℝ
def zone : Set (Variables × (ℝ × ℝ)) := {p |
  B p.1.1 p.1.2.1 p.2.1 p.2.2 p.1.2.2 < p.1.2.1^2-p.1.1^2}

lemma zone_interior {η : ℝ} (hη : 0 < η) :
    ({(0:Variables)} : Set Variables) ×ˢ Away η ⊆ interior zone := by
  rintro ⟨v,⟨t,θ⟩⟩ ⟨hv,ht,hθ,hsep⟩
  change v = 0 at hv
  subst v
  change t^2 ≤ 1/3 at ht
  change η ≤ |t-1/3| ∨ η ≤ |θ| at hsep
  have hs := angle_strict t θ (by linarith) (by
    by_cases he : t = 1/3
    · right
      intro hk
      rw [he,hk,sub_self,abs_zero] at hsep
      rcases hsep with h|h <;> linarith
    · exact Or.inl he)
  have ht' : |t| ≤ 1 := by nlinarith [sq_abs t]
  have hu : ‖u 0 0 θ 0‖ ≤ 0.4 := u_small (by norm_num)
  have hw := den_lower ht' (by linarith : ‖u 0 0 θ 0‖ ≤ 0.5)
  have hw₀ : ‖quad t (u 0 0 θ 0)‖ ≠ 0 := ne_of_gt (by nlinarith)
  rw [mem_interior_iff_mem_nhds]
  let p : Variables × ℝ × ℝ := (0,t,θ)
  have hc : ContinuousAt (fun z : Variables × ℝ × ℝ =>
      B z.1.1 z.1.2.1 z.2.1 z.2.2 z.1.2.2) p := by
    change ContinuousAt (fun z : Variables × ℝ × ℝ =>
      (z.1.2.2^2-z.2.2^2)/15+Real.log (1-z.2.1^2)/2-
      Real.log ‖quad z.2.1 (u z.1.1 z.1.2.1 z.2.2 z.1.2.2)‖/2) p
    apply ContinuousAt.sub
    · apply ContinuousAt.add
      · fun_prop
      · apply ContinuousAt.div_const
        apply ContinuousAt.log
        · fun_prop
        · change 1-t^2 ≠ 0; linarith
    · apply ContinuousAt.div_const
      apply ContinuousAt.log
      · unfold quad u
        fun_prop
      · exact hw₀
  have hc' : ContinuousAt (fun z : Variables × ℝ × ℝ => z.1.2.1^2-z.1.1^2) p := by fun_prop
  exact (hc.eventually_lt hc' (show B 0 0 t θ 0 < (0:ℝ)^2-0^2 by linarith))

lemma away_bound {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 0.01 ∧ ∀ x y t θ δ : ℝ,
      |x| ≤ γ → |y| ≤ γ → |δ| ≤ γ → t^2 ≤ 1/3 →
      (η ≤ |t-1/3| ∨ η ≤ |θ|) → B x y t θ δ ≤ y^2-x^2 := by
  obtain ⟨s,k,ho,_,h₀,hk,hsk⟩ :=
    generalized_tube_lemma isCompact_singleton (compact_away η) isOpen_interior (zone_interior hη)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (h₀ rfl))
  refine ⟨min 0.01 (r/2),by positivity,min_le_left _ _,fun x y t θ δ hx hy hd ht hs => ?_⟩
  rcases le_total 10 |θ| with hθ|hθ
  · exact tail_angle _ _ _ _ _ (hx.trans (min_le_left _ _)) (hd.trans (min_le_left _ _)) ht hθ
  have hm : (x,y,δ) ∈ s := by
    apply hsub
    rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le hx (max_le hy hd)) ((min_le_right _ _).trans_lt (by linarith))
  have hp := interior_subset (hsk (show ((x,y,δ),t,θ) ∈ s ×ˢ k from ⟨hm,hk ⟨ht,hθ,hs⟩⟩))
  exact (show B x y t θ δ < y^2-x^2 from hp).le

end PB
