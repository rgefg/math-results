import PBTube
import PBLocal

noncomputable section
open Complex

namespace PB

theorem small_bound (t : ℝ) (ht : |t| ≤ 1) :
    ∃ δ : ℝ, |δ| ≤ 1 ∧ ∀ θ : ℝ, ‖u 0 0 θ δ‖ ≤ 0.4 ∧ C 0 0 t θ δ ≤ 0 := by
  rcases le_total (t^2) (1/3) with h | h
  · refine ⟨0,by norm_num,fun θ => ⟨u_small (by norm_num),?_⟩⟩
    rw [C_eq _ _ _ _ _ h]
    nlinarith [angle_aux t θ (by linarith)]
  · refine ⟨1,by norm_num,fun θ => ⟨u_small (by norm_num),?_⟩⟩
    linarith [outside_bound 0 0 t θ (by norm_num) ht h]

theorem large_bound :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/10 ∧ ∀ x y t : ℝ, 0 ≤ x → x ≤ η → |y| ≤ η →
      |t| ≤ 1 → t ≤ 1/3 → ∃ δ : ℝ, |δ| ≤ 1 ∧ ∀ θ : ℝ,
      ‖u x y θ δ‖ ≤ 0.4 ∧ C x y t θ δ ≤ y^2-x^2+0.01*(x^2+y^2) := by
  obtain ⟨h,hh,hlocal⟩ := local_estimate
  obtain ⟨g,hg,hg₀,h_angle⟩ := away_bound hh
  let d := min h g / 100
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : 100*d ≤ h := by unfold d; linarith [min_le_left h g]
  have hd₂ : 100*d ≤ g := by unfold d; linarith [min_le_right h g]
  obtain ⟨k,hk,hk₀,h_t⟩ := away_bound hd
  let η := min d k
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ d := min_le_left _ _
  have hη₂ : η ≤ k := min_le_right _ _
  refine ⟨η,hη,by linarith,fun x y t hx hx' hy ht ht' => ?_⟩
  have hx₀ : |x| ≤ η := by rwa [abs_of_nonneg hx]
  have hx₁ : x ≤ 0.001 := by linarith
  rcases le_total (1/3) (t^2) with h'|h'
  · refine ⟨1,by norm_num,fun θ => ⟨u_small (by linarith),?_⟩⟩
    nlinarith [outside_bound x y t θ hx₁ ht h']
  rcases le_total d |t-1/3| with hdist|hdist
  · refine ⟨0, by norm_num, fun θ => ⟨u_small (by linarith),?_⟩⟩
    rw [C_eq _ _ _ _ _ h']
    have hb := h_t x y t θ 0 (by linarith) (by linarith) (by simpa using hk.le) h' (Or.inl hdist)
    nlinarith
  have ha : 1-3*t ≤ 3*d := by linarith [(abs_le.mp hdist).1]
  let δ := -15*(x+1-3*t)
  have hδ : |δ| ≤ g := by unfold δ; rw [abs_le]; constructor <;> linarith
  refine ⟨δ,by linarith,fun θ => ⟨u_small (by linarith [(abs_le.mp hδ).1]),?_⟩⟩
  rw [C_eq _ _ _ _ _ h']
  rcases le_total |θ| h with hθ|hθ
  · exact hlocal x y t θ hx (by linarith) (by linarith) ht' (by linarith) hθ
  · have hb := h_angle x y t θ δ (by linarith) (by linarith) hδ h' (Or.inr hθ)
    nlinarith

#print axioms small_bound
#print axioms large_bound

end PB
