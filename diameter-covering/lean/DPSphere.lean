import DPUpper
import DPTune
import DPPair
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.DP
open MC
set_option maxHeartbeats 2200000

theorem sphere (hc : Cross) (hu : CapUpper) (ho : HeavyOpposites) {w : ℝ}
    (hw : 0<w) (hw' : w≤2/3) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x : ι → E n) (p : ι → ℝ),
      Law p → (∀ i, ‖x i‖=1) → (∀ i j, w-1 ≤ ⟪x i,x j⟫) →
      ¬Thin x p (w-ε) (exp (n*(log w/2+ε))) := by
  obtain ⟨δ,hd,hcross⟩ := hc
  obtain ⟨t,β,ht,ht',hb,hv,hv',hgap,hlog,hprice⟩ := tune hw hw' hd
  obtain ⟨a,ha,hheavy⟩ := ho t β ht ht' hb
  obtain ⟨ξ,hξ,hupper⟩ := hu t w a ht ht' hw hv hv' ha
  let ε := min ξ (min (δ/4) β)
  have he : 0<ε := lt_min hξ (lt_min (by positivity) hb)
  have he₁ : ε≤ξ := min_le_left _ _
  have he₂ : ε≤δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε≤β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,he,?_⟩
  have hsuc : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [hsuc.eventually hcross,hheavy,hupper,linear 1 (by positivity : 0<δ/4)]
    with n hcross' hh hu' hn
  intro ι inst x p hp hx hdia hl
  have hcap := hu' _ _ hp hx (thin_mono hp hl (sub_le_sub_left he₁ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_left he₁ _) (Nat.cast_nonneg n))))
  obtain ⟨g,h,hg,hh',hgh,hmg,hmh⟩ := hh x p hp hx hcap
  let L := -((n:ℝ)*(log (1-t^2)/2-β))
  let V := 1-t^2
  have hV : 0<V := hw.trans hv
  have hs (z : E n) (hz : ‖z‖ ≤ 1) (hm : exp (n*(log (1-t^2)/2-β)) < mass x p t z) :
      ∃ (q : ι → ℝ) (j : ι → ι), Law q ∧ (∀ i, t < ⟪x (j i),z⟫) ∧
        (∀ i, ‖sky V (x (j i)-t • z)‖=1) ∧
        Caps (fun i => sky V (x (j i)-t • z)) q δ := by
    obtain ⟨q,j,hq,hqp,hj,hxj⟩ := restrict hp (L:=L) (g:=z) (t:=t)
      (by unfold L;rw [neg_neg];exact hm)
    have hunit (i : ι) := sky_norm hV (residue (hx (j i)) hz ht (hxj i))
    refine ⟨q,j,hq,hxj,hunit,?_⟩
    let Z : ι → E (n+1) := fun i => sky V (x (j i)-t • z)
    have hk : ∀ i, 0<q i → Z i = sky V (x i-t • z) := by
      intro i hi
      unfold Z;rw [hj i hi]
    have hdist : V*(1-(√(1/3:ℝ)+δ)^2) ≤ w-ε := hprice.trans (by linarith)
    have hm' := push_thin hp hq hqp hk hV (exp_pos _).le hdist hl
    refine caps_of_thin hq hunit (by positivity) rfl hm' ?_
    push_cast
    exact rate_pay hlog hd he₂ hn
  obtain ⟨q,j,hq,hj,hxj,hcq⟩ := hs g hg hmg
  obtain ⟨r,k,hr,hk,hxk,hcr⟩ := hs h hh' hmh
  refine hcross' _ _ _ _ hq hr hxj hxk ?_ hcq hcr
  intro i l
  exact opposite_pair (hx _) (hx _) hg hh' hgh ht hV (hj i) (hk l) (hdia _ _) hgap
#print axioms sphere
end MM.DP
