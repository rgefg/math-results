import BCPay
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace BU
set_option maxHeartbeats 1000000
variable {n : ℕ} {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {x : ι → E n} (P : Proposal x) {a : ℝ}

def JCount : ℕ := 1000000001
lemma interval {r : ℝ} (hl : 0 ≤ r) (hu : r ≤ 1) :
    ∃ j : Fin JCount, (j.val:ℝ)*δ ≤ r ∧ r ≤ j.val*δ+δ := by
  have h : (⌊r * 1000000000⌋₊ : ℝ) ≤ r * 1000000000 := Nat.floor_le (by positivity)
  have h' : r * 1000000000 < (⌊r * 1000000000⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf : ⌊r * 1000000000⌋₊ < JCount := by
    unfold JCount
    exact_mod_cast (show (⌊r * 1000000000⌋₊ : ℝ) < 1000000001 by linarith)
  refine ⟨⟨_,hf⟩,?_⟩
  change (⌊r * 1000000000⌋₊ : ℝ) * δ ≤ r ∧ r ≤ (⌊r * 1000000000⌋₊ : ℝ) * δ + δ
  unfold δ
  constructor <;> linarith

def band (n : ℕ) (j : Fin JCount) : ℝ := 8*√(n:ℝ)*(j.val*δ)-4*√(n:ℝ)

lemma group_interval {t : ℝ} (hn : 0 < n) (h : |t| ≤ 4 * √(n:ℝ)) :
    ∃ j : Fin JCount, band n j ≤ t ∧ t ≤ band n j + 8*√(n:ℝ)*δ := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hp : 0 < 8*√(n:ℝ) := by positivity
  obtain ⟨j,hj,hj'⟩ := interval (r:=(t+4*√(n:ℝ))/(8*√(n:ℝ)))
    (div_nonneg (by linarith) hp.le) ((div_le_iff₀ hp).mpr (by linarith))
  rw [le_div_iff₀ hp] at hj
  rw [div_le_iff₀ hp] at hj'
  refine ⟨j,?_⟩
  unfold band
  constructor <;> linarith

def Proposal.Grouped (a : ℝ) (S : Finset ι) (j : Fin JCount) :=
  (∃ f : E n → ι, Measurable f ∧ (∀ u, f u ∈ S) ∧
    band n j ≤ ∫ u, P.adj a (f u) u ∂ga n) ∧
  ∀ f : E n → ι, Measurable f → (∀ u, f u ∈ S) →
    (∫ u, P.adj a (f u) u ∂ga n) ≤ band n j + 8*√(n:ℝ)*δ

lemma Proposal.group (hn : 0 < n) (L : Layer P.f a) (S : Finset ι) (hs : S.Nonempty)
    (hi : ∀ j ∈ S, InLayer P.f a (x j)) :
    ∃ j : Fin JCount, P.Grouped a S j := by
  have hm (i : ι) : Measurable (P.adj a i) :=
    (mi measurable_const P.measurable).sub
      (measurable_const.mul (mi measurable_const P.gc.measurable))
  obtain ⟨f,mf,_,hf,hf'⟩ := choose_max S hs (P.adj a) hm
  have hb := P.adj_bound hn L (i:=f) ((measurable_of_countable x).comp mf)
    (fun u => hi _ (hf u))
  obtain ⟨j,hj,hj'⟩ := group_interval hn hb
  refine ⟨j,⟨f,mf,hf,hj⟩,?_⟩
  intro g mg hg
  apply le_trans _ hj'
  exact integral_mono
    (P.adj_int L (i:=g) ((measurable_of_countable x).comp mg) (fun u => hi _ (hg u)))
    (P.adj_int L (i:=f) ((measurable_of_countable x).comp mf) (fun u => hi _ (hf u)))
    (fun u => hf' _ _ (hg u))
end BU
