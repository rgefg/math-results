import SOCut
open Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace MM.SO
open MC
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] {n : ℕ} {x : ι → E n} {p q μ ν : ι → ℝ}
  {K δ s H W c : ℝ}

lemma shrink (hp : Law p) (hq : Law q) (hM : ∀ i, q i ≤ K*p i)
    (j : ι → ι) (hj : ∀ i, 0<q i → j i=i) (a : E n)
    (hw : 0<W) (he : W^2=16*s) (hk : 0≤K) (hl : Light x p s H) :
    Light (fun i => W⁻¹ • (x (j i)-a)) q (1/16) (K*H) := by
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl (a+W • z)) hk)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi hx hx
  · exact hM i
  · rcases (hq.nonneg i).eq_or_lt with h₀|h₀
    · rw [←h₀,mul_zero]
    dsimp only at hi
    rw [hj i h₀] at hi
    have hd := mul_le_mul_of_nonneg_left hi (sq_nonneg W)
    rw [←sq_abs W,←Real.norm_eq_abs,←mul_pow,←norm_smul,smul_sub,
      smul_smul,mul_inv_cancel₀ hw.ne',one_smul,sub_sub,Real.norm_eq_abs,sq_abs,he] at hd
    exact (hx (by linarith only [hd])).elim
  · exact mul_nonneg hk (hp.nonneg _)
  · simp

def MixAt (n : ℕ) (c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x y : ι → E n) (p q : ι → ℝ),
    Law p → Law q → (∀ i j, ‖x i-y j‖^2 ≤ (n:ℝ)/4) →
    Light x p (1/16) (exp (-(n:ℝ)*c)) → Light y q (1/16) (exp (-(n:ℝ)*c)) → False

lemma short_pair (h : MixAt n c) (hp : Law p) (hq : Law q) (hμ : Law μ)
    (h₁ : ∀ i, q i ≤ K*p i) (h₂ : ∀ i, μ i ≤ K*p i)
    (j l : ι → ι) (hj : ∀ i, 0<q i → j i=i) (hl : ∀ i, 0<μ i → l i=i)
    (z : E n) (hs : 0<s) (hk : 0≤K) (hb : Light x p s H)
    (hm : K*H ≤ exp (-(n:ℝ)*c))
    (hd : ∀ i a, ‖x (j i)-x (l a)-z‖^2 ≤ 4*n*s) : False := by
  let W := 4*√s
  have hw : 0<W := by unfold W;positivity
  have he : W^2=16*s := by unfold W;rw [mul_pow,Real.sq_sqrt hs.le];ring
  refine h _ _ q μ hq hμ ?_
    (fun u => (shrink hp hq h₁ j hj z hw he hk hb u).trans hm)
    (fun u => (shrink hp hμ h₂ l hl 0 hw he hk hb u).trans hm)
  intro i a
  dsimp only
  rw [sub_zero,←smul_sub,sub_right_comm,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < W^2),he]
  linarith only [hd i a]

lemma terminal (h : MixAt n c) (hp : Law p)
    (hx : ∀ i, ‖x i‖^2 ≤ (n:ℝ)) (hdia : ∀ i j, ‖x i-x j‖^2 ≤ (n:ℝ))
    (hk : 0<K) (hn : (0:ℝ)<n) (hd : 0<δ) (hd' : δ≤1) (hs : 0<s) (hs' : s ≤ 1/4)
    (hb : Light x p s H) (hm : 10/δ*K*H ≤ exp (-(n:ℝ)*c))
    (μ ν : ι → ℝ) (hμ : Law μ) (hν : Law ν) (z : E n) :
    2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 ≤
      n*(1-4*s+2*δ + 40/δ*(bad p μ K + bad p ν K)) := by
  rw [show 2*⟪avg x μ - avg x ν,z⟫ - ‖z‖^2 =
      av μ (score x z)+av ν (score x (-z)) by
    rw [mean_score x hμ,mean_score x hν,inner_sub_left,inner_neg_right,norm_neg];ring]
  have h₁ := mean_hi hx hμ z
  have h₂ := mean_hi hx hν (-z)
  have h₃ := bad_nn hμ p K
  have h₄ := bad_nn hν p K
  have h₅ : 0 ≤ 1-4*s+2*δ := by linarith
  by_contra! hh
  have hlo : (n:ℝ)*(1-4*s+2*δ) < av μ (score x z)+av ν (score x (-z)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hn.le) hh
  have hu : bad p μ K + bad p ν K ≤ δ/10 := by
    by_contra! hu
    have hm₁ := mul_le_mul_of_nonneg_left hu.le (by positivity : 0≤40/δ)
    rw [show 40/δ*(δ/10) = 4 by field_simp;ring] at hm₁
    linarith only [h₁,h₂,hh,mul_le_mul_of_nonneg_left
      (show 4≤1-4*s+2*δ+40/δ*(bad p μ K + bad p ν K) by linarith) hn.le]
  have hs₀ := mul_nonneg hn.le h₅
  obtain ⟨q,j,hq,hcmp,hj,hleft⟩ := cut hp hμ hk hn hd hd' (score_hi hx z)
    (by linarith) (by linarith)
  obtain ⟨r,l,hr,hcmp',hl,hright⟩ := cut hp hν hk hn hd hd' (score_hi hx (-z))
    (by linarith) (by linarith)
  apply short_pair h hp hq hr hcmp hcmp' j l hj hl z hs (by positivity) hb hm
  intro i a
  have hi := hleft i
  have ha := hright a
  simp only [score,inner_neg_right,norm_neg] at hi ha hlo
  rw [norm_sub_sq_real,inner_sub_left]
  linarith only [hi,ha,hlo,hdia (j i) (l a)]
#print axioms terminal
end MM.SO
