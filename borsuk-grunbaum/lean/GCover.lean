import GWord
open Real Finset Metric Filter
noncomputable section
namespace G3

variable {n : ℕ}
abbrev Bucket (n : ℕ) := Fin (n*16000000000000+1)
def shell (i : Bucket n) : Finset (Word n) := Finset.univ.filter (fun u => bucket u = i)
def layer (i : Bucket n) : Set (E n) := point '' (↑(shell i) : Set (Word n))

lemma finite (i : Bucket n) : (layer i).Finite := (Finset.finite_toSet _).image _
lemma eq_bucket {i : Bucket n} {u : Word n} (h : u ∈ shell i) : bucket u = i :=
  (Finset.mem_filter.mp h).2

lemma bound_diameter {i : Bucket n} {u : Word n} (hu : u ∈ shell i) :
    (diam (layer i)/2)^2 ≤ ‖point u‖ ^ 2/2 := by
  have h : diam (layer i) ≤ √(2*‖point u‖^2) := by
    refine diam_le_of_forall_dist_le (sqrt_nonneg _) ?_
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    have hv' := eq_bucket (u:=v) (i:=i) hv
    have hw' := eq_bucket (u:=w) (i:=i) hw
    have e : ‖point u‖^2 = ‖point v‖^2 := by
      rw [bucket_norm,bucket_norm,eq_bucket hu,hv']
    rw [e]
    exact Real.le_sqrt_of_sq_le (dia v w (hv'.trans hw'.symm))
  have z := pow_le_pow_left₀ diam_nonneg h 2
  rw [Real.sq_sqrt (by positivity)] at z
  linarith only [z]

def Cover (S : Set (E n)) {k : ℕ} (Y : Fin k → E n) :=
  ∀ x ∈ S, ∃ j, dist x (Y j) ≤ diam S/2

lemma charge (hi : Interval 0 4) (i : Bucket n) {k : ℕ} {Y : Fin k → E n}
    (hc : Cover (layer i) Y) : ∑ u ∈ shell i, mass u ≤ (k : ℝ) := by
  calc
    ∑ u ∈ shell i, mass u ≤ ∑ u ∈ shell i, ∑ j, cap (Y j) u := by
      apply Finset.sum_le_sum
      intro u hu
      have hp : point u ∈ layer i := ⟨u,hu,rfl⟩
      obtain ⟨j,hj⟩ := hc _ hp
      apply le_trans (mass_le u (Y j) ((pow_le_pow_left₀ dist_nonneg hj 2).trans (bound_diameter hu)))
      exact Finset.single_le_sum (f:=fun j => cap (Y j) u)
        (fun _ _ => cap_nonneg _ _) (Finset.mem_univ j)
    _ ≤ ∑ _j : Fin k, (1:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun u _ _ => cap_nonneg (Y j) u)) (cap_total hi (Y j))
    _ = (k:ℝ) := by simp
#print axioms charge

def rb : ℝ := 1.160434
lemma large : ∀ᶠ n : ℕ in atTop, ((n*16000000000000+1:ℕ):ℝ)*rb^n < gain^n := by
  have ha : rb < gain := lt_trans (by norm_num [rb]) strong
  have hb : 0 < rb := by norm_num [rb]
  have hg := hb.trans ha
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show 0 ≤ rb/gain by positivity) (show rb/gain < 1 from (div_lt_one hg).mpr ha)
  filter_upwards [h.eventually_lt_const (show (0:ℝ)<1/16000000000001 by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  rw [pow_one, div_pow, ←mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
  push_cast
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn'
  nlinarith only [hn, mul_nonneg (sub_nonneg.mpr he) (pow_nonneg hb.le n)]

lemma exists_heavy (n : ℕ) (h : ((n*16000000000000+1:ℕ):ℝ)*rb^n < gain^n) :
    ∃ i : Bucket n, rb^n < ∑ u ∈ shell i, mass u := by
  by_contra! h'
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h' i)
  unfold shell at ht
  rw [Finset.sum_fiberwise,total, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  exact not_le_of_gt h ht

lemma nontriv (hi : Interval 0 4) {i : Bucket n}
    (hi' : rb^n < ∑ u ∈ shell i, mass u) : 0 < diam (layer i) := by
  by_contra! he
  have hb := (finite i).isBounded
  have ex : ∃ Y : Fin 1 → E n, Cover (layer i) Y := by
    by_cases h : (layer i).Nonempty
    · obtain ⟨y,hy⟩ := h
      refine ⟨fun _ => y, fun x hx => ⟨0, ?_⟩⟩
      have hl := dist_le_diam_of_mem hb hx hy
      change dist x y ≤ diam (layer i) / 2
      linarith
    · exact ⟨fun _ => 0,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨Y,hy⟩ := ex
  have ht := charge hi i hy
  rw [Nat.cast_one] at ht
  exact not_le_of_gt hi' (ht.trans (one_le_pow₀ (by norm_num [rb])))
#print axioms nontriv

lemma shell_theorem (hi : Interval 0 4) : ∀ᶠ n : ℕ in atTop, ∃ S : Set (E n),
    S.Finite ∧ 0 < diam S ∧ ∀ k : ℕ, ∀ Y : Fin k → E n, Cover S Y → 1.160434^n < (k : ℝ) := by
  filter_upwards [large] with n hn
  obtain ⟨i,hi'⟩ := exists_heavy n hn
  exact ⟨layer i,finite i,nontriv hi hi', fun k Y hy => hi'.trans_le (charge hi i hy)⟩

lemma unit_lower (hi : Interval 0 4) : ∀ᶠ n : ℕ in atTop, ∃ S : Set (E n),
    S.Finite ∧ diam S = 1 ∧ ∀ k : ℕ, ∀ Y : Fin k → E n,
    (∀ x ∈ S, ∃ j, dist x (Y j) ≤ 1/2) → 1.160434^n < (k : ℝ) := by
  filter_upwards [shell_theorem hi] with n hn
  obtain ⟨S,hf,hd,hg⟩ := hn
  let f : E n → E n := fun x => (diam S)⁻¹ • x
  have ef (x : E n) : diam S • f x = x := smul_inv_smul₀ hd.ne' _
  have e (x y : E n) : dist x (diam S • y) = diam S * dist (f x) y := by
    conv => rhs; lhs; rw [← abs_of_pos hd,← Real.norm_eq_abs]
    rw [← dist_smul₀,ef]
  have e' (x y : E n) : dist x y = diam S * dist (f x) (f y) := (congrArg (dist x) (ef y)).symm.trans (e x (f y))
  have hF := hf.image f
  refine ⟨f '' S,hF, le_antisymm ?_ ?_,?_⟩
  · refine diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply le_of_mul_le_mul_left _ hd
    rw [← e',mul_one]
    exact dist_le_diam_of_mem hf.isBounded hx hy
  · have h : diam S ≤ diam S * diam (f '' S) := by
      refine diam_le_of_forall_dist_le (mul_nonneg hd.le diam_nonneg) ?_
      intro x hx y hy
      rw [e']
      exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hF.isBounded
        (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)) hd.le
    exact le_of_mul_le_mul_left ((mul_one (diam S)).le.trans h) hd
  · intro k Y hy
    apply hg k (fun j => diam S • Y j)
    intro x hx
    obtain ⟨j,hj⟩ := hy _ (Set.mem_image_of_mem f hx)
    refine ⟨j, ?_⟩
    change dist x (diam S • Y j) ≤ diam S/2
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left hj hd.le]
#print axioms unit_lower
