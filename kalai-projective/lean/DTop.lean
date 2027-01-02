import DChain
import Mathlib.Analysis.Calculus.ContDiff.Operations
open MeasureTheory Filter Set Topology Metric Module
open scoped RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Elliptic
set_option maxHeartbeats 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem lowDimOdd (W : Submodule ℝ E) {n : ℕ} (hw : finrank ℝ W = n+1)
    {k : ℕ} (g : E → Fin k → ℝ) (hg : ContinuousOn g (Sph W))
    (ho : ∀ x ∈ Sph W, g (-x) = -g x) (hne : ∀ x ∈ Sph W, g x ≠ 0) :
    (n : ENNReal) ≤ dimH (g '' Sph W) := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := pointS W (by omega)
    exact (hne x hx (funext fun i => Fin.elim0 i)).elim
  | succ k ih =>
    by_cases hk : k+1 ≤ n
    · let P (x : E) (i : Fin n) := if h : i.val < k+1 then g x ⟨i.val,h⟩ else 0
      have hc : ContinuousOn P (Sph W) := by
        rw [continuousOn_pi]
        intro i
        by_cases h : i.val < k+1
        · simpa [P,h] using (continuousOn_pi.mp hg ⟨i.val,h⟩)
        · simp [P,h,continuousOn_const]
      have ha : ∀ x ∈ Sph W, P (-x) = -P x := by
        intro x hx
        ext i
        simp only [P,ho x hx,Pi.neg_apply]
        split <;> simp
      obtain ⟨x,hx,h0⟩ := oddZero W hw P hc ha
      apply False.elim
      apply hne x hx
      ext i
      simpa [P,i.isLt] using congrFun h0 (i.castLE hk)
    by_contra! hlo
    let A := (g '' Sph W) ∩ {x : Fin (k+1) → ℝ | x 0 ≠ 0}
    let R (x : Fin (k+1) → ℝ) (i : Fin k) := x i.succ / x 0
    have hr : dimH (R '' A) ≤ dimH A := by
      apply dimH_image_le_of_locally_lipschitzOn
      intro x hx
      have hd : ContDiffAt ℝ 1 R x := by
        rw [contDiffAt_pi]
        intro i
        exact ContDiffAt.div (contDiff_apply ℝ ℝ i.succ).contDiffAt (contDiff_apply ℝ ℝ 0).contDiffAt hx.2
      obtain ⟨C,t,ht,hC⟩ := hd.exists_lipschitzOnWith
      exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
    obtain ⟨v,hv⟩ : ∃ v, v ∉ R '' A := by
      apply Classical.byContradiction; intro h; push_neg at h
      have hu : (univ : Set (Fin k → ℝ)) ⊆ R '' A := fun x _ => h x
      have hlt := lt_of_le_of_lt ((dimH_mono hu).trans (hr.trans (dimH_mono inter_subset_left))) hlo
      rw [Real.dimH_univ_pi_fin] at hlt
      have : k < n := by exact_mod_cast hlt
      omega
    let L (x : Fin (k+1) → ℝ) (i : Fin k) := x i.succ - v i * x 0
    have hd : ContDiff ℝ 1 L := by
      apply contDiff_pi.mpr; intro i
      exact (contDiff_apply ℝ ℝ i.succ).sub (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
    have hc : ContinuousOn (L ∘ g) (Sph W) := hd.continuous.comp_continuousOn hg
    have ha : ∀ x ∈ Sph W, (L ∘ g) (-x) = -(L ∘ g) x := by
      intro x hx
      ext i
      simp [L,ho x hx]
      <;> ring
    have he : ∀ x ∈ Sph W, (L ∘ g) x ≠ 0 := by
      intro x hx h0
      have eq (i : Fin k) : g x i.succ = v i * g x 0 := sub_eq_zero.mp (congrFun h0 i)
      by_cases h : g x 0 = 0
      · apply hne x hx
        ext i
        refine Fin.cases h (fun j => ?_) i
        simp [eq,h]
      apply hv
      refine ⟨g x,⟨⟨x,hx,rfl⟩,h⟩,?_⟩
      ext i
      exact (div_eq_iff h).mpr (eq i)
    have hi := ih _ hc ha he
    rw [image_comp] at hi
    exact (not_le.mpr hlo) (hi.trans (hd.contDiffOn.dimH_image_le convex_univ (subset_univ _)))
#print axioms lowDimOdd

def coneBump (v y : F) : ℝ := max 0 (1 - dist v y)

lemma coneLip (v : F) : LipschitzWith 1 (coneBump v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [coneBump, Real.dist_eq, NNReal.coe_one,one_mul,abs_le]
  have a := dist_triangle v x y
  have b := dist_triangle v y x
  rw [dist_comm y x] at b
  rcases le_total 0 (1-dist v x) with h|h <;>
    rcases le_total 0 (1-dist v y) with j|j <;>
    simp only [max_eq_right h,max_eq_left h,max_eq_right j,max_eq_left j] <;>
    constructor <;> linarith [dist_nonneg (x:=x) (y:=y)]

structure DiamMap (W : Submodule ℝ E) (f : E → F) : Prop where
  cont : ContinuousOn f (Sph W)
  even : ∀ x ∈ Sph W, f (-x) = f x
  le : ∀ x ∈ Sph W, ∀ y ∈ Sph W, dist (f x) (f y) ≤ 1
  eq : ∀ x ∈ Sph W, ∀ y ∈ Sph W, ⟪x,y⟫ = 0 → dist (f x) (f y) = 1

def sb (f : E → F) (u x : E) :=
  if 0 < ⟪u,x⟫ then coneBump (f u) (f x) else -coneBump (f u) (f x)

variable {W : Submodule ℝ E} {f : E → F}
lemma DiamMap.sc (hm : DiamMap W f) {u : E} (hu : u ∈ Sph W) :
    ContinuousOn (sb f u) (Sph W) := by
  have hc := (coneLip (f u)).continuous.comp_continuousOn hm.cont
  refine ContinuousOn.if ?_ (hc.mono inter_subset_left) (hc.neg.mono inter_subset_left)
  intro x hx
  have he : (0:ℝ) = ⟪u,x⟫ := frontier_lt_subset_eq (continuous_const (y:=(0:ℝ)))
    (continuous_const.inner continuous_id) hx.2
  simp [coneBump,hm.eq u hu x hx.1 he.symm]

lemma DiamMap.so (hm : DiamMap W f) {u x : E} (hu : u ∈ Sph W) (hx : x ∈ Sph W) :
    sb f u (-x) = -sb f u x := by
  simp only [sb,inner_neg_right,hm.even x hx]
  rcases lt_trichotomy ⟪u,x⟫ 0 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,coneBump,hm.eq u hu x hx h]
  · simp [h,not_lt.mpr h.le]

lemma DiamMap.centers (hm : DiamMap W f) :
    ∃ (k : ℕ) (a : Fin k → E), (∀ i, a i ∈ Sph W) ∧
      ∀ x ∈ Sph W, ∃ i, dist (f (a i)) (f x) < 1 := by
  let U (u : Sph W) := ball (f u) 1
  have hi : f '' Sph W ⊆ ⋃ u, U u := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (by norm_num)⟩
  obtain ⟨t,ht⟩ := ((compactS W).image_of_continuousOn hm.cont).elim_finite_subcover U
    (fun _ => isOpen_ball) hi
  let e := (Fintype.equivFin t).symm
  refine ⟨_,fun i => (e i).val.val,fun i => (e i).val.property,?_⟩
  intro x hx
  obtain ⟨z,hz,hzz⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem f hx))
  obtain ⟨i,eq⟩ := e.surjective ⟨z,hz⟩
  exact ⟨i,by dsimp only;rw [eq,dist_comm]; exact hzz⟩

theorem DiamMap.dimension (hm : DiamMap W f) {n : ℕ} (hw : finrank ℝ W = n+1) :
    (n : ENNReal) ≤ dimH (f '' Sph W) := by
  obtain ⟨k,a,ha,hc⟩ := hm.centers
  let g (x : E) (i : Fin k) := sb f (a i) x
  have hg : ContinuousOn g (Sph W) := continuousOn_pi.mpr fun i => hm.sc (ha i)
  have ho : ∀ x ∈ Sph W, g (-x) = - g x := fun x hx => funext fun i => hm.so (ha i) hx
  have he : ∀ x ∈ Sph W, g x ≠ 0 := by
    intro x hx hz
    obtain ⟨i,hi⟩ := hc _ hx
    have h : coneBump (f (a i)) (f x) ≠ 0 :=
      ne_of_gt (lt_max_of_lt_right (sub_pos.mpr hi))
    have e := congrFun hz i
    simp only [g,sb,Pi.zero_apply] at e
    split at e
    · exact h e
    · exact h (neg_eq_zero.mp e)
  let Z (b : Fin k → Bool) (y : F) (i : Fin k) :=
    if b i then coneBump (f (a i)) y else -coneBump (f (a i)) y
  have hz (b) : LipschitzWith 1 (Z b) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg]
    intro i
    have hl := (coneLip (f (a i))).dist_le_mul x y
    by_cases h : b i <;> simpa [Z,h] using hl
  have hi : g '' Sph W ⊆ ⋃ b, Z b '' (f '' Sph W) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨fun i => decide (0 < ⟪a i,x⟫), f x,
      mem_image_of_mem f hx, funext fun i => by simp [Z,g,sb]⟩
  refine (lowDimOdd W hw g hg ho he).trans ((dimH_mono hi).trans ?_)
  rw [dimH_iUnion]
  exact iSup_le fun b => (hz b).dimH_image_le _
#print axioms DiamMap.dimension

def unitDir (z : F) := ‖z‖⁻¹ • z
lemma unorm {z : F} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma unitNeg (z : F) : unitDir (-z) = - unitDir z := by simp [unitDir]

def approaches (W : Submodule ℝ E) (x : E) (p : ℕ → E) : Prop :=
  (∀ n, p n ∈ Sph W) ∧ Tendsto p atTop (𝓝 x)

lemma forw {x y : E} (hx : x ∈ Sph W) (hy : y ∈ Sph W) (he : ⟪x,y⟫ = 0)
    {p : ℕ → E} (hp : approaches W x p) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 y) ∧ ∀ᶠ j in atTop, u j ∈ Sph W ∧ ⟪p j,u j⟫ = 0 := by
  let z (j : ℕ) := y - ⟪p j,y⟫ • p j
  have ht : Tendsto z atTop (𝓝 y) := by
    have h := (hp.2.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y))).smul hp.2
    simpa [z,he] using (tendsto_const_nhds (x:=y)).sub h
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy.2];norm_num)
  refine ⟨fun j => unitDir (z j),?_,?_⟩
  · simpa [unitDir,hy.2] using (ht.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul ht
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hn)] with j hj
  refine ⟨⟨W.smul_mem _ (W.sub_mem hy.1 (W.smul_mem _ (hp.1 j).1)),unorm hj⟩,?_⟩
  rw [unitDir,real_inner_smul_right]
  unfold z
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,(hp.1 j).2]
  ring

lemma cmpCh {a b z : F} (h : dist b z ≤ dist a z) :
    0 ≤ ⟪unitDir (a-b), (a-z)+(b-z)⟫ := by
  rw [unitDir,real_inner_smul_left]
  apply mul_nonneg (by positivity)
  rw [show a-b = (a-z)-(b-z) by abel,inner_sub_left,inner_add_right,inner_add_right,
    real_inner_comm (b-z) (a-z),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [dist_eq_norm,dist_eq_norm] at h
  nlinarith [norm_nonneg (b-z)]

lemma DiamMap.half (hm : DiamMap W f) {x y : E} (hx : x ∈ Sph W)
    (hy : y ∈ Sph W) (he : ⟪x,y⟫ = 0)
    {p q : ℕ → E} (hp : approaches W x p) (hq : approaches W x q) {v : F}
    (hv : Tendsto (fun j => unitDir (f (p j)-f (q j))) atTop (𝓝 v)) :
    0 ≤ ⟪v,f x - f y⟫ := by
  obtain ⟨u,hu,hu'⟩ := forw hx hy he hp
  have hu1 := (hm.cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,hu'.mono (fun j h => h.1)⟩)
  have ha := (hm.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp.2,Eventually.of_forall hp.1⟩)
  have hb := (hm.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq.2,Eventually.of_forall hq.1⟩)
  have pos : 0 ≤ ⟪v,(f x - f y)+(f x - f y)⟫ := by
    apply ge_of_tendsto (hv.inner ((ha.sub hu1).add (hb.sub hu1)))
    filter_upwards [hu'] with j hj
    exact cmpCh ((hm.le _ (hq.1 j) _ hj.1).trans_eq (hm.eq _ (hp.1 j) _ hj.1 hj.2).symm)
  rw [inner_add_right] at pos
  linarith

lemma DiamMap.sec (hm : DiamMap W f) {x y : E} (hx : x ∈ Sph W)
    (hy : y ∈ Sph W) (he : ⟪x,y⟫ = 0)
    {p q : ℕ → E} (hp : approaches W x p) (hq : approaches W x q) {v : F}
    (hv : Tendsto (fun j => unitDir (f (p j)-f (q j))) atTop (𝓝 v)) :
    ⟪v,f y-f x⟫ = 0 := by
  have ho : Tendsto (fun j => unitDir (f (q j)-f (p j))) atTop (𝓝 (-v)) := by
    convert hv.neg using 1
    ext j
    rw [← neg_sub,unitNeg]
  have h := hm.half hx hy he hq hp ho
  rw [inner_neg_left] at h
  rw [← neg_sub,inner_neg_right]
  linarith [hm.half hx hy he hp hq hv]
#print axioms DiamMap.sec

lemma DiamMap.secRadial (hm : DiamMap W f) {x : E} (hx : x ∈ Sph W)
    {p q : ℕ → E} (hp : approaches W x p) (hq : approaches W x q) {v : F}
    (hv : Tendsto (fun j => unitDir (f (p j)-f (q j))) atTop (𝓝 v))
    {R : ℝ} (hf : ∀ z ∈ Sph W, ‖f z‖^2 = R) : ⟪v,f x⟫ = 0 := by
  have ha := (hm.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp.2,Eventually.of_forall hp.1⟩)
  have hb := (hm.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq.2,Eventually.of_forall hq.1⟩)
  have e : ⟪v,f x+f x⟫ = 0 := by
    refine tendsto_nhds_unique (hv.inner (ha.add hb)) (tendsto_const_nhds.congr' ?_)
    filter_upwards with j
    simp only [Function.comp_apply,unitDir,real_inner_smul_left,inner_sub_left,inner_add_right,
      real_inner_self_eq_norm_sq, hf _ (hp.1 j),hf _ (hq.1 j),real_inner_comm (f (q j)) (f (p j))]
    ring
  rw [inner_add_right] at e
  linarith

def Normals (W : Submodule ℝ E) (f : E → F) (x : E) (K : Submodule ℝ F) : Prop :=
  ∀ (p q : ℕ → E), approaches W x p → approaches W x q → ∀ v : F,
    Tendsto (fun j => unitDir (f (p j) - f (q j))) atTop (𝓝 v) → v ∈ Kᗮ

lemma Normals.patch {x : E} {K : Submodule ℝ F} (hn : Normals W f x K) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Sph W ∩ ball x r, ∀ b ∈ Sph W ∩ ball x r,
      dist (f a) (f b) ≤ 2 * dist (Kᗮ.orthogonalProjection (f a)) (Kᗮ.orthogonalProjection (f b)) := by
  by_contra! hh
  let r (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha b hb he using fun j => hh (r j) (by unfold r; positivity)
  have ht (p : ℕ → E) (hp : ∀ j, p j ∈ Sph W ∩ ball x (r j)) : approaches W x p :=
    ⟨fun j => (hp j).1, tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (mem_ball.mp (hp j).2).le) hr)⟩
  let v (j : ℕ) := unitDir (f (a j)-f (b j))
  have dv (j) : 0 < ‖f (a j)-f (b j)‖ := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (by positivity) (he j)
  have hv (j) : v j ∈ sphere (0:F) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact unorm (norm_pos_iff.mp (dv j))
  obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  have sub (p : ℕ → E) (hp : approaches W x p) : approaches W x (p ∘ φ) :=
    ⟨fun j => hp.1 _,hp.2.comp hφ.tendsto_atTop⟩
  have hK := hn _ _ (sub _ (ht a ha)) (sub _ (ht b hb)) z hlim
  have hpj (j : ℕ) : 2 * ‖Kᗮ.orthogonalProjection (v j)‖ ≤ 1 := by
    have e := he j
    rw [dist_eq_norm,dist_eq_norm] at e
    unfold v unitDir
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dv j)),map_sub,
      mul_left_comm,inv_mul_le_iff₀ (dv j),mul_one]
    exact e.le
  have hx : 2 * ‖Kᗮ.orthogonalProjection z‖ ≤ 1 := by
    apply le_of_tendsto ((Kᗮ.orthogonalProjection.continuous.continuousAt.tendsto.comp hlim).norm.const_mul 2)
    exact Eventually.of_forall (fun j => hpj _)
  rw [ Submodule.coe_norm (Kᗮ.orthogonalProjection z),Submodule.orthogonalProjection_eq_self_iff.mpr hK] at hx
  rw [mem_sphere,dist_zero_right] at hz
  linarith

lemma patchDim (K : Submodule ℝ F) (A : Set E)
    (h : ∀ a ∈ A, ∀ b ∈ A, dist (f a) (f b) ≤
      2 * dist (Kᗮ.orthogonalProjection (f a)) (Kᗮ.orthogonalProjection (f b))) :
    dimH (f '' A) ≤ (finrank ℝ Kᗮ : ENNReal) := by
  let L : (f '' A) → Kᗮ := fun z => Kᗮ.orthogonalProjection z.val
  have ha : AntilipschitzWith 2 L := by
    apply AntilipschitzWith.of_le_mul_dist
    rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    simpa only [L,Subtype.dist_eq,NNReal.coe_ofNat] using h x hx y hy
  have e : dimH (univ : Set (f '' A)) = dimH (f '' A) := by
    rw [← isometry_subtype_coe.dimH_image]
    congr
    ext x; simp
  rw [← e, ← Real.dimH_univ_eq_finrank]
  exact (ha.le_dimH_image _).trans (dimH_mono (subset_univ _))

lemma DiamMap.point (hm : DiamMap W f) {n : ℕ} (hw : finrank ℝ W = n+1) :
    ∃ x ∈ Sph W, ∀ K : Submodule ℝ F, Normals W f x K →
      finrank ℝ K + n ≤ finrank ℝ F := by
  by_contra! hh
  let T := Sph W
  choose K hK hd using fun x : T => hh x x.property
  choose r hr h using fun x : T => (hK x).patch
  let U (x : T) := ball (x:E) (r x)
  obtain ⟨t,ht⟩ := (compactS W).elim_finite_subcover U (fun i => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  have lo (x : T) : finrank ℝ (K x)ᗮ < n := by
    have := (K x).finrank_add_finrank_orthogonal
    have := hd x
    omega
  obtain ⟨a,ha⟩ := pointS W (by omega)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lo ⟨a,ha⟩)
  have hi : f '' Sph W ⊆ ⋃ z ∈ (t : Set T), f '' (Sph W ∩ U z) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨z,hz,mem_image_of_mem f ⟨hx,hzx⟩⟩
  have hu : dimH (f '' Sph W) ≤ ((n-1:ℕ) : ENNReal) := by
    refine (dimH_mono hi).trans ?_
    rw [dimH_bUnion t.countable_toSet]
    refine iSup_le fun z => iSup_le fun _ => (patchDim _ _ (h z)).trans ?_
    have := lo z
    exact_mod_cast (by omega : finrank ℝ (K z)ᗮ ≤ n-1)
  have := (hm.dimension hw).trans hu
  have hbad : n ≤ n-1 := by exact_mod_cast this
  omega
#print axioms DiamMap.point

def perpendicularSet (W : Submodule ℝ E) (x : E) := (Submodule.span ℝ {x})ᗮ ⊓ W

def normalSpace (W : Submodule ℝ E) (f : E → F) (x : E) : Submodule ℝ F where
  carrier := {z | ∀ (p q : ℕ → E), approaches W x p → approaches W x q → ∀ v : F,
    Tendsto (fun j => unitDir (f (p j) - f (q j))) atTop (𝓝 v) → ⟪v,z⟫ = 0}
  zero_mem' := by intro p q hp hq v hv; simp
  add_mem' := by
    intro z w hz hw p q hp hq v hv
    rw [inner_add_right,hz p q hp hq v hv,hw p q hp hq v hv,add_zero]
  smul_mem' := by
    intro a z hz p q hp hq v hv
    rw [real_inner_smul_right,hz p q hp hq v hv,mul_zero]

lemma normalOK (W : Submodule ℝ E) (f : E → F) (x : E) :
    Normals W f x (normalSpace W f x) :=
  fun p q hp hq v hv => (Submodule.mem_orthogonal' _ _).mpr fun z hz => hz p q hp hq v hv

lemma DiamMap.diff (hm : DiamMap W f) {x : E} (hx : x ∈ Sph W)
    {y : E} (hy : y ∈ Sph (perpendicularSet W x)) :
    f y - f x ∈ normalSpace W f x :=
  fun _ _ hp hq _ hv => hm.sec hx ⟨hy.1.2,hy.2⟩
     (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy.1.1) hp hq hv

def proj (J : Submodule ℝ F) (f : E → F) (a : F) (x : E) : J :=
  J.orthogonalProjection (f x - a)

lemma coeProj {J : Submodule ℝ F} {a : F} {x : E} (h : f x - a ∈ J) :
    (proj J f a x : F) = f x - a := Submodule.orthogonalProjection_eq_self_iff.mpr h

lemma DiamMap.restrict (hm : DiamMap W f) (V : Submodule ℝ E) (hv : V ≤ W)
    (J : Submodule ℝ F) (a : F) (hs : ∀ x ∈ Sph V, f x - a ∈ J) :
    DiamMap V (proj J f a) := by
  have hi : Sph V ⊆ Sph W := fun x hx => ⟨hv hx.1,hx.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact J.orthogonalProjection.continuous.comp_continuousOn ((hm.cont.mono hi).sub continuousOn_const)
  · intro x hx
    simp only [proj,hm.even _ (hi hx)]
  · intro x hx y hy
    rw [Subtype.dist_eq,coeProj (hs x hx),coeProj (hs y hy),dist_sub_right]
    exact hm.le x (hi hx) y (hi hy)
  · intro x hx y hy e
    rw [Subtype.dist_eq,coeProj (hs x hx),coeProj (hs y hy),dist_sub_right]
    exact hm.eq x (hi hx) y (hi hy) e

lemma latitude {a b : F} {R : ℝ} (ht : 1/2 < R) (ha : ‖a‖^2 = R) (hb : ‖b‖^2 = R)
    (hd : dist a b = 1) :
    ⟪a,b - (1-1/(2*R)) • a⟫ = 0 ∧ ‖b - (1-1/(2*R)) • a‖^2 = 1-1/(4*R) := by
  have he : ⟪a,b⟫ = R - 1/2 := by
    have ht' := norm_sub_sq_real a b
    rw [← dist_eq_norm,hd,ha,hb] at ht'
    linarith
  have hr : R ≠ 0 := by linarith
  constructor
  · rw [inner_sub_right,real_inner_smul_right,he,real_inner_self_eq_norm_sq,ha]
    field_simp
    <;> ring
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,he,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,ha,hb]
  field_simp
  <;> ring

lemma spherical (n : ℕ) (W : Submodule ℝ E) (hw : finrank ℝ W = n) :
    ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
      (f : E → G), DiamMap W f → ∀ R : ℝ, 1/2 < R →
      (∀ x ∈ Sph W, ‖f x‖^2 = R) → n*(n+1) ≤ 2*finrank ℝ G := by
  induction n generalizing W with
  | zero => intros; simp
  | succ n ih =>
    intro G _ _ _ f hm R hr ht
    obtain ⟨x,hx,hb⟩ := hm.point hw
    let N := normalSpace W f x
    have lo : finrank ℝ N + n ≤ finrank ℝ G := hb N (normalOK _ _ _)
    have hfx : f x ∈ N := fun p q hp hq v hv => hm.secRadial hx hp hq hv ht
    have hne : f x ≠ 0 := by
      intro he
      have hi := ht _ hx
      rw [he,norm_zero] at hi
      linarith
    let J := perpendicularSet N (f x)
    have hj : finrank ℝ J + 1 = finrank ℝ N := by
      have he : Submodule.span ℝ {f x} ≤ N := Submodule.span_le.mpr (singleton_subset_iff.mpr hfx)
      simpa [J,perpendicularSet,finrank_span_singleton hne,add_comm] using
        Submodule.finrank_add_inf_finrank_orthogonal he
    let V := perpendicularSet W x
    have hv : finrank ℝ V = n := by
      have h := secFin _ hx
      unfold V perpendicularSet
      omega
    let a := (1-1/(2*R)) • f x
    have hp (y : E) (hy : y ∈ Sph V) : ⟪f x,f y-a⟫ = 0 ∧ ‖f y-a‖^2 = 1-1/(4*R) := by
      have hy' : y ∈ Sph W := ⟨hy.1.2,hy.2⟩
      exact latitude hr (ht x hx) (ht y hy') (hm.eq x hx y hy'
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy.1.1))
    have hs (y : E) (hy : y ∈ Sph V) : f y - a ∈ J := by
      refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hp y hy).1,?_⟩
      have hz : f y ∈ N := by simpa using N.add_mem (hm.diff hx hy) hfx
      exact N.sub_mem hz (N.smul_mem _ hfx)
    have hd : 1/2 < 1-1/(4*R) := by
      have hh : 0 < 4*R := by linarith
      have he : 1/(4*R) < 1/2 := (div_lt_iff₀ hh).mpr (by linarith)
      linarith
    have res := ih V hv _ (hm.restrict V inf_le_right J a hs) _ hd (by
      intro y hy
      rw [Submodule.coe_norm,coeProj (hs _ hy)]
      exact (hp y hy).2)
    have eq : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
    omega
#print axioms spherical

/-- Exact universal lower bound for the weak preservation condition, at diameter one. -/
theorem DiamMap.bound (hm : DiamMap W f) :
    finrank ℝ W * (finrank ℝ W + 1) ≤ 2 * (finrank ℝ F + 1) := by
  cases hw : finrank ℝ W with
  | zero => simp
  | succ n =>
    obtain ⟨x,hx,hb⟩ := hm.point hw
    let N := normalSpace W f x
    have lo : finrank ℝ N + n ≤ finrank ℝ F := hb N (normalOK _ _ _)
    let V := perpendicularSet W x
    have hv : finrank ℝ V = n := by
      have h := secFin _ hx
      unfold V perpendicularSet
      omega
    have hs (y : E) (hy : y ∈ Sph V) : f y - f x ∈ N := hm.diff hx hy
    have res := spherical n V hv _ (hm.restrict V inf_le_right N (f x) hs) 1 (by norm_num) (by
      intro y hy
      rw [Submodule.coe_norm,coeProj (hs y hy),← dist_eq_norm,dist_comm,
        hm.eq x hx y ⟨hy.1.2,hy.2⟩ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy.1.1)]
      norm_num)
    have eq : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
    omega

/-- Kalai, question 2.7, written on unit representatives of real lines.
Only orthogonal pairs are required to attain the positive image diameter. -/
theorem kalai (f : E → F) (D : ℝ) (hD : 0 < D)
    (hc : ContinuousOn f (sphere (0 : E) 1))
    (he : ∀ x : E, ‖x‖ = 1 → f (-x) = f x)
    (hb : ∀ x : E, ‖x‖ = 1 → ∀ y : E, ‖y‖ = 1 → dist (f x) (f y) ≤ D)
    (ho : ∀ x : E, ‖x‖ = 1 → ∀ y : E, ‖y‖ = 1 → ⟪x,y⟫ = 0 → dist (f x) (f y) = D) :
    finrank ℝ E * (finrank ℝ E + 1) ≤ 2 * (finrank ℝ F + 1) := by
  have hh : Sph (⊤ : Submodule ℝ E) = sphere (0:E) 1 := by ext;simp [Sph,dist_zero_right]
  have hm : DiamMap ⊤ (fun x => D⁻¹ • f x) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [hh]
      exact continuousOn_const.smul hc
    · exact fun x hx => by rw [he x hx.2]
    · intro x hx y hy
      rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hD).le,inv_mul_le_iff₀ hD,mul_one]
      exact hb x hx.2 y hy.2
    · intro x hx y hy e
      rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hD).le,ho x hx.2 y hy.2 e,inv_mul_cancel₀ hD.ne']
  simpa only [finrank_top] using hm.bound

#print axioms kalai
end Elliptic
